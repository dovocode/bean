// Join planning documents only. No test result or completion status is inferred here.
import { requirements, matchesSource } from "./requirements.mjs";
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFileSync, writeFileSync } from "node:fs";
import { fileURLToPath } from "node:url";

process.chdir(fileURLToPath(new URL("../../", import.meta.url)));
const dir = "docs/parity";
const output = "target/parity-inventory";
const read = path => readFileSync(path, "utf8");
const inventory = read(output + "/files.tsv");
assert.equal(createHash("sha256").update(inventory).digest("hex"),
  "5b6ae3b101489849e3afc1c818dd2b6d494d8ffeeca929f6aeba53a64d7af861",
  "Review upstream inventory changes before replacing the pinned digest");

const files = inventory.trimEnd().split("\n").slice(1).map(line => {
  const [repo, revision, path] = line.split("\t");
  return { line, repo, revision, path, key: repo.split("/")[1] + ":" + path, ids: [] };
});
function reference(key, id) {
  if (!key.includes(":")) {
    read(key);
    return { label: key, url: "../../" + key };
  }
  const folder = /[:/]$/.test(key);
  const hits = files.filter(f => matchesSource(f.key, key));
  assert(hits.length, id + " has unknown reference " + key);
  const { repo, revision } = hits[0];
  for (const file of hits) {
    assert.equal(file.repo, repo, "Ambiguous repository " + key);
    if (!file.ids.includes(id)) file.ids.push(id);
  }
  const path = key.split(":")[1];
  const url = "https://github.com/" + repo + (folder ? "/tree/" : "/blob/") + revision + "/" + path;
  return { label: key, url, count: hits.length };
}

function pointer(value) {
  const [path, name] = value.split("#");
  const source = read(path);
  if (name) assert(source.includes("fn " + name + "("), "Missing test " + value);
  let command = "";
  if (path.endsWith(".rs")) {
    command = "cargo test --locked --offline --test " + path.slice(6, -3);
    if (name) command += " " + name + " -- --exact";
  }
  return { label: value, url: "../../" + path, command };
}

const items = [...requirements.values()].map(row => ({
  ...row,
  sources: row.sources.map(key => reference(key, row.id)),
  pointers: row.pointers.map(pointer),
}));

// The longest prerequisite chain gives a suggested order, not an effort estimate.
function rank(row, visiting = new Set()) {
  if (row.wave) return row.wave;
  assert(!visiting.has(row.id), "Dependency cycle " + [...visiting, row.id].join(" -> "));
  visiting.add(row.id);
  row.wave = 1 + Math.max(0, ...row.after.map(id => rank(requirements.get(id), visiting)));
  visiting.delete(row.id);
  return row.wave;
}
for (const row of items) row.wave = rank(requirements.get(row.id));
items.sort((a,b) => a.wave - b.wave || a.id.localeCompare(b.id));

const rows = ["id\twave\tafter\trequirement\texample_check\tsources\tbean_leads\tsign_off"];
for (const row of items) rows.push([row.id, row.wave, row.after.join(","), row.task, row.check,
  row.sources.map(s => s.url).join(","), row.pointers.map(p => p.label).join(","), "open"].join("\t"));
const reverse = ["repository\trevision\tpath\tgit_blob\tcandidate_ids\treview"];
for (const file of files) reverse.push([file.line, file.ids.join(","), "unreviewed"].join("\t"));
const unmatched = files.filter(f => !f.ids.length).length;
const template = read(dir + "/view.html");
const data = JSON.stringify({ items, unmatched, total: files.length }).replaceAll("<", "\\u003c");
assert(template.includes("/*DATA*/"), "Map template needs a data slot");
writeFileSync(output + "/map.html", template.replace("/*DATA*/", () => data));
writeFileSync(output + "/map.tsv", rows.join("\n") + "\n");
writeFileSync(output + "/review.tsv", reverse.join("\n") + "\n");
console.log(items.length, "requirements,", items.filter(r => r.pointers.length).length,
  "with Bean leads,", unmatched, "of", files.length, "paths without a candidate ID");
