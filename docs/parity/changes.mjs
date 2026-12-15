// Compare two inventories produced by sources.mjs without downloading either release.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { requirements, matchesSource } from "./requirements.mjs";

function inventory(text) {
  const [header, ...lines] = text.trimEnd().split("\n");
  assert.equal(header, "repository\trevision\tpath\tgit_blob");
  const revisions = new Map(), files = new Map();
  for (const line of lines) {
    const [repo, revision, path, blob, extra] = line.split("\t");
    assert(/^[^/]+\/[^/]+$/.test(repo) && path && extra === undefined, "Bad entry " + line);
    for (const sha of [revision, blob]) assert.match(sha, /^[a-f0-9]{40}$/);
    const key = repo.split("/")[1] + ":" + path;
    assert(!files.has(key), "Duplicate " + key);
    assert(!revisions.has(repo) || revisions.get(repo) === revision, "Mixed revisions of " + repo);
    revisions.set(repo, revision);
    files.set(key, {repo, revision, blob});
  }
  assert(files.size, "Empty inventory");
  return files;
}

function changes(before, after) {
  const old = inventory(before), current = inventory(after);
  const rows = ["change\tfile\told_revision\tnew_revision\told_blob\tnew_blob\tdirect_ids"];
  const reopen = new Set();
  for (const key of [...new Set([...old.keys(), ...current.keys()])].sort()) {
    const a = old.get(key), b = current.get(key);
    if (a && b) assert.equal(a.repo, b.repo, "Ambiguous repository " + key);
    if (a?.blob === b?.blob) continue;
    const direct = [];
    for (const {id, sources} of requirements.values()) {
      if (sources.some(ref => matchesSource(key, ref))) direct.push(id);
    }
    if (!direct.length) direct.push("A04");
    for (const id of direct) reopen.add(id);
    rows.push([!a ? "added" : !b ? "removed" : "changed", key, a?.revision, b?.revision,
      a?.blob, b?.blob, direct.sort().join(",")].join("\t"));
  }
  // Iterating a Set also visits newly added consumers.
  for (const id of reopen) {
    for (const next of requirements.get(id).next) reopen.add(next);
  }
  return {rows, reopen: [...reopen].sort()};
}

if (process.argv[2] === "test") {
  const file = "leanprover/lean4\t" + "1".repeat(40) + "\tsrc/kernel/type_checker.cpp\t" + "2".repeat(40);
  const header = "repository\trevision\tpath\tgit_blob\n";
  const added = file.replace("src/kernel/type_checker.cpp", "never-seen");
  const old = header + file + "\n" + added + "\n";
  assert.deepEqual(changes(old, header + added + "\n" + file).reopen, []);
  const changed = changes(old, old.replace("2".repeat(40), "3".repeat(40)));
  assert(changed.rows[1].startsWith("changed\tlean4:src/kernel/type_checker.cpp"));
  for (const id of ["L05", "L13", "V07"]) assert(changed.reopen.includes(id), id);
  const moved = changes(old, old.replace("never-seen", "moved"));
  assert.deepEqual(moved.rows.slice(1).map(row => row.split("\t")[0]), ["added", "removed"]);
  assert(moved.reopen.includes("A04") && moved.reopen.includes("V07"));
  assert.throws(() => changes(old, old + file), /Duplicate/);
  assert.throws(() => changes(old, old.replace("1".repeat(40), "4".repeat(40))), /Mixed revisions/);
} else {
  assert.equal(process.argv.length, 4, "Pass previous and candidate files.tsv paths");
  const read = path => readFileSync(path, "utf8");
  const {rows, reopen} = changes(read(process.argv[2]), read(process.argv[3]));
  console.log(rows.join("\n"));
  console.error(rows.length - 1, "changed paths.", reopen.length, "requirements to reopen.", reopen.join(","));
  if (reopen.length) process.exitCode = 1;
}
