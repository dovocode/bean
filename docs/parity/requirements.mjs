import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

const dir = "docs/parity";
const read = path => readFileSync(new URL("../../" + path, import.meta.url), "utf8");

export const requirements = new Map();
// Keep the reviewed ID ranges independent of the two editable tables.
const ranges = { A:10, U:10, P:16, G:18, V:8, L:60, R:48, B:48, T:52 };
for (const name of ["bean", "lean", "rocq", "bend", "tla"]) {
  const path = dir + "/" + name + ".md";
  for (const line of read(path).split("\n")) {
    if (!/^\| [A-Z]\d/.test(line)) continue;
    const [, id, task, check, end] = line.split("|").map(cell => cell.trim());
    assert.match(id, /^[A-Z]\d{2}$/);
    assert(task && check && end === "" && !requirements.has(id), "Invalid or duplicate " + id);
    requirements.set(id, { id, task, check, path, next: [] });
  }
}
for (const [prefix, count] of Object.entries(ranges)) {
  for (let i = 1; i <= count; i++) {
    const id = prefix + String(i).padStart(2, "0");
    assert(requirements.has(id), "Missing requirement " + id);
  }
}
assert.equal(requirements.size, Object.values(ranges).reduce((a,b) => a+b),
  "Review new requirements and update the ID ranges");

for (const line of read(dir + "/links.tsv").trimEnd().split("\n").slice(1)) {
  const [id, after, sources, bean, extra] = line.split("\t");
  const row = requirements.get(id);
  assert(row && !row.after && extra === undefined && bean && after && sources,
    "Unknown, duplicate or incomplete link " + id);
  assert.equal(after === "-", id === "A01", "Only A01 starts without a prerequisite");
  assert.equal(after === "ALL", id === "V07", "Only V07 collects all requirements");
  row.after = after === "ALL" ? [...requirements.keys()].filter(k => k !== id)
    : after === "-" ? [] : after.split(",");
  assert.equal(new Set(row.after).size, row.after.length, "Duplicate dependency for " + id);
  for (const key of row.after) {
    assert(requirements.has(key), "Unknown dependency " + key + " for " + id);
    requirements.get(key).next.push(id);
  }
  row.sources = sources.split(",");
  row.pointers = bean === "-" ? [] : bean.split(",");
}
for (const row of requirements.values()) assert(row.after, "Missing map entry " + row.id);


export function matchesSource(key, reference) {
  return /[:/]$/.test(reference) ? key.startsWith(reference) : key === reference;
}
