// Check record completeness. This cannot authenticate a reviewer or grant approval.
import {requirements} from "./requirements.mjs";
import {readFileSync} from "node:fs";
import {execFileSync} from "node:child_process";
import assert from "node:assert/strict";

const head = () => execFileSync("git",["rev-parse","HEAD"],{encoding:"utf8"}).trim();
const systems = ["Lean", "Rocq", "Bend", "TLA+"];
function template(revision) {
  return {
    revision, report:"", trustReview:"", readerReview:"", releaseReviewer:"",
    migrations:systems.map(system => ({system,revision,reviewer:"",projectHash:"",inputHash:"",
      selectedAt:"",startedAt:"",buildLog:"",testLog:"",workarounds:[]})),
    cases:[...requirements.values()].map(({id,after,check}) => ({
      id,after,check,revision,owner:"",reviewer:"",estimateHours:null,next:"",result:"open",evidence:"",
    })),
  };
}
function validate(record, revision) {
  const issues = [];
  const fail = (id,message) => issues.push(id+" "+message);
  const named = value => typeof value === "string" && value.trim() !== "";
  const normal = value => String(value).trim().toLowerCase();
  const hash = value => typeof value === "string" && /^[a-f0-9]{64}$/.test(value);
  const owners = new Set();
  if (record.revision !== revision) fail("V07","wrong candidate");
  const pending = new Set(requirements.keys());
  for (const row of record.cases) {
    const {id,owner,reviewer,estimateHours,next,check,after,result,revision:commit,evidence} = row;
    if (!pending.delete(id)) { fail("V07","unknown or duplicate "+id); continue; }
    owners.add(normal(owner));
    const expected = requirements.get(id);
    if (!named(owner) || !named(reviewer) || normal(owner) === normal(reviewer) ||
        !Number.isFinite(estimateHours) || estimateHours <= 0 || !named(next)) fail("A07",id+" needs independent assignments, estimate and action");
    if (JSON.stringify(after) !== JSON.stringify(expected.after) || check !== expected.check) fail("A07",id+" changed scope");
    if (result !== "reviewed" || commit !== revision || !hash(evidence)) fail("V07",id+" missing reviewed evidence");
  }
  for (const id of pending) fail("V07","missing "+id);
  const missing = new Set(systems);
  const seen = new Set();
  for (const m of record.migrations) {
    if (!missing.delete(m.system)) fail("V05","duplicate or unknown "+m.system);
    if (!named(m.reviewer) || owners.has(normal(m.reviewer)) ||
        !(Date.parse(m.selectedAt) < Date.parse(m.startedAt))) fail("A09",m.system+" needs independent prior selection");
    for (const h of [m.projectHash,m.inputHash]) {
      if (!hash(h) || seen.has(h)) fail("A09",m.system+" missing or reused holdout");
      seen.add(h);
    }
    if (!hash(m.buildLog) || !hash(m.testLog) || m.revision !== revision ||
        !Array.isArray(m.workarounds) || m.workarounds.length) fail("V05",m.system+" unresolved migration");
  }
  for (const name of missing) fail("V05","missing "+name);
  if (!named(record.releaseReviewer) || owners.has(normal(record.releaseReviewer)) ||
      !hash(record.trustReview) || !hash(record.readerReview) || !/^https:\/\/[^/]+\/.+/.test(record.report))
    fail("V07","missing independent review, trust and readability records or public report");
  return issues;
}

const [mode,path] = process.argv.slice(2);
if (mode === "template") console.log(JSON.stringify(template(head()), null, 2));
else if (mode === "check") {
  const issues = validate(JSON.parse(readFileSync(path,"utf8")),head());
  if (issues.length) { console.error(issues.join("\n")); process.exitCode = 1; }
  else console.log("Required fields present. Verify authors, signatures and artifacts independently.");
} else if (mode === "test") {
  const sample = template("fixture");
  const digest = i => i.toString(16).padStart(64,"0");
  assert(validate(sample,"fixture").length >= requirements.size);
  for (const row of sample.cases) Object.assign(row,{owner:"dev",reviewer:"reader",estimateHours:1,next:"review",result:"reviewed",evidence:digest(1)});
  sample.migrations.forEach((m,i) => Object.assign(m,{reviewer:"tester",projectHash:digest(10+2*i),
    inputHash:digest(11+2*i),selectedAt:"2026-01-01",startedAt:"2026-01-02",buildLog:digest(2),testLog:digest(3)}));
  Object.assign(sample,{report:"https://example.invalid/review",releaseReviewer:"reader",trustReview:digest(4),readerReview:digest(5)});
  assert.deepEqual(validate(sample,"fixture"),[]);
  for (const [id,edit] of [
    ["A07", r => r.cases[0].reviewer = " DEV "],
    ["A07", r => r.cases[1].estimateHours = 0],
    ["A09", r => r.migrations[1].selectedAt = "2026-01-03"],
    ["A09", r => r.migrations[2].inputHash = r.migrations[0].inputHash],
    ["V05", r => r.migrations.pop()],
    ["V05", r => r.migrations[0].workarounds.push("skip test")],
    ["V07", r => r.cases.pop()],
    ["V07", r => r.cases[4].revision = "older"],
    ["V07", r => r.cases[3].result = "open"],
    ["V07", r => r.readerReview = ""],
  ]) {
    const bad = structuredClone(sample);
    edit(bad);
    assert(validate(bad,"fixture").some(message => message.startsWith(id)));
  }
} else throw Error("Use template, check FILE or test");
