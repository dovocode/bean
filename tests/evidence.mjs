// Evidence for Rust tests linked from the spreadsheet. No requirement sign-off.
import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { readFileSync, writeFileSync, mkdirSync, mkdtempSync } from "node:fs";
import { arch, cpus, platform, release } from "node:os";
import { join } from "node:path";

const read = file => readFileSync(file, "utf8");
const hash = data => createHash("sha256").update(data).digest("hex");
const digest = file => hash(readFileSync(file));
const command = (name, ...args) => execFileSync(name, args, {encoding: "utf8"}).trim();
const cases = "docs/parity/rust-cases.tsv";
const links = "docs/parity/links.tsv";
const git = (...args) => command("git", ...args);
const cargo = ["test", "--offline", "--locked", "--no-run", "--message-format=json"];

function discover() {
  const tests = new Map(), binaries = new Map();
  const build = command("cargo", ...cargo);
  for (const line of build.split("\n")) {
    const {executable, target, profile} = JSON.parse(line);
    if (!executable || !profile.test || !target.kind.includes("test")) continue;
    const path = "tests/" + target.name + ".rs";
    binaries.set(path, executable);
    const list = command(executable, "--list");
    for (const [, name] of list.matchAll(/^(.+): test$/gm)) {
      tests.set(path + "#" + name, new Set());
    }
  }

  const parents = new Set();
  for (const row of read(links).trimEnd().split("\n").slice(1)) {
    const [id, , , refs] = row.split("\t");
    assert(!parents.has(id) && /^[A-Z]\d\d$/.test(id), "Invalid requirement " + id);
    parents.add(id);
    for (const ref of refs.split(",")) {
      if (!ref.match(/^tests\/\w+\.rs(#|$)/)) continue;
      const matches = [...tests.keys()].filter(k => k === ref || k.startsWith(ref + "#"));
      assert(matches.length, id + " has no runnable test for " + ref);
      for (const key of matches) tests.get(key).add(id);
    }
  }
  assert.equal(parents.size, 270);
  const rows = ["case\trequirements"];
  for (const key of [...tests.keys()].sort()) {
    const ids = [...tests.get(key)].sort();
    if (ids.length) rows.push([key, ids.join(",")].join("\t"));
  }
  return {registry: rows.join("\n") + "\n", binaries};
}

function index(registry) {
  const result = new Map();
  for (const row of registry.trimEnd().split("\n").slice(1)) {
    const [id, parents, extra] = row.split("\t");
    assert(id && !result.has(id) && parents && extra === undefined, "Bad case " + id);
    result.set(id, parents);
  }
  assert(result.size > 0);
  return result;
}

function reconcile(expected, actual) {
  for (const [id, parents] of expected) {
    assert.equal(actual.get(id), parents, id + " missing or changed parents");
  }
  for (const id of actual.keys()) assert(expected.has(id), "Unregistered case " + id);
}

function results(expected, rows) {
  const actual = new Map();
  for (const {id, status, parents} of rows) {
    assert(!actual.has(id), "Duplicate result " + id);
    assert.equal(status, "ok", id + " did not pass");
    actual.set(id, parents);
  }
  reconcile(expected, actual);
}

function context() {
  assert.equal(git("status", "--porcelain"), "", "Commit changes before recording evidence");
  const tools = {};
  for (const tool of ["rustc", "cargo"]) {
    const file = command("rustup", "which", tool);
    tools[tool] = {version: command(tool, "-Vv"), sha256: digest(file)};
  }
  return {
    revision: git("rev-parse", "HEAD"), sourceTree: git("rev-parse", "HEAD^{tree}"),
    registry: digest(cases), links: digest(links), tools, node: digest(process.execPath),
    platform: platform(), release: release(), arch: arch(), cpu: cpus()[0]?.model,
  };
}

function parseResults(test, output, expected) {
  return [...output.matchAll(/^test (\S+) \.\.\. (.+)$/gm)].map(([, name, status]) => {
    const id = test + "#" + name;
    return {id, parents: expected.get(id), status};
  });
}

function checkReport(dir, expected, current) {
  const report = JSON.parse(read(join(dir, "run.json")));
  assert.deepEqual(report.context, current, "Stale revision, inventory or toolchain");
  const rows = [];
  for (const run of report.runs) {
    const log = read(join(dir, run.log));
    assert.equal(hash(log), run.sha256, "Changed log for " + run.test);
    assert.equal(run.exit, 0, "Failed command for " + run.test);
    assert(run.peakKiB > 0 && run.elapsedMs >= 0);
    assert.equal(digest(join(dir, run.log + ".stderr")), run.stderr, "Changed stderr for " + run.test);
    rows.push(...parseResults(run.test, log, expected));
  }
  assert.deepEqual(report.results, rows, "Reported results differ from the logs");
  results(expected, rows);
  console.log(rows.length, "linked Rust cases passed at", current.revision);
}

function run() {
  const current = context();
  const {registry, binaries} = discover();
  const expected = index(read(cases));
  reconcile(expected, index(registry));
  mkdirSync("target/evidence", {recursive: true});
  const dir = mkdtempSync("target/evidence/run-");
  console.log("Evidence directory", dir);
  const report = {context: current, build: ["cargo", ...cargo], runs: [], results: []};
  for (const [test, bin] of binaries) {
    const names = [...expected.keys()].filter(id => id.startsWith(test + "#")).map(id => id.split("#")[1]);
    if (!names.length) continue;
    const args = ["--format", "pretty", "--exact", ...names];
    const log = test.slice(6) + ".log";
    const memory = join(dir, log + ".rss");
    const start = Date.now();
    const out = spawnSync("/usr/bin/time", ["-o", memory, "-f", "%M", bin, ...args], {encoding: "utf8"});
    if (out.error) throw out.error;
    writeFileSync(join(dir, log), out.stdout);
    writeFileSync(join(dir, log + ".stderr"), out.stderr);
    report.runs.push({
      test, log, command: [bin, ...args], binary: digest(bin), sha256: hash(out.stdout), stderr: hash(out.stderr),
      start, elapsedMs: Date.now() - start, peakKiB: Number(read(memory).trim().split("\n").at(-1)),
      exit: out.status, signal: out.signal,
    });
    report.results.push(...parseResults(test, out.stdout, expected));
    writeFileSync(join(dir, "run.json"), JSON.stringify(report, null, 2) + "\n");
  }
  checkReport(dir, expected, context());
}

function selfTest() {
  const registry = "case\trequirements\nlean\tL32\nrocq\tR27\n";
  const expected = index(registry);
  const valid = [...expected].map(([id, parents]) => ({id, parents, status:"ok"}));
  results(expected, valid);
  assert.throws(() => index(registry + "rocq\tR27\n"), /Bad case rocq/);
  assert.throws(() => index(registry + "rocq2\tR27\toptional\n"), /Bad case rocq2/);
  assert.throws(() => results(expected, valid.slice(0, 1)), /rocq missing/);
  assert.throws(() => results(expected, [valid[0], valid[0]]), /Duplicate result lean/);
  for (const status of ["ignored", "FAILED", "inconclusive"]) {
    assert.throws(() => results(expected, [valid[0], {...valid[1], status}]), /rocq did not pass/);
  }
  assert.throws(() => results(expected, [valid[0], {...valid[1], parents:"L32"}]), /rocq missing or changed/);
  results(expected, valid);
}

switch (process.argv[2]) {
  case "list": process.stdout.write(discover().registry); break;
  case "test": selfTest(); break;
  case "run": run(); break;
  case "check": checkReport(process.argv[3], index(read(cases)), context()); break;
  default: throw Error("Use list, test, run or check <directory>");
}
