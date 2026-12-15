// Run the examples and command comparisons linked from the requirements map.
// A command passing is evidence about that invocation only.
import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdtempSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { requirements } from "../docs/parity/requirements.mjs";

const [mode, root, argument] = process.argv.slice(2);
const read = path => readFileSync(path, "utf8");
const digest = path => createHash("sha256").update(readFileSync(path)).digest("hex");
const suite = "tests/parity.sh";
const stages = [...read(suite).matchAll(/^run_comparison (?:node|bash) (\S+)/gm)].map(m => m[1]);
const standalone = [
  "tests/reference/typeset.sh",
  "tests/reference/handlers.sh", "tests/reference/workloads.sh",
  "tests/reference/tariffs.sh", "tests/reference/sorts.sh",
  "tests/checkout.sh", "tests/native.sh", "tests/native-arm64.sh",
  "tests/solvers.sh", "tests/node.sh", "tests/python.sh", "tests/wasm.sh",
  "tests/webgpu.sh", "tests/metal.sh", "tests/reference/compare_gpu.sh", "tests/reference/compare_bend.sh",
];
const pointers = new Set([...requirements.values()].flatMap(r => r.pointers));
const examples = [...pointers].filter(p => /^examples\/[\w/]+\.bean$/.test(p)).sort();
const commands = new Map([
  ...[suite, ...standalone].map(p => [p, ["bash", p]]),
  ["tests/reference/projects.mjs", ["node","tests/reference/projects.mjs","audit"]],
  ...examples.map(p => [p, [join(process.env.CARGO_TARGET_DIR ?? "target", "debug/bean"),
    p === "examples/swap.bean" ? "prove" : "check", p]]),
]);
for (const path of pointers) {
  if (/\.(mjs|sh|bean)$/.test(path)) {
    assert(commands.has(path) || stages.includes(path), "Missing command for " + path);
  }
}

function inspect(path, exit, out, err) {
  if (exit !== 0) {
    if (path === "tests/reference/typeset.sh" && exit === 2 && err.trim() === "TLA2TeX needs LaTeX.") return "blocked";
    if (path === "tests/reference/projects.mjs" && exit === 2 && /^Missing pinned source:/.test(err)) return "blocked";
    if (path === "tests/reference/workloads.sh" && exit === 2 && /^Missing Bend reference:/.test(err)) return "blocked";
    if (path === "tests/reference/sorts.sh" && exit === 2 && /^Missing pinned Rocq fixture:/.test(err)) return "blocked";
    if (path === "tests/metal.sh" && exit === 2 && err.trim() === "Metal execution requires macOS.") return "blocked";
    if (path === "tests/native-arm64.sh" && /Native ARM64 verification requires/.test(err)) return "blocked";
    return "failed";
  }
  if (path === suite) {
    const done = [...out.matchAll(/^Completed (\S+)$/gm)].map(m => m[1]);
    assert.deepEqual(done, stages, "Missing, duplicate or reordered comparison");
  }
  if (path.endsWith(".bean")) assert.match(out, /^(Verified |Proved |ALL PROOFS CHECK)/m);
  if (path === "tests/metal.sh" && !/^Metal: .+/m.test(out)) return "unknown adapter";
  if (path.endsWith("gpu.sh")) {
    if (/llvmpipe|lavapipe|swiftshader|fallback|software/i.test(err)) return "software";
    const adapter = path.endsWith("compare_gpu.sh") ? /^WebGPU: .+ \(native\)$/m : /^Open(GL ES|CL): .+/m;
    if (!adapter.test(err)) return "unknown adapter";
  }
  return "passed";
}

function capture(dir, path, argv) {
  const name = path.replaceAll("/", "_");
  const start = Date.now();
  const rss = join(dir, name + ".rss");
  const result = spawnSync("/usr/bin/time", ["-o", rss, "-f", "%x %M", ...argv], {
    maxBuffer: 64 * 1024 * 1024,
    env: {...process.env, CARGO_NET_OFFLINE: "true"},
  });
  if (result.error) throw result.error;
  const run = {path, argv, exit: result.status, start, elapsedMs: Date.now() - start};
  for (const stream of ["stdout", "stderr"]) {
    const file = join(dir, name + "." + stream);
    writeFileSync(file, result[stream], {flag:"wx"});
    run[stream] = digest(file);
  }
  run.peakKiB = Number(read(rss).trim().split(" ").at(-1));
  run.memory = digest(rss);
  console.log(path, "exit", run.exit);
  return run;
}

function checkRuns(dir, runs) {
  assert.deepEqual(runs.map(r => [r.path, r.argv]), [...commands], "Command list changed");
  const status = new Map();
  for (const run of runs) {
    const name = join(dir, run.path.replaceAll("/", "_"));
    assert.equal(digest(name + ".rss"), run.memory);
    assert.equal(read(name + ".rss").trim().split("\n").at(-1), run.exit + " " + run.peakKiB);
    for (const stream of ["stdout", "stderr"]) assert.equal(digest(name + "." + stream), run[stream]);
    const state = inspect(run.path, run.exit, read(name + ".stdout"), read(name + ".stderr"));
    status.set(run.path, state);
    if (run.path === suite && state === "passed") {
      for (const stage of stages) status.set(stage, "passed");
    }
  }
  return status;
}

function report(rust, status) {
  const passed = new Map();
  for (const {id, parents} of rust.results) {
    for (const parent of parents.split(",")) {
      if (!passed.has(parent)) passed.set(parent, []);
      passed.get(parent).push(id);
    }
  }
  const lines = ["id\trequirement\tpassed_rust_cases\tpassed_commands\tsoftware_only\tblocked\tfailed\tacceptance_check\trevision\tsign_off"];
  for (const {id, task, check, pointers} of requirements.values()) {
    if (!pointers.length) continue;
    const select = (...states) => pointers.filter(p => states.includes(status.get(p))).join(",");
    const cases = (passed.get(id) ?? []).join(",");
    const runs = select("passed");
    const software = select("software");
    const blocked = select("blocked", "unknown adapter");
    const failed = select("failed");
    lines.push([id, task, cases, runs, software, blocked || (!cases && !runs && !software && !failed ? "no result" : ""),
      failed, check, rust.context.revision, "open"].join("\t"));
  }
  return lines.join("\n") + "\n";
}

if (mode === "test") {
  const ok = stages.map(s => "Completed " + s).join("\n");
  assert.equal(inspect(suite, 0, ok, ""), "passed");
  for (const text of [ok.split("\n").slice(1).join("\n"), ok + "\n" + ok]) {
    assert.throws(() => inspect(suite, 0, text, ""), /Missing, duplicate/);
  }
  assert.equal(inspect("tests/reference/compare_gpu.sh", 0, "", "WebGPU: llvmpipe (fallback)"), "software");
  assert.equal(inspect("tests/webgpu.sh", 0, "", ""), "unknown adapter");
  assert.equal(inspect("tests/native-arm64.sh", 1, "", "Native ARM64 verification requires Linux aarch64"), "blocked");
  assert.equal(inspect("tests/native.sh", 1, "", ""), "failed");
  assert.equal(inspect("tests/metal.sh", 2, "", "Metal execution requires macOS.\n"), "blocked");
  assert.equal(inspect("tests/metal.sh", 2, "", "Shader error"), "failed");
  assert.equal(inspect("tests/metal.sh", 0, "", ""), "unknown adapter");
} else {
  assert(root && (mode === "run" || (mode === "check" && argument)),
    "Use run <Rust evidence directory> or check <Rust evidence directory> <command directory>");
  const checkRust = () => execFileSync(process.execPath, ["tests/evidence.mjs", "check", root], {stdio:"inherit"});
  checkRust();
  const rust = JSON.parse(read(join(root, "run.json")));
  const dir = mode === "run" ? mkdtempSync(join(root, "commands-")) : argument;
  console.log("Command directory", dir);
  const manifest = join(dir, "commands.json");
  const sheet = join(dir, "linked.tsv");
  if (mode === "run") {
    const runs = [];
    for (const [path, argv] of commands) {
      runs.push(capture(dir, path, argv));
      writeFileSync(manifest, JSON.stringify({context:rust.context, runs}, null, 2) + "\n");
    }
    checkRust();
  }
  const data = JSON.parse(read(manifest));
  assert.deepEqual(data.context, rust.context, "Wrong Rust run or revision");
  const status = checkRuns(dir, data.runs);
  const text = report(rust, status);
  if (mode === "run") writeFileSync(sheet, text, {flag:"wx"});
  assert.equal(read(sheet), text, "Linked spreadsheet differs from recorded commands");
  for (const [path, state] of status) {
    if (state !== "passed") console.log(state, path);
    if (state === "failed") process.exitCode = 1;
    else if (state !== "passed" && !process.exitCode) process.exitCode = 2;
  }
}
