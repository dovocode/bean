// G11, T31, T36, T48. Compare every explicit edge, including parallel self-loops.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { copyFileSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";

const work = mkdtempSync(join(tmpdir(), "bean-choices-"));
const run = (cmd, ...args) => execFileSync(cmd, args, {
  cwd: work, encoding: "utf8", maxBuffer: 8 * 1024 * 1024, timeout: 120_000,
});
const write = (name, body) => writeFileSync(join(work, name), body);
const jar = process.env.TLA2TOOLS_JAR;
const bean = resolve(process.env.CARGO_TARGET_DIR ?? "target", "debug/bean");

function graph(dot) {
  const names = new Map(), rows = [];
  for (const [, id, value, attrs] of dot.matchAll(/^\s*(-?\d+) \[label="(.*?)"(,.*)?\]/gm)) {
    const name = value.replaceAll('\\"', '');
    names.set(id, name);
    if (/initial=true|style\s*=\s*filled/.test(attrs)) rows.push("start " + name);
  }
  for (const [, from, to, label] of dot.matchAll(/^\s*(-?\d+) -> (-?\d+) \[label="([^"]+)"/gm)) {
    assert(names.has(from) && names.has(to));
    rows.push([names.get(from), label, names.get(to)].join(" | "));
  }
  assert(rows.some(row => row.startsWith("start ")));
  return rows.sort();
}

function check(target, output, expected) {
  const actual = output.trim().split(/\r?\n/).sort();
  const present = new Set(actual);
  for (const edge of expected) assert(present.has(edge), target + " missing " + edge);
  assert.deepEqual(actual, expected, target + " has extra or repeated edges");
}

function typescript(source) {
  write("model.ts", run(bean, "emit", "typescript", source));
  run("tsc", "--strict", "--noUncheckedIndexedAccess", "--exactOptionalPropertyTypes",
      "--target", "es2022", "--module", "commonjs", "main.ts");
  return run("node", "main.js");
}

try {
  assert(jar, "Set TLA2TOOLS_JAR to the local tla2tools.jar");
  execFileSync("cargo", ["build", "--locked", "--offline", "--quiet"]);
  for (const ext of ["cfg", "tla"]) copyFileSync("tests/reference/Choices."+ext, join(work, "Choices."+ext));
  run("java", "-cp", resolve(jar), "tlc2.TLC", "-workers", "1", "-dump", "dot,actionlabels", "choices.dot", "Choices");
  const tlc = graph(readFileSync(join(work, "choices.dot"), "utf8"));
  assert.deepEqual(tlc, ["start door = shut", "start door = open",
    "door = shut | choose | door = shut", "door = shut | choose | door = open",
    "door = shut | stay | door = shut", "door = open | reset | door = shut"].sort());

  write("main.rs", `mod model;
fn main() {
    let mut pending = model::State::starts();
    for state in &pending { println!("start {}", state.snapshot()); }
    let mut seen = std::collections::HashSet::new();
    while let Some(state) = pending.pop() {
        let from = state.snapshot();
        if !seen.insert(state.clone()) { continue; }
        assert!(state.successors("missing").is_empty());
        for action in state.enabled_actions() {
            let successors = state.successors(action);
            assert!(!successors.is_empty());
            for next in successors {
                println!("{from} | {action} | {}", next.snapshot());
                pending.push(next);
            }
        }
    }
}`);
  write("go.mod", "module client\ngo 1.22\n");
  mkdirSync(join(work, "model"));
  write("main.go", `package main
import ("fmt"; "client/model")
func main() {
  pending := bean.Starts()
  seen := map[bean.State]bool{}
  for _, s := range pending { fmt.Println("start", s.Snapshot()) }
  for len(pending) > 0 {
    s := pending[0]
    pending = pending[1:]
    if seen[s] { continue }
    seen[s] = true
    if len(s.Successors("missing")) != 0 { panic("unknown action enabled") }
    for _, action := range s.EnabledActions() {
      successors := s.Successors(action)
      if len(successors) == 0 { panic("disabled action listed") }
      for _, next := range successors {
        fmt.Println(s.Snapshot(), "|", action, "|", next.Snapshot())
        pending = append(pending, next)
      }
    }
  }
}`);
  write("main.ts", `import {State} from "./model";
const pending = State.starts();
const seen = new Set<string>();
for (const state of pending) console.log("start", state.snapshot());
for (const state of pending) {
  const from = state.snapshot();
  if (seen.has(from)) continue;
  seen.add(from);
  if (state.successors("missing").length) throw Error("unknown action enabled");
  for (const action of state.enabledActions()) {
    const successors = state.successors(action);
    if (!successors.length) throw Error("disabled action listed");
    for (const next of successors) {
      console.log(from, "|", action, "|", next.snapshot());
      pending.push(next);
    }
  }
}`);

  for (const name of ["choices", "solved/fifo_broker", "two_phase_commit", "raft_election"]) {
    const source = resolve("examples", name + ".bean");
    const expected = graph(run(bean, "check", source, "--graph"));
    if (name === "choices") assert.deepEqual(expected, tlc);
    write("model.rs", run(bean, "emit", "rust", source));
    run("rustc", "--edition=2021", "main.rs");
    check("Rust", run("./main"), expected);
    write("model/model.go", run(bean, "emit", "go", source));
    check("Go", run("go", "run", "-race", "."), expected);
    check("TypeScript", typescript(source), expected);
    const roots = expected.filter(row => row.startsWith("start ")).length;
    console.log(name, "passed in Bean, Rust, Go and TypeScript.", roots, roots === 1 ? "root," : "roots,", expected.length - roots, "labeled edges.");
  }
  // Weaken just the TypeScript input. This keeps both states and every unlabeled edge.
  const source = readFileSync("examples/choices.bean", "utf8");
  write("broken.bean", source.replace(/  rule stay[^]*?(?=  rule reset)/, ""));
  const mutated = typescript("broken.bean");
  assert.throws(() => check("TypeScript", mutated, tlc), /TypeScript missing door = shut \| stay/);
} finally {
  rmSync(work, {recursive:true, force:true});
}
