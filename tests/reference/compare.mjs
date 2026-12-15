// Run from the repository root with TLA2TOOLS_JAR pointing to tla2tools.jar.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { copyFileSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { createRequire } from "node:module";

const jar = process.env.TLA2TOOLS_JAR;
if (!jar) throw new Error("Set TLA2TOOLS_JAR to the path to tla2tools.jar.");

const work = mkdtempSync(join(tmpdir(), "bean-peterson-"));
try {
  for (const file of ["Peterson.tla", "Peterson.cfg"]) {
    copyFileSync(join("tests/reference", file), join(work, file));
  }
  execFileSync("java", ["-cp", resolve(jar), "tlc2.TLC", "-workers", "1",
    "-dump", "dot", "states.dot", "Peterson"], { cwd: work });
  const dot = readFileSync(join(work, "states.dot"), "utf8");
  const phases = ["idle", "requesting", "waiting", "checking turn", "inside"];
  const referenceStates = new Map();
  for (const line of dot.split("\n")) {
    const node = line.match(/^(-?\d+) \[label=/);
    if (!node) continue;
    const label = line.replaceAll('\\"', '"');
    const [, left, right] = label.match(/pc = <<"([a-z ]+)", "([a-z ]+)">>/);
    const [, turn] = label.match(/turn = ([12])/);
    assert(phases.includes(left) && phases.includes(right));
    referenceStates.set(node[1], [phases.indexOf(left), phases.indexOf(right), Number(turn) - 1].join(","));
  }
  const referenceEdges = new Set();
  for (const [, from, to] of dot.matchAll(/^(-?\d+) -> (-?\d+)/gm)) {
    assert(referenceStates.has(from) && referenceStates.has(to));
    referenceEdges.add(referenceStates.get(from) + " -> " + referenceStates.get(to));
  }
  assert(referenceStates.size > 0 && referenceEdges.size > 0);

  const example = "examples/peterson.bean";
  const ts = execFileSync("cargo", ["run", "--quiet", "--", "emit", "typescript", example]);
  writeFileSync(join(work, "peterson.ts"), ts);
  execFileSync("tsc", ["--strict", "--noUncheckedIndexedAccess", "--target", "es2022",
    "--module", "commonjs", "peterson.ts"], { cwd: work });
  const { State } = createRequire(import.meta.url)(join(work, "peterson.js"));
  const actions = [...readFileSync(example, "utf8").matchAll(/^  action (.+)$/gm)].map(match => match[1]);
  function key(state) {
    return ["left phase", "right phase", "turn"].map(field => {
      const value = state.value(field);
      assert(Number.isInteger(value));
      return value;
    }).join(",");
  }
  const initial = State.start();
  const states = new Map([[key(initial), initial]]);
  const edges = new Set();
  for (const [from, state] of states) {
    for (const action of actions) {
      const next = state.step(action);
      if (next === undefined) continue;
      const to = key(next);
      edges.add(from + " -> " + to);
      if (!states.has(to)) states.set(to, next);
    }
  }
  assert.deepEqual(new Set(states.keys()), new Set(referenceStates.values()));
  assert.deepEqual(edges, referenceEdges);
  console.log(`Peterson: Bean and TLC agree on all ${states.size} states and ${edges.size} directed edges.`);
} finally {
  rmSync(work, { recursive: true, force: true });
}
