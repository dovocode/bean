// G11, T31, T36, T48. Compare every explicit edge, including parallel self-loops.
import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { copyFileSync, existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";

const work = mkdtempSync(join(tmpdir(), "bean-choices-"));
const run = (cmd, ...args) => execFileSync(cmd, args, {
  cwd: work, encoding: "utf8", maxBuffer: 8 * 1024 * 1024, timeout: 120_000,
});
const write = (name, body) => writeFileSync(join(work, name), body);
const jar = process.env.TLA2TOOLS_JAR;
const bean = resolve(process.env.CARGO_TARGET_DIR ?? "target", "debug/bean");

function graph(dot, state = x => x.replaceAll('"', ''), action = x => x) {
  const names = new Map(), rows = [];
  for (const [, id, value, attrs] of dot.matchAll(/^\s*(-?\d+) \[label="((?:\\.|[^"\\])*)"(,.*)?\]/gm)) {
    const name = value.replaceAll('\\"', '"');
    names.set(id, state(name));
    if (/initial=true|style\s*=\s*filled/.test(attrs)) rows.push("start " + names.get(id));
  }
  for (const [, from, to, label] of dot.matchAll(/^\s*(-?\d+) -> (-?\d+) \[label="([^"]+)"/gm)) {
    assert(names.has(from) && names.has(to));
    rows.push([names.get(from), action(label), names.get(to)].join(" | "));
  }
  assert(rows.some(row => row.startsWith("start ")));
  return rows.sort();
}

// Compare all outgoing edges of each full state with its symmetry representative.
// The acting core travels with its line and value when core numbers change.
function checkSymmetry() {
  const source = readFileSync("examples/solved/mesi_symmetric.bean", "utf8");
  const project = state => {
    const fields = Object.fromEntries(state.split(", ").map(field => field.split(" = ")));
    const cores = [1,2,3,4].map(i => {
      const line = fields[`cores ${i} line`], value = fields[`cores ${i} val`];
      assert(line && value);
      return line + ":" + value;
    });
    return {cores, key: JSON.stringify([fields.memory, fields.latest, [...cores].sort()])};
  };
  function read(model, count) {
    write("cache.bean", model);
    const rows = graph(run(bean, "check", "cache.bean", "--graph"));
    const outgoing = new Map(), roots = [];
    for (const row of rows) {
      if (row.startsWith("start ")) {
        roots.push(project(row.slice(6)).key);
        continue;
      }
      const [from, label, to] = row.split(" | ");
      const [, action, core] = label.match(/^(.+) \(([1-4])\)$/);
      if (!outgoing.has(from)) outgoing.set(from, []);
      outgoing.get(from).push([action, project(from).cores[Number(core)-1], project(to).key].join("|"));
    }
    assert.equal(outgoing.size, count);
    const groups = new Map();
    for (const [state, edges] of outgoing) {
      const {key} = project(state);
      edges.sort();
      if (groups.has(key)) assert.deepEqual(edges, groups.get(key), state);
      groups.set(key, edges);
    }
    assert.equal(groups.size, 198);
    return {roots, groups};
  }
  const full = read(source.replaceAll("symmetric group", "group"), 1920);
  assert.deepEqual(read(source, 198), full);
  console.log("MESI matched all 1,920 states and their labeled successors to 198 symmetry representatives.");
}

// TLC 2.19 labels actions by operator name and drops their arguments. Check the
// original Spec first, then expose each finite binding with a named conjunction.
// Folding the binding names must reproduce the original labeled multigraph.
function distributed(name, values, actions, state, expected) {
  const cfg = readFileSync("tests/reference/" + name + ".cfg", "utf8");
  copyFileSync("tests/reference/" + name + ".tla", join(work, name + ".tla"));
  write(name + ".cfg", cfg);
  function dump(module, translate) {
    run("java", "-cp", resolve(jar), "tlc2.TLC", "-workers", "1", "-metadir", module + "-states",
      "-dump", "dot,actionlabels", module + ".dot", module);
    return graph(readFileSync(join(work, module + ".dot"), "utf8"), state, translate);
  }
  const original = dump(name, op => {
    assert(Object.hasOwn(actions, op), "Unknown TLC action " + op);
    return actions[op][0];
  });
  const labels = new Map(), definitions = [];
  for (const [op, [label, arity]] of Object.entries(actions)) {
    const tuples = arity === 0 ? [[]] : arity === 1 ? values.map(n => [n]) :
      values.flatMap(n => values.map(m => [n,m]));
    for (const args of tuples) {
      const key = "Observe_" + [op, ...args].join("_");
      const call = args.length ? op + "(" + args.map(v => JSON.stringify(v)).join(", ") + ")" : op;
      labels.set(key, args.length ? label + " (" + args.join(", ") + ")" : label);
      definitions.push(key + " == TRUE /\\ " + call);
    }
  }
  const module = name + "Labels";
  write(module + ".tla", ["---- MODULE " + module + " ----", "EXTENDS " + name,
    ...definitions, "Observe == " + [...labels.keys()].join(" \\/ "), "===="].join("\n"));
  write(module + ".cfg", cfg.replace("SPECIFICATION Spec", "INIT Init\nNEXT Observe").replace(/^PROPERTY .*$/gm, ""));
  const bound = dump(module, key => {
    assert(labels.has(key), "Missing TLC binding for " + key);
    return labels.get(key);
  });
  assert.deepEqual(bound.map(row => row.replace(/ \([^()]*\) \| /, " | ")).sort(), original);
  if (name === "TwoPhaseCommit") {
    // TMAbort has an existential guard. TLC emits an identical edge for
    // every aborted RM. Validate the witness count before comparing choices.
    const counts = new Map();
    for (const row of bound) counts.set(row, (counts.get(row) ?? 0) + 1);
    for (const [row, count] of counts) {
      const [from, action] = row.split(" | ");
      const witnesses = (from.match(/rm\d state = aborted/g) ?? []).length;
      assert.equal(count, action === "tm abort" ? witnesses : 1, row);
    }
    assert.deepEqual([...counts.keys()], expected);
  } else if (name === "FifoBroker") {
    assert.deepEqual(bound.map(row => row.replace(/enqueue \((normal|urgent)\)/, "enqueue $1")).sort(), expected);
  } else {
    assert.deepEqual(bound, expected);
  }
}

function bagState(label) {
  const values = new Map(label.split("\\n").map(line => line.slice(4).split(" = ")));
  const fields = [];
  for (const name of ["basket", "extras", "delivery", "leftovers", "kinds"]) {
    const value = values.get(name);
    assert(value, "Missing " + name + " in " + label);
    for (const fruit of ["apple", "pear"]) {
      const count = name === "kinds" ? Number(value.includes('"' + fruit + '"')) :
        (value.match(new RegExp(fruit + " \\|-> (\\d+)"))?.[1] ?? 0);
      fields.push(name + " " + fruit + " = " + count);
    }
  }
  return [...fields, "phase = " + values.get("phase")].join(", ");
}

function fifoState(label) {
  const [, accepting] = label.match(/accepting = (\d)/);
  const [, last] = label.match(/lastServed = "(\w+)"/);
  const [, queue] = label.match(/jobs = <<([^>]*)>>/);
  const jobs = [...queue.matchAll(/"(\w+)"/g)].map(m => m[1]);
  const fields = ["jobs len = " + jobs.length];
  for (let i = 0; i < 3; i++) fields.push("jobs slot " + i + " = " + (jobs[i] ?? "normal"));
  return [...fields, "accepting = " + accepting, "last served = " + last].join(", ");
}

// Translate each source from scratch. PlusCal inserts an extra stutter only
// after both processes reach Done. Bean adds temporal stutters implicitly.
function compareCheckout(expected) {
  const actions = {Pay: "customer pay", Leave: "customer leave", CheckPayment: "cashier check payment",
    Email: "cashier email", PrintReceipt: "cashier print", Terminating: "done"};
  const positions = {Pay: 1, Leave: 2, CheckPayment: 1, Email: 2, PrintReceipt: 3, Done: 0};
  function state(label) {
    const [, customer, cashier] = label.match(/pc = <<"([a-zA-Z]+)", "([a-zA-Z]+)">>/);
    const [, paid] = label.match(/paid = (\d+)/);
    const [, waiting] = label.match(/waiting = (\d+)/);
    return `customer position = ${positions[customer]}, cashier position = ${positions[cashier]}, waiting = ${waiting}, paid = ${paid}`;
  }
  const done = "customer position = 0, cashier position = 0, waiting = 0, paid = 1";
  for (const name of ["Checkout", "CheckoutBraces"]) {
    copyFileSync("tests/reference/" + name + ".tla", join(work, name + ".tla"));
    run("java", "-cp", resolve(jar), "pcal.trans", name + ".tla");
    assert.match(readFileSync(join(work, name + ".cfg"), "utf8"), /^SPECIFICATION Spec$/m);
    const checked = run("java", "-cp", resolve(jar), "tlc2.TLC", "-workers", "1", "-metadir", name + "-states",
      "-dump", "dot,actionlabels", name + ".dot", name);
    const stale = /has changed since its last translation/;
    assert.doesNotMatch(checked, stale);
    const rows = graph(readFileSync(join(work, name + ".dot"), "utf8"), state, key => actions[key]);
    assert.deepEqual(rows, [...expected, done + " | done | " + done].sort(), name);
    // SANY only warns about a stale translation. The old graph still passes TLC.
    const translated = readFileSync(join(work, name + ".tla"), "utf8");
    write(name + ".tla", translated.replace("paid := 1", "paid := 0"));
    assert.match(run("java", "-cp", resolve(jar), "tla2sany.SANY", name + ".tla"), stale);
  }
  const labels = `----------------------------- MODULE Labels -----------------------------
EXTENDS Integers
(* --algorithm Labels
variable count = 0;
begin
  while count < 2 do
    count := count + 1;
  end while;
end algorithm; *)
===========================================================================`;
  write("Labels.tla", labels);
  const translate = (...options) => run("java", "-cp", resolve(jar), "pcal.trans",
    "-label", "-termination", ...options, "Labels.tla");
  translate("-nocfg");
  assert(!existsSync(join(work, "Labels.cfg")));
  const first = readFileSync(join(work, "Labels.tla"), "utf8");
  assert.match(first, /Lbl_1 ==/);
  assert.match(first, /Termination == <>\(pc = "Done"\)/);
  write("Labels.tla", labels);
  translate();
  assert.equal(first, readFileSync(join(work, "Labels.tla"), "utf8"));
  assert.match(readFileSync(join(work, "Labels.cfg"), "utf8"), /^PROPERTY Termination$/m);
  run("java", "-cp", resolve(jar), "tlc2.TLC", "-workers", "1", "-metadir", "label-states", "Labels");
}

function comparePrices() {
  copyFileSync("tests/reference/Prices.tla", join(work, "Prices.tla"));
  write("Prices.cfg", "INIT Init\nNEXT Next\nINVARIANT Check\n");
  const tlc = run("java", "-cp", resolve(jar), "tlc2.TLC", "-workers", "1",
    "-metadir", "prices-states", "Prices");
  const readPrice = expr => run(bean, "run", resolve("examples/array_prices.bean"), expr).split(" ")[0];
  assert.equal(readPrice("change_two_prices(true) == change_two_prices(false)"), "true");
  assert.equal(readPrice("change_two_prices(true) == prices()"), "false");
  const prices = ["change_one_price(1, 0)", "change_one_price(0, 0)", "change_one_price(1, 1)",
    ...[0, 1, 2].map(i => `array_get(change_two_prices(false), ${i})`)].map(readPrice);
  assert.equal(tlc.match(/^<<.+>>$/m)?.[0], "<<" + prices.join(", ") + ">>");
  console.log("Nested price changes and both update orders agreed with TLC.");
}

// Removing fairness changes the allowed runs, leaving the explicit edges
// intact. Replay both counterexamples even if the tools choose different jobs.
function replayUnfairBroker(source, expected) {
  function reject(cmd, ...args) {
    const result = spawnSync(cmd, args, {cwd: work, encoding: "utf8", timeout: 120_000});
    assert(result.status > 0, "Expected a checked failure from " + cmd);
    return result.stdout + result.stderr;
  }
  write("unfair.bean", readFileSync(source, "utf8").replace("fair action", "action"));
  write("FifoBroker.tla", readFileSync(join(work, "FifoBroker.tla"), "utf8")
    .replace(" /\\ WF_vars(Process)", ""));
  const native = reject(bean, "check", "unfair.bean");
  const tlc = reject("java", "-cp", resolve(jar), "tlc2.TLC", "-workers", "1",
    "-metadir", "unfair-states", "FifoBroker");
  assert.match(native, /stutters forever at:/);
  assert.match(tlc, /Temporal properties were violated/);
  assert.match(tlc, /State \d+: Stuttering/);

  function replay(steps) {
    let from;
    for (const [action, to] of steps) {
      const row = from ? [from, action, to].join(" | ") : "start " + to;
      assert(expected.includes(row), "Invalid counterexample step " + row);
      from = to;
    }
    assert.match(from, /^jobs len = [1-3], .*accepting = 0,/);
    assert(expected.some(row => row.startsWith(from + " | process next | ")));
    return from;
  }
  const last = replay([...native.matchAll(/^  (?:initial: |step \d+: (.*?) -> )(.+)$/gm)]
    .map(([, action, state]) => [action, state]));
  assert(native.includes("stutters forever at: " + last + " ("));
  const actions = {Close: "close intake", Process: "process next"};
  const steps = [];
  for (const [, op, body] of tlc.matchAll(/^State \d+: <(\w+)[^\n]*\n([^\n]+\n[^\n]+\n[^\n]+)/gm)) {
    const state = fifoState(body);
    const action = op === "Enqueue" ?
      "enqueue " + body.match(/"(\w+)"\s*>>/)[1] : actions[op];
    steps.push([action, state]);
  }
  assert.equal(steps.length + 1, Number(tlc.match(/State (\d+): Stuttering/)[1]));
  replay(steps);
}

function commitState(label) {
  const [, tm] = label.match(/tm = "([a-z]+)"/);
  const fields = ["tm = " + tm];
  for (const [, member, value] of label.matchAll(/(rm\d+) \|-> "([a-z]+)"/g)) {
    fields.push(member + " state = " + value);
  }
  return fields.join(", ");
}

function raftState(label) {
  const fields = [];
  for (const key of ["role", "term", "votedFor", "votes"]) {
    const [, sequence] = label.match(new RegExp(key + " = <<([^>]+)>>"));
    sequence.split(", ").forEach((value, i) => {
      const field = key === "votedFor" ? "voted for" : key;
      fields.push("nodes " + (i + 1) + " " + field + " = " + value.replaceAll('"', ""));
    });
  }
  return fields.join(", ");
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

  for (const name of ["choices", "checkout_process", "atomic_counter", "fruit_bags", "solved/fifo_broker", "two_phase_commit", "raft_election"]) {
    const source = resolve("examples", name + ".bean");
    const expected = graph(run(bean, "check", source, "--graph"));
    if (name === "choices") assert.deepEqual(expected, tlc);
    if (name === "checkout_process") compareCheckout(expected);
    if (name === "atomic_counter") {
      for (const file of ["TwoWriters.tla", "Writer.tla", "TwoWriters.cfg"]) {
        copyFileSync("tests/reference/" + file, join(work, file));
      }
      run("java", "-cp", resolve(jar), "tlc2.TLC", "-workers", "1", "-metadir", "writers-states",
        "-dump", "dot,actionlabels", "writers.dot", "TwoWriters");
      const state = label => {
        const values = Object.fromEntries([...label.matchAll(/(\w+) = (-?\d+)/g)].map(([, k, v]) => [k, v]));
        return `first position = ${values.first}, second position = ${values.second}, total = ${values.total}, first saw = ${values.a}, second saw = ${values.b}`;
      };
      assert.deepEqual(graph(readFileSync(join(work, "writers.dot"), "utf8"), state,
        key => key.toLowerCase() + " add"), expected);
    }
    if (name === "fruit_bags") distributed("FruitBags", [], {
      Pick: ["pick", 0], PickAgain: ["pick again", 0], Pack: ["pack", 0],
      SortFruit: ["sort", 0], Repack: ["repack", 0],
    }, bagState, expected);
    if (name === "solved/fifo_broker") distributed("FifoBroker", ["normal", "urgent"], {
      Enqueue: ["enqueue", 1], Close: ["close intake", 0], Process: ["process next", 0],
    }, fifoState, expected);
    if (name === "solved/fifo_broker") replayUnfairBroker(source, expected);
    if (name === "two_phase_commit") distributed("TwoPhaseCommit", ["rm1","rm2","rm3"], {
      TMCommit: ["tm commit", 0], TMAbort: ["tm abort", 0],
      Prepare: ["prepare", 1], AbortLocally: ["abort locally", 1],
      DeliverCommit: ["deliver commit", 1], DeliverAbort: ["deliver abort", 1],
    }, commitState, expected);
    if (name === "raft_election") distributed("RaftElection", [1,2,3], {
      StartElection: ["start election", 1], GrantVote: ["grant vote", 2],
      WinElection: ["win election", 1], StepDown: ["step down on higher term", 2],
    }, raftState, expected);
    write("model.rs", run(bean, "emit", "rust", source));
    run("rustc", "--edition=2021", "main.rs");
    check("Rust", run("./main"), expected);
    write("model/model.go", run(bean, "emit", "go", source));
    check("Go", run("go", "run", "-race", "."), expected);
    check("TypeScript", typescript(source), expected);
    const roots = expected.filter(row => row.startsWith("start ")).length;
    console.log(name, "passed in TLC, Bean, Rust, Go and TypeScript.", roots, roots === 1 ? "root," : "roots,", expected.length - roots, "labeled edges.");
  }
  comparePrices();
  checkSymmetry();
  // Weaken just the TypeScript input. This keeps both states and every unlabeled edge.
  const source = readFileSync("examples/choices.bean", "utf8");
  write("broken.bean", source.replace(/  rule stay[^]*?(?=  rule reset)/, ""));
  const mutated = typescript("broken.bean");
  assert.throws(() => check("TypeScript", mutated, tlc), /TypeScript missing door = shut \| stay/);
} finally {
  rmSync(work, {recursive:true, force:true});
}
