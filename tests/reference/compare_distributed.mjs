// Run from the repository root with TLA2TOOLS_JAR pointing to tla2tools.jar.
import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { copyFileSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { createRequire } from "node:module";

const jar = process.env.TLA2TOOLS_JAR;
if (!jar) throw new Error("Set TLA2TOOLS_JAR to the path to tla2tools.jar.");

function compileBeanTS(work, example, name) {
  const ts = execFileSync("cargo", ["run", "--quiet", "--", "emit", "typescript", example]);
  writeFileSync(join(work, `${name}.ts`), ts);
  execFileSync("tsc", [
    "--strict", "--noUncheckedIndexedAccess", "--exactOptionalPropertyTypes",
    "--target", "es2022", "--module", "commonjs", `${name}.ts`,
  ], { cwd: work });
  return createRequire(import.meta.url)(join(work, `${name}.js`)).State;
}

function exploreBean(State, actions, keyFn) {
  const initial = State.start();
  const states = new Map([[keyFn(initial), initial]]);
  const edges = new Set();
  for (const [from, state] of states) {
    for (const action of actions) {
      const next = state.step(action);
      if (next === undefined) continue;
      const to = keyFn(next);
      edges.add(`${from} -> ${to}`);
      if (!states.has(to)) states.set(to, next);
    }
  }
  return { states: new Set(states.keys()), edges };
}

function parseDot(dotPath, parseLabel) {
  const dot = readFileSync(dotPath, "utf8");
  const states = new Map();
  for (const line of dot.split("\n")) {
    const node = line.match(/^(-?\d+) \[label=/);
    if (!node) continue;
    const label = line.replaceAll('\\"', '"');
    states.set(node[1], parseLabel(label));
  }
  const edges = new Set();
  for (const [, from, to] of dot.matchAll(/^(-?\d+) -> (-?\d+)/gm)) {
    assert(states.has(from) && states.has(to));
    // TLC emits a stuttering self-loop (s -> s) on every state when checking temporal properties.
    if (from === to) continue;
    edges.add(`${states.get(from)} -> ${states.get(to)}`);
  }
  return { states: new Set(states.values()), edges };
}

const work = mkdtempSync(join(tmpdir(), "bean-dist-"));
// TLC's default state directory collides when two cases start in the same second.
const tlcArgs = () => ["-cp", resolve(jar), "tlc2.TLC", "-workers", "1",
  "-metadir", mkdtempSync(join(work, "tlc-"))];
try {
  // 1. Two-Phase Commit
  for (const file of ["TwoPhaseCommit.tla", "TwoPhaseCommit.cfg"]) {
    copyFileSync(join("tests/reference", file), join(work, file));
  }
  execFileSync("java", [
    ...tlcArgs(),
    "-dump", "dot", "tpc.dot", "TwoPhaseCommit",
  ], { cwd: work });

  const tpcRef = parseDot(join(work, "tpc.dot"), (label) => {
    const [, tm] = label.match(/tm = "([a-z_]+)"/);
    const [, r1] = label.match(/rm1 \|-> "([a-z_]+)"/);
    const [, r2] = label.match(/rm2 \|-> "([a-z_]+)"/);
    const [, r3] = label.match(/rm3 \|-> "([a-z_]+)"/);
    return [tm, r1, r2, r3].join(",");
  });
  const TpcState = compileBeanTS(work, "examples/two_phase_commit.bean", "tpc");
  const tpcActions = [
    "prepare (rm1)", "prepare (rm2)", "prepare (rm3)",
    "abort locally (rm1)", "abort locally (rm2)", "abort locally (rm3)",
    "tm commit", "tm abort",
    "deliver commit (rm1)", "deliver commit (rm2)", "deliver commit (rm3)",
    "deliver abort (rm1)", "deliver abort (rm2)", "deliver abort (rm3)",
  ];
  const tpcBean = exploreBean(TpcState, tpcActions, (s) =>
    ["tm", "rm1 state", "rm2 state", "rm3 state"].map((f) => s.valueName(f)).join(","),
  );
  assert.deepEqual(tpcBean.states, tpcRef.states);
  assert.deepEqual(tpcBean.edges, tpcRef.edges);
  console.log(`Two-Phase Commit: Bean and TLC agree on all ${tpcBean.states.size} states and ${tpcBean.edges.size} directed edges.`);

  // 2. Raft Leader Election
  for (const file of ["RaftElection.tla", "RaftElection.cfg"]) {
    copyFileSync(join("tests/reference", file), join(work, file));
  }
  execFileSync("java", [
    ...tlcArgs(),
    "-dump", "dot", "raft.dot", "RaftElection",
  ], { cwd: work });

  const raftRef = parseDot(join(work, "raft.dot"), (label) => {
    const [, r1, r2, r3] = label.match(/role = <<"([a-z]+)", "([a-z]+)", "([a-z]+)">>/);
    const [, t1, t2, t3] = label.match(/term = <<(\d+), (\d+), (\d+)>>/);
    const [, vf1, vf2, vf3] = label.match(/votedFor = <<(\d+), (\d+), (\d+)>>/);
    const [, v1, v2, v3] = label.match(/votes = <<(\d+), (\d+), (\d+)>>/);
    return [r1, r2, r3, t1, t2, t3, vf1, vf2, vf3, v1, v2, v3].join(",");
  });
  const RaftState = compileBeanTS(work, "examples/raft_election.bean", "raft");
  const raftActions = [];
  for (const n of [1, 2, 3]) {
    raftActions.push(`start election (${n})`, `win election (${n})`);
    for (const m of [1, 2, 3]) {
      if (n !== m) {
        raftActions.push(`grant vote (${n}, ${m})`, `step down on higher term (${n}, ${m})`);
      }
    }
  }
  const raftBean = exploreBean(RaftState, raftActions, (s) => [
    s.valueName("nodes 1 role"), s.valueName("nodes 2 role"), s.valueName("nodes 3 role"),
    s.value("nodes 1 term"), s.value("nodes 2 term"), s.value("nodes 3 term"),
    s.value("nodes 1 voted for"), s.value("nodes 2 voted for"), s.value("nodes 3 voted for"),
    s.value("nodes 1 votes"), s.value("nodes 2 votes"), s.value("nodes 3 votes"),
  ].join(","));
  assert.deepEqual(raftBean.states, raftRef.states);
  assert.deepEqual(raftBean.edges, raftRef.edges);
  console.log(`Raft Leader Election: Bean and TLC agree on all ${raftBean.states.size} states and ${raftBean.edges.size} directed edges.`);

  // 3. Strong until, with a history variable in TLC to remember the first full booking.
  copyFileSync("tests/reference/BookingWindow.tla", join(work, "BookingWindow.tla"));
  const booking = readFileSync("examples/booking_window.bean", "utf8");
  const progress = readFileSync("examples/booking_progress.bean", "utf8");
  for (const [property, spec, limit, tlcError, beanError] of [
    ["UntilFull", "Fair", 1, null, null],
    ["UntilFull", "Fair", 0, /Invariant .* is violated/, /failed before the target/],
    ["UntilFull", "Unfair", 1, /Temporal properties were violated/, /stutters forever/],
    ["Progress", "Fair", 1, null, null],
    ["Progress", "Unfair", 1, /Temporal properties were violated/, /fair cycle/],
  ]) {
    writeFileSync(join(work, "BookingWindow.cfg"),
      `SPECIFICATION ${spec}\nCONSTANT Limit = ${limit}\nPROPERTY ${property}\n`);
    const model = property === "Progress" ? progress : booking.replace("at most 1", `at most ${limit}`);
    const path = join(work, "booking.bean");
    writeFileSync(path, spec === "Fair" ? model : model.replace("    must run eventually\n", ""));
    const tlc = spawnSync("java", [
      ...tlcArgs(), "BookingWindow",
    ], { cwd: work, encoding: "utf8" });
    const bean = spawnSync("cargo", ["run", "--quiet", "--", "check", path], { encoding: "utf8" });
    if (tlcError) {
      assert.notEqual(tlc.status, 0);
      assert.match(tlc.stdout, tlcError);
      assert.notEqual(bean.status, 0);
      assert.match(bean.stderr, beanError);
    } else {
      assert.equal(tlc.status, 0, tlc.stdout + tlc.stderr);
      assert.equal(bean.status, 0, bean.stderr);
    }
  }
  console.log("Booking Window: Bean and TLC agree on strong until and nested progress with and without fairness.");

  // Cap both inputs so TLC and Bean can enumerate the same finite instance.
  copyFileSync("tests/reference/BatchUpload.tla", join(work, "BatchUpload.tla"));
  const batch = readFileSync("examples/batch_upload.bean", "utf8")
    .replace("increase photos", "when photos is less than size\n    increase photos")
    .replace("increase notes", "when notes is less than size\n    increase notes");
  for (const spec of ["Fair", "Unfair"]) {
    writeFileSync(join(work, "BatchUpload.cfg"),
      `SPECIFICATION ${spec}\nCONSTANT Size = 2\nPROPERTY Progress\n`);
    const path = join(work, "batch.bean");
    writeFileSync(path, spec === "Fair" ? batch : batch.replace("fair rule upload", "rule upload"));
    const tlc = spawnSync("java", [...tlcArgs(), "BatchUpload"], { cwd: work, encoding: "utf8" });
    assert.equal(tlc.status === 0, spec === "Fair", tlc.stdout + tlc.stderr);
    assert.match(tlc.stdout, /9 distinct states found/);
    if (spec === "Unfair") assert.match(tlc.stdout, /Temporal properties were violated/);
    for (const command of [["check", path, "--param", "size=2"], ["prove", path]]) {
      const bean = spawnSync("cargo", ["run", "--quiet", "--", ...command], { encoding: "utf8" });
      assert.equal(bean.status === 0, spec === "Fair", bean.stderr);
      if (spec === "Unfair") assert.match(bean.stderr, /stutter/);
      else if (command[0] === "check") assert.match(bean.stdout, /9 reachable states/);
    }
  }
  console.log("Batch Upload: Bean and TLC agree on recurring uploads with and without fairness.");

  // TLC enumerates all eight signal assignments and every transition between them.
  copyFileSync("tests/reference/DeliverySignals.tla", join(work, "DeliverySignals.tla"));
  const delivery = readFileSync("examples/delivery_signals.bean", "utf8");
  for (const property of ["Reliable", "Lossy"]) {
    writeFileSync(join(work, "DeliverySignals.cfg"), `INIT Init\nNEXT Next\nPROPERTY ${property}\n`);
    const path = join(work, "delivery.bean");
    writeFileSync(path, property === "Reliable" ? delivery : delivery.replace("  assume always (sent implies eventually received)\n", ""));
    const tlc = spawnSync("java", [...tlcArgs(), "DeliverySignals"], { cwd: work, encoding: "utf8" });
    const bean = spawnSync("cargo", ["run", "--quiet", "--", "verdict", path], { encoding: "utf8" });
    assert.equal(tlc.status === 0, property === "Reliable", tlc.stdout + tlc.stderr);
    assert.equal(bean.status === 0, property === "Reliable", bean.stderr);
    if (property === "Lossy") {
      assert.match(tlc.stdout, /Temporal properties were violated/);
      assert.match(bean.stderr, /repeat from time/);
    }
  }
  console.log("Delivery Signals: Bean and TLC agree with and without guaranteed delivery.");

  // Track each worker across the whole run, including stutters after all finish.
  copyFileSync("tests/reference/TeamProgress.tla", join(work, "TeamProgress.tla"));
  const team = readFileSync("examples/team_progress.bean", "utf8");
  for (const spec of ["Fair", "Unfair"]) {
    writeFileSync(join(work, "TeamProgress.cfg"),
      `SPECIFICATION ${spec}\nCHECK_DEADLOCK FALSE\nPROPERTY Progress\nPROPERTY Monotone\n`);
    const path = join(work, "team.bean");
    writeFileSync(path, spec === "Fair" ? team : team.replace("    must run eventually\n", ""));
    const tlc = spawnSync("java", [...tlcArgs(), "TeamProgress"], { cwd: work, encoding: "utf8" });
    const bean = spawnSync("cargo", ["run", "--quiet", "--", "check", path], { encoding: "utf8" });
    assert.equal(tlc.status === 0, spec === "Fair", tlc.stdout + tlc.stderr);
    assert.equal(bean.status === 0, spec === "Fair", bean.stderr);
    if (spec === "Unfair") {
      assert.match(tlc.stdout, /Temporal properties were violated/);
      assert.match(bean.stderr, /fair cycle/);
    } else {
      assert.match(tlc.stdout, /8 distinct states found/);
      assert.match(bean.stdout, /8 reachable states/);
    }
  }
  console.log("Team Progress: Bean and TLC agree on all eight states and per-worker progress with and without fairness.");

  // TLC tracks individual workers. Bean tracks how many occupy each state.
  copyFileSync("tests/reference/ReadersWriters.tla", join(work, "ReadersWriters.tla"));
  const readers = readFileSync("examples/readers_writers.bean", "utf8");
  for (const size of [1, 2, 4]) {
    for (const mixed of [false, true]) {
      writeFileSync(join(work, "ReadersWriters.cfg"),
        `CONSTANTS Size = ${size} Mixed = ${mixed ? "TRUE" : "FALSE"}\nINIT Init\nNEXT Next\nINVARIANT Safe\n`);
      const path = join(work, "workers.bean");
      writeFileSync(path, mixed ? readers.replace("idle become reading and reading", "idle become reading and writing") : readers);
      const tlc = spawnSync("java", [
        ...tlcArgs(), "ReadersWriters",
      ], { cwd: work, encoding: "utf8" });
      const bean = spawnSync("cargo", [
        "run", "--quiet", "--", "check", path, "--param", `workers=${size}`,
      ], { encoding: "utf8" });
      if (mixed && size > 1) {
        assert.notEqual(tlc.status, 0);
        assert.match(tlc.stdout, /Invariant Safe is violated/);
        assert.notEqual(bean.status, 0);
        assert.match(bean.stderr, /never reading and writing together.*violated after 1 steps/);
      } else {
        assert.equal(tlc.status, 0, tlc.stdout + tlc.stderr);
        assert.equal(bean.status, 0, bean.stderr);
      }
    }
  }
  console.log("Readers and Writers: Bean and TLC agree on safe and broken rules for 1, 2 and 4 workers.");

  // The unbounded clock in Bean has no effect on the five visible phases.
  copyFileSync("tests/reference/Rotation.tla", join(work, "Rotation.tla"));
  const rotation = readFileSync("examples/rotation.bean", "utf8");
  for (const spec of ["Fair", "Unfair"]) {
    writeFileSync(join(work, "Rotation.cfg"), `SPECIFICATION ${spec}\nPROPERTY Returns\n`);
    const path = join(work, "rotation.bean");
    writeFileSync(path, spec === "Fair" ? rotation : rotation.replace("fair rule", "rule"));
    const tlc = spawnSync("java", [...tlcArgs(), "Rotation"], { cwd: work, encoding: "utf8" });
    const bean = spawnSync("cargo", ["run", "--quiet", "--", "prove", path, "--show-proof"], { encoding: "utf8" });
    assert.equal(tlc.status === 0, spec === "Fair", tlc.stdout + tlc.stderr);
    assert.equal(bean.status === 0, spec === "Fair", bean.stderr);
    if (spec === "Fair") {
      assert.match(tlc.stdout, /5 distinct states found/);
      assert.match(bean.stdout, /5 predicate states/);
    } else {
      assert.match(tlc.stdout, /Temporal properties were violated/);
      assert.match(bean.stderr, /stutter forever at step 0/);
    }
  }
  console.log("Rotation: Bean and TLC agree on five phases and recurrence with and without fairness.");

  copyFileSync("tests/reference/DrainJobs.tla", join(work, "DrainJobs.tla"));
  const jobs = readFileSync("examples/drain_jobs.bean", "utf8");
  for (const spec of ["Fair", "Unfair"]) {
    writeFileSync(join(work, "DrainJobs.cfg"), `SPECIFICATION ${spec}\nPROPERTY Done\n`);
    const path = join(work, "jobs.bean");
    writeFileSync(path, spec === "Fair" ? jobs : jobs.replace("    must run eventually\n    running", "    running"));
    const tlc = spawnSync("java", [...tlcArgs(), "-deadlock", "DrainJobs"], { cwd: work, encoding: "utf8" });
    const bean = spawnSync("cargo", [
      "run", "--quiet", "--", "check", path, "--param", "jobs=6",
    ], { encoding: "utf8" });
    if (spec === "Fair") {
      assert.equal(tlc.status, 0, tlc.stdout + tlc.stderr);
      assert.equal(bean.status, 0, bean.stderr);
    } else {
      assert.notEqual(tlc.status, 0);
      assert.match(tlc.stdout, /Temporal properties were violated/);
      assert.notEqual(bean.status, 0);
      assert.match(bean.stderr, /stutters forever/);
    }
  }
  console.log("Finish Jobs: Bean and TLC agree on progress with and without fair completion.");

  copyFileSync("tests/reference/Inbox.tla", join(work, "Inbox.tla"));
  const config = readFileSync("tests/reference/Inbox.cfg", "utf8");
  const queue = readFileSync("tests/targets/inbox.bean", "utf8");
  for (const capacity of [1, 2, 3]) {
    const name = "inbox" + capacity;
    writeFileSync(join(work, "Inbox.cfg"), config.replace("Capacity = 2", "Capacity = " + capacity));
    const source = join(work, name + ".bean");
    writeFileSync(source, queue.replace("max 2", "max " + capacity).replace("<= 2", "<= " + capacity));
    const dot = name + ".dot";
    execFileSync("java", [...tlcArgs(), "-dump", "dot", dot, "Inbox"], { cwd: work });
    const reference = parseDot(join(work, dot), label =>
      label.match(/jobs = <<([^>]*)>>/)[1].replaceAll(" ", ""),
    );
    const Inbox = compileBeanTS(work, source, name);
    const inbox = exploreBean(Inbox, ["submit one", "submit two", "process"], state =>
      Array.from({length: state.value("jobs len")}, (_, i) => state.value(`jobs slot ${i}`)).join(","),
    );
    // Every nonempty queue has one predecessor by append and one outgoing pop.
    assert.equal(inbox.states.size, 2 ** (capacity + 1) - 1);
    assert.equal(inbox.edges.size, 2 * (inbox.states.size - 1));
    assert.deepEqual(inbox.states, reference.states);
    assert.deepEqual(inbox.edges, reference.edges);
    console.log(`Inbox capacity ${capacity} matched TLC on ${inbox.states.size} queues and ${inbox.edges.size} edges.`);
  }
} finally {
  rmSync(work, { recursive: true, force: true });
}
