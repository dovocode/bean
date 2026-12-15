mod common;

use common::bean;
use std::fs;
use std::process::Command;

const SEATS: &str = include_str!("../examples/seats.bean");

#[test]
fn the_booking_cycle_has_three_states_and_four_transitions() {
    let result = bean(&["check"], SEATS, &["--max-states", "3"]);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let report = String::from_utf8(result.stdout).unwrap();
    assert!(report.contains("3 reachable states and 4 enabled transitions"));
    assert!(report.contains("always seats taken <= capacity"));
}

#[test]
fn loosening_the_guard_breaks_the_claim_and_prevents_emission() {
    let broken = SEATS.replace("when seats taken <", "when seats taken <=");
    for command in [&["check"][..], &["emit", "typescript"]] {
        let result = bean(command, &broken, &[]);
        let report = String::from_utf8(result.stderr).unwrap();
        assert!(!result.status.success());
        assert!(result.stdout.is_empty());
        assert!(report.contains("seats taken <= capacity"), "{report}");
        assert_eq!(report.matches("reserve").count(), 3, "{report}");
    }
}

#[test]
fn exhausting_the_search_budget_is_inconclusive() {
    let result = bean(&["emit", "go"], SEATS, &["--max-states", "2"]);
    assert!(!result.status.success());
    assert!(result.stdout.is_empty());
    assert!(String::from_utf8(result.stderr)
        .unwrap()
        .to_lowercase()
        .contains("inconclusive"));
}

#[test]
fn assignments_in_one_action_read_the_same_state() {
    let model = "model Swap
  left starts at 1
  right starts at 2
  action swap
    set left to right
    set right to left
  always left != right";
    let result = bean(&["check"], model, &[]);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert!(String::from_utf8(result.stdout)
        .unwrap()
        .contains("2 reachable states"));
}

#[test]
fn a_misspelled_field_is_rejected_before_exploration() {
    let model = SEATS.replace("increase seats taken", "increase seat taken");
    let result = bean(&["check"], &model, &[]);
    assert!(!result.status.success());
    assert!(String::from_utf8(result.stderr)
        .unwrap()
        .contains("seat taken"));
}

#[test]
fn peterson_excludes_concurrent_entry_and_exposes_a_wrong_priority_write() {
    let source = include_str!("../examples/peterson.bean");
    let checked = bean(&["check"], source, &[]);
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );
    assert!(String::from_utf8(checked.stdout)
        .unwrap()
        .contains("32 reachable states and 64 enabled transitions"));

    let broken = source.replace("set turn to right", "set turn to left");
    let result = bean(&["emit", "rust"], &broken, &[]);
    assert!(!result.status.success());
    assert!(result.stdout.is_empty());
    let witness = String::from_utf8(result.stderr).unwrap();
    assert!(
        witness.contains("left phase != inside when right phase == inside"),
        "{witness}"
    );
    assert!(witness.contains("after 7 steps"), "{witness}");
    assert!(
        witness
            .lines()
            .last()
            .unwrap()
            .ends_with("left phase = 4, right phase = 4"),
        "{witness}"
    );
}

#[test]
fn conditional_claim_checks_the_initial_state_when_its_condition_holds() {
    let source = "model Initial overlap\n  left starts at 1\n  right starts at 1\n  always left != 1 when right == 1";
    let result = bean(&["check"], source, &[]);
    let error = String::from_utf8(result.stderr).unwrap();
    assert!(!result.status.success());
    assert!(error.contains("after 0 steps"), "{error}");
    assert!(error.contains("initial: left = 1, right = 1"), "{error}");
}

#[test]
fn peterson_liveness_proves_starvation_freedom_and_catches_unfair_lasso() {
    let source = include_str!("../examples/peterson_liveness.bean");
    let checked = bean(&["check"], source, &[]);
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );
    assert!(String::from_utf8(checked.stdout)
        .unwrap()
        .contains("32 reachable states and 64 enabled transitions"));

    let unfair = source.replace(
        "  rule enter on turn (for p in procs)\n    must run eventually\n",
        "  rule enter on turn (for p in procs)\n",
    );
    let failed = bean(&["check"], &unfair, &[]);
    assert!(!failed.status.success());
    let err = String::from_utf8(failed.stderr).unwrap();
    assert!(err.contains("fair cycle (lasso)"), "{err}");
    assert!(err.contains("loop begins"), "{err}");
}

#[test]
fn two_phase_commit_verifies_safety_permanence_and_liveness() {
    let source = include_str!("../examples/two_phase_commit.bean");
    let checked = bean(&["check"], source, &[]);
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );
    assert!(String::from_utf8(checked.stdout)
        .unwrap()
        .contains("54 reachable states and 146 enabled transitions"));

    // Breaking fairness on commit delivery produces a liveness lasso/deadlock counterexample
    let unfair = source.replace(
        "  rule deliver commit (for r in rms)\n    must run eventually\n",
        "  rule deliver commit (for r in rms)\n",
    );
    let failed = bean(&["check"], &unfair, &[]);
    assert!(!failed.status.success());
    let err = String::from_utf8(failed.stderr).unwrap();
    assert!(err.contains("liveness claim"), "{err}");
}

#[test]
fn raft_election_verifies_safety_and_catches_double_voting_split_brain() {
    let source = include_str!("../examples/raft_election.bean");
    let checked = bean(&["check"], source, &[]);
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );
    assert!(String::from_utf8(checked.stdout)
        .unwrap()
        .contains("332 reachable states and 1323 enabled transitions"));

    let broken = source.replace(
        "voter.term == cand.term and voter.voted for == 0",
        "voter.term == cand.term",
    );
    let failed = bean(&["check"], &broken, &[]);
    assert!(!failed.status.success());
    let err = String::from_utf8(failed.stderr).unwrap();
    assert!(err.contains("violated after 6 steps"), "{err}");
    assert!(err.contains("nodes 1 role = leader, nodes 2 role = leader"), "{err}");
}

#[test]
fn paxos_verifies_consensus_and_catches_subtle_three_ballot_bug() {
    let source = include_str!("../examples/paxos.bean");
    let checked = bean(&["check"], source, &["--max-states", "200000"]);
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );
    assert!(String::from_utf8(checked.stdout)
        .unwrap()
        .contains("19519 reachable states and 68259 enabled transitions"));

    let subtle_bug = source.replace("a.accepted ballot > p.highest ballot", "a.accepted ballot > 0");
    let failed = bean(&["check"], &subtle_bug, &["--max-states", "200000"]);
    assert!(!failed.status.success());
    let err = String::from_utf8(failed.stderr).unwrap();
    assert!(err.contains("never chosen one == 1 and chosen two == 1"), "{err}");
    assert!(err.contains("violated after 18 steps"), "{err}");
}

#[test]
fn mesi_verifies_coherence_and_catches_missing_invalidation() {
    let source = include_str!("../examples/mesi_cache.bean");
    let checked = bean(&["check"], source, &[]);
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );
    assert!(String::from_utf8(checked.stdout)
        .unwrap()
        .contains("456 reachable states and 2736 enabled transitions"));

    let broken = source.replace("      for each o in cores where o != c: o.line = invalid\n", "");
    let failed = bean(&["check"], &broken, &[]);
    assert!(!failed.status.success());
    let err = String::from_utf8(failed.stderr).unwrap();
    assert!(err.contains("violated after 2 steps"), "{err}");
}

#[test]
fn symbolic_prover_proves_unbounded_models_and_disproves_broken_variants() {
    for source in [
        include_str!("../examples/seats_unbounded.bean"),
        include_str!("../examples/unbounded_bank.bean"),
        include_str!("../examples/sliding_window.bean"),
    ] {
        let proved = bean(&["prove"], source, &[]);
        assert!(
            proved.status.success(),
            "{}",
            String::from_utf8_lossy(&proved.stderr)
        );
        let out = String::from_utf8(proved.stdout).unwrap();
        assert!(out.contains("Proved"), "{out}");
        assert!(out.contains("k-induction k=1"), "{out}");
    }

    // Finite check with explicit --param override also works!
    let finite = bean(
        &["check"],
        include_str!("../examples/seats_unbounded.bean"),
        &["--param", "capacity=5"],
    );
    assert!(
        finite.status.success(),
        "{}",
        String::from_utf8_lossy(&finite.stderr)
    );
    assert!(String::from_utf8(finite.stdout)
        .unwrap()
        .contains("6 reachable states and 10 enabled transitions"));

    // Breaking sliding window guard disproves symbolically and synthesizes concrete window!
    let broken_window =
        include_str!("../examples/sliding_window.bean").replace("unacked < window", "unacked <= window");
    let disproved = bean(&["prove"], &broken_window, &[]);
    assert!(!disproved.status.success());
    let err = String::from_utf8(disproved.stderr).unwrap();
    assert!(err.contains("disproved after 2 steps"), "{err}");
    assert!(err.contains("parameters: window ="), "{err}");
}

#[test]
fn lean_and_bend_programs_prove_all_inductive_theorems() {
    for (source, expected_count) in [
        (include_str!("../examples/peano.bean"), "10 theorems"),
        (include_str!("../examples/lists.bean"), "10 theorems"),
        (include_str!("../examples/parallel_trees.bean"), "9 theorems"),
        (include_str!("../examples/expr_optimizer.bean"), "3 theorems"),
    ] {
        let proved = bean(&["prove"], source, &[]);
        assert!(
            proved.status.success(),
            "{}",
            String::from_utf8_lossy(&proved.stderr)
        );
        let out = String::from_utf8(proved.stdout).unwrap();
        assert!(out.contains("Proved"), "{out}");
        assert!(out.contains(expected_count), "{out}");
    }
}

#[test]
fn lean_kernel_rejects_false_theorems_nontermination_and_nonexhaustive_matches() {
    // 1. False theorem disproved with concrete counterexample and blocks emit
    let false_thm = format!(
        "{}\n  theorem bogus(a: Nat, b: Nat)\n    add(a, b) == a\n    proof\n      induction a\n",
        include_str!("../examples/peano.bean")
    );
    let failed = bean(&["emit", "rust"], &false_thm, &[]);
    assert!(!failed.status.success());
    assert!(failed.stdout.is_empty());
    let err = String::from_utf8(failed.stderr).unwrap();
    assert!(err.contains("disproved"), "{err}");
    assert!(err.contains("counterexample:"), "{err}");

    // 2. Buggy AST optimizer disproved with minimal counterexample
    let buggy_opt = include_str!("../examples/expr_optimizer.bean").replace("lit(n + m)", "lit(n - m)");
    let opt_fail = bean(&["prove"], &buggy_opt, &[]);
    assert!(!opt_fail.status.success());
    let opt_err = String::from_utf8(opt_fail.stderr).unwrap();
    assert!(opt_err.contains("simplify_preserves_eval"), "{opt_err}");
    assert!(opt_err.contains("counterexample:"), "{opt_err}");

    // 3. Non-terminating recursion rejected by structural termination checker
    let non_term = r#"
program NonTerm
  data Nat
    zero
    succ(pred: Nat)
  function spin(n: Nat) -> Nat
    match n
      zero -> zero
      succ(k) -> spin(succ(k))
"#;
    let nt_fail = bean(&["prove"], non_term, &[]);
    assert!(!nt_fail.status.success());
    assert!(String::from_utf8(nt_fail.stderr)
        .unwrap()
        .contains("termination check"));

    // 4. Non-exhaustive match rejected
    let non_exh = r#"
program NonExh
  data Nat
    zero
    succ(pred: Nat)
  function partial(n: Nat) -> Int
    match n
      zero -> 0
"#;
    let ne_fail = bean(&["prove"], non_exh, &[]);
    assert!(!ne_fail.status.success());
    assert!(String::from_utf8(ne_fail.stderr)
        .unwrap()
        .contains("non-exhaustive"));
}

#[test]
fn bend_parallel_evaluator_matches_sequential_confluence() {
    let source = include_str!("../examples/parallel_trees.bean");
    let res = bean(
        &["run"],
        source,
        &["tree_sum(range_tree(1, 16384))", "--verify-parallel"],
    );
    assert!(
        res.status.success(),
        "{}",
        String::from_utf8_lossy(&res.stderr)
    );
    let out = String::from_utf8(res.stdout).unwrap();
    // 16384 * 16385 / 2 = 134225920
    assert!(out.contains("134225920 : Int"), "{out}");
    assert!(out.contains("sequential==parallel verified"), "{out}");
    assert!(!out.contains("(0 parallel tasks"), "{out}");
}

#[test]
fn additional_tla_examples_verify_and_catch_bugs() {
    // 1. Dining Philosophers: passes with asymmetric order, deadlocks with symmetric order
    let dp = include_str!("../examples/dining_philosophers.bean");
    let ok = bean(&["check"], dp, &[]);
    assert!(ok.status.success(), "{}", String::from_utf8_lossy(&ok.stderr));
    assert!(String::from_utf8(ok.stdout)
        .unwrap()
        .contains("42 reachable states and 103 enabled transitions"));

    let dp_deadlock = dp.replace(
        "  rule p3 take first\n    must run if repeatedly possible\n    if p3.state is hungry and fork_one == 0\n    then\n      fork_one = 3\n      p3.state = has_first\n\n  rule p3 take second\n    must run if repeatedly possible\n    if p3.state is has_first and fork_three == 0\n    then\n      fork_three = 3\n      p3.state = eating",
        "  rule p3 take first\n    must run if repeatedly possible\n    if p3.state is hungry and fork_three == 0\n    then\n      fork_three = 3\n      p3.state = has_first\n\n  rule p3 take second\n    must run if repeatedly possible\n    if p3.state is has_first and fork_one == 0\n    then\n      fork_one = 3\n      p3.state = eating",
    );
    let dl = bean(&["check"], &dp_deadlock, &[]);
    assert!(!dl.status.success());
    assert!(String::from_utf8(dl.stderr)
        .unwrap()
        .contains("deadlock after 6 steps"));

    // 2. Circuit Breaker
    let cb = bean(&["check"], include_str!("../examples/circuit_breaker.bean"), &[]);
    assert!(cb.status.success(), "{}", String::from_utf8_lossy(&cb.stderr));

    // 3. Distributed Lock Fencing: passes with fencing check, catches stale overwrite without it
    let lock = include_str!("../examples/distributed_lock.bean");
    let lock_ok = bean(&["check"], lock, &[]);
    assert!(
        lock_ok.status.success(),
        "{}",
        String::from_utf8_lossy(&lock_ok.stderr)
    );
    let lock_bug = lock.replace(
        "  rule stale write attempt (for c in clients)\n    if\n      c.state is paused\n      c.token >= storage token",
        "  rule stale write attempt (for c in clients)\n    if\n      c.state is paused",
    );
    let lock_fail = bean(&["check"], &lock_bug, &[]);
    assert!(!lock_fail.status.success());
    assert!(String::from_utf8(lock_fail.stderr)
        .unwrap()
        .contains("storage token never decreases"));

    // 4. Unbounded Token Bucket & Bounded Queue
    for src in [
        include_str!("../examples/token_bucket.bean"),
        include_str!("../examples/bounded_queue.bean"),
    ] {
        let proved = bean(&["prove"], src, &[]);
        assert!(
            proved.status.success(),
            "{}",
            String::from_utf8_lossy(&proved.stderr)
        );
        assert!(String::from_utf8(proved.stdout)
            .unwrap()
            .contains("k-induction k=1"));
    }
}

#[test]
fn additional_lean_and_bend_examples_prove_run_and_catch_compiler_bugs() {
    for (src, expect) in [
        (include_str!("../examples/stack_compiler.bean"), "2 theorems"),
        (include_str!("../examples/boolean_algebra.bean"), "7 theorems"),
        (include_str!("../examples/parallel_mapreduce.bean"), "8 theorems"),
    ] {
        let proved = bean(&["prove"], src, &[]);
        assert!(
            proved.status.success(),
            "{}",
            String::from_utf8_lossy(&proved.stderr)
        );
        assert!(String::from_utf8(proved.stdout).unwrap().contains(expect));
    }

    // Reversing subtraction order in the stack VM breaks compiler correctness with a concrete counterexample!
    let buggy_vm = include_str!("../examples/stack_compiler.bean")
        .replace("Stack.push(a - b, tail)", "Stack.push(b - a, tail)");
    let failed = bean(&["prove"], &buggy_vm, &[]);
    assert!(!failed.status.success());
    let err = String::from_utf8(failed.stderr).unwrap();
    assert!(err.contains("compiler_correct"), "{err}");
    assert!(err.contains("counterexample:"), "{err}");

    // Parallel Map-Reduce execution with pipe operator matches 2 * sum_{i=1}^{1000} i^2 = 667667000
    let mr = bean(
        &["run"],
        include_str!("../examples/parallel_mapreduce.bean"),
        &["squares_tree(1, 1000) |> map_double |> reduce_sum", "--verify-parallel"],
    );
    assert!(mr.status.success(), "{}", String::from_utf8_lossy(&mr.stderr));
    let out = String::from_utf8(mr.stdout).unwrap();
    assert!(out.contains("667667000 : Int"), "{out}");
    assert!(out.contains("sequential==parallel verified"), "{out}");
}

#[test]
fn readable_syntax_features_roundtrip_and_reject_errors() {
    // 1. TLA+ readable syntax: `states`, `const`, `group`, dot access, `define`, `is`/`is not`,
    //    `rule`, `if` block, `never two`, and multi-line continuations.
    let tla = r#"
model Readable Demo
  const limit = 2
  states Status: idle, active

  group workers (1..2)
    status: Status = idle
    runs = 0

  define active workers = count w in workers where w.status is active

  rule activate (for w in workers)
    when w.status is idle
      and active workers == 0
    w.status = active
    if w.runs < limit
      w.runs += 1

  rule deactivate (for w in workers)
    when w.status is active
    w.status = idle

  never two workers (a, b) with
    a.status is active and b.status is active
  always every w in workers: w.runs <= limit
"#;
    let res = bean(&["check"], tla, &[]);
    assert!(res.status.success(), "{}", String::from_utf8_lossy(&res.stderr));
    let out = String::from_utf8(res.stdout).unwrap();
    assert!(out.contains("never two workers (a, b) with"), "{out}");
    assert!(!out.contains("always never "), "{out}");

    // 2. Lean + Bend readable syntax: `type`, `fn`, `=>`, `let`, `|>`, scoped `Type.ctor`,
    //    nested constructor match pattern, and `prove ... by ... using ...`.
    let lean = r#"
program Readable Lean
  type BoxA
    empty
    wrap(v: Int, rest: BoxA)

  type BoxB
    empty
    wrap(v: Int)

  fn sum_top_two(b: BoxA) -> Int
    match b
      BoxA.wrap(x, BoxA.wrap(y, _)) =>
        let total = x + y
        total
      BoxA.wrap(x, BoxA.empty) => x
      BoxA.empty               => 0

  fn double_int(x: Int) -> Int
    x + x

  fn to_box_b(b: BoxA) -> BoxB
    b |> sum_top_two |> double_int |> BoxB.wrap

  prove top_two_comm(x: Int, y: Int, tail: BoxA)
    sum_top_two(BoxA.wrap(x, BoxA.wrap(y, tail))) == sum_top_two(BoxA.wrap(y, BoxA.wrap(x, tail)))
    by direct
"#;
    let proved = bean(&["prove"], lean, &[]);
    assert!(proved.status.success(), "{}", String::from_utf8_lossy(&proved.stderr));
    let ran = bean(
        &["run"],
        lean,
        &["BoxA.wrap(10, BoxA.wrap(15, BoxA.empty)) |> to_box_b"],
    );
    assert!(ran.status.success(), "{}", String::from_utf8_lossy(&ran.stderr));
    assert!(String::from_utf8(ran.stdout).unwrap().contains("BoxB.wrap(50) : BoxB"));

    // 3. Junior-friendly syntax: `once ... it stays ...` catches state reversals,
    //    and `guarantee` without `by ...` auto-proves true claims and immediately disproves false ones.
    let broken_once = r#"
model Order Status
  enum Status: draft, paid

  status: Status = draft

  rule pay
    if status is draft
    then status = paid

  rule revert
    if status is paid
    then status = draft

  once status is paid, it stays paid
"#;
    let once_fail = bean(&["check"], broken_once, &[]);
    assert!(!once_fail.status.success());
    let once_err = String::from_utf8(once_fail.stderr).unwrap();
    assert!(once_err.contains("once status is paid, it stays paid"), "{once_err}");

    let auto_false = r#"
program Auto Disprove
  enum Nat
    zero
    succ(pred: Nat)

  fn add(a: Nat, b: Nat) -> Nat
    match a
      zero    => b
      succ(n) => succ(add(n, b))

  guarantee bogus (for any a: Nat, b: Nat)
    add(a, b) == a
"#;
    let af = bean(&["prove"], auto_false, &[]);
    assert!(!af.status.success());
    let af_err = String::from_utf8(af.stderr).unwrap();
    assert!(af_err.contains("disproved"), "{af_err}");
    assert!(af_err.contains("counterexample:"), "{af_err}");
}

#[test]
fn impossible_theories_are_disproved_or_rejected_soundly() {
    // 1. CAP Theorem: split-brain after 3 steps
    let cap = bean(&["check"], include_str!("../examples/impossible/cap_theorem.bean"), &[]);
    assert!(!cap.status.success());
    let cap_err = String::from_utf8(cap.stderr).unwrap();
    assert!(cap_err.contains("violated after 3 steps"), "{cap_err}");
    assert!(cap_err.contains("west value = 1") && cap_err.contains("east value = 2"), "{cap_err}");

    // 2. Two Generals: lost ACK after 3 steps leaves beta attacking alone
    let tg = bean(&["check"], include_str!("../examples/impossible/two_generals.bean"), &[]);
    assert!(!tg.status.success());
    let tg_err = String::from_utf8(tg.stderr).unwrap();
    assert!(tg_err.contains("violated after 3 steps"), "{tg_err}");
    assert!(tg_err.contains("ack courier captured"), "{tg_err}");

    // 3. Byzantine 3f: equivocation breaks loyal agreement after 6 steps
    let byz = bean(&["check"], include_str!("../examples/impossible/byzantine_3f.bean"), &[]);
    assert!(!byz.status.success());
    let byz_err = String::from_utf8(byz.stderr).unwrap();
    assert!(byz_err.contains("violated after 6 steps"), "{byz_err}");
    assert!(byz_err.contains("lt1 decision = attack, lt2 decision = retreat"), "{byz_err}");

    // 4. FLP Consensus: async delay breaks agreement after 2 steps
    let flp = bean(&["check"], include_str!("../examples/impossible/flp_consensus.bean"), &[]);
    assert!(!flp.status.success());
    let flp_err = String::from_utf8(flp.stderr).unwrap();
    assert!(flp_err.contains("violated after 2 steps"), "{flp_err}");
    assert!(flp_err.contains("p1 decision = 1") && flp_err.contains("p2 decision = 2"), "{flp_err}");

    // 5. Unbounded Pigeonhole: symbolically disproved with synthesized witness holes = 1
    let ph = bean(&["prove"], include_str!("../examples/impossible/pigeonhole.bean"), &[]);
    assert!(!ph.status.success());
    let ph_err = String::from_utf8(ph.stderr).unwrap();
    assert!(ph_err.contains("disproved after 2 steps"), "{ph_err}");
    assert!(ph_err.contains("parameters: holes = 1"), "{ph_err}");

    // 6. Cantor / Russell Barber: disproved with exact diagonal witness p = alice
    let cb = bean(&["prove"], include_str!("../examples/impossible/cantor_barber.bean"), &[]);
    assert!(!cb.status.success());
    let cb_err = String::from_utf8(cb.stderr).unwrap();
    assert!(cb_err.contains("disproved"), "{cb_err}");
    assert!(cb_err.contains("p = alice\n  expected true to equal false"), "{cb_err}");

    // 7. Halting / Self-Reference Paradox: blocked by structural termination checker
    let hp = bean(&["prove"], include_str!("../examples/impossible/halting_paradox.bean"), &[]);
    assert!(!hp.status.success());
    let hp_err = String::from_utf8(hp.stderr).unwrap();
    assert!(hp_err.contains("termination check"), "{hp_err}");

    // 8. Fermat's theorem for cubes now has a native descent certificate.
    let flt = bean(&["verdict"], include_str!("../examples/impossible/fermat_frontier.bean"), &["--emit-proof-terms"]);
    assert!(flt.status.success(), "{}", String::from_utf8_lossy(&flt.stderr));
    assert!(String::from_utf8_lossy(&flt.stdout).contains("infinite descent"));
}

#[test]
fn solved_impossibilities_and_tla_lean_coq_bend_edges_pass() {
    // 1. Byzantine 4 nodes (n = 3f + 1, Lamport OM1)
    let byz4 = bean(
        &["check"],
        include_str!("../examples/solved/byzantine_4nodes.bean"),
        &["--max-states", "200000"],
    );
    assert!(byz4.status.success(), "{}", String::from_utf8_lossy(&byz4.stderr));
    assert!(String::from_utf8(byz4.stdout).unwrap().contains("593 reachable states"));

    // 2. CAP Eventual Consistency (AP + CRDT merge)
    let cap_ev = bean(&["check"], include_str!("../examples/solved/cap_eventual.bean"), &[]);
    assert!(cap_ev.status.success(), "{}", String::from_utf8_lossy(&cap_ev.stderr));

    // 3. Two Generals with Fair Retries (strong fairness on channel delivery)
    let tg_fair = bean(&["check"], include_str!("../examples/solved/two_generals_fair.bean"), &[]);
    assert!(tg_fair.status.success(), "{}", String::from_utf8_lossy(&tg_fair.stderr));

    // 4. Unbounded Pigeonhole Principle positively proved for all holes >= 1
    let ph_ok = bean(&["prove"], include_str!("../examples/solved/pigeonhole_proved.bean"), &[]);
    assert!(ph_ok.status.success(), "{}", String::from_utf8_lossy(&ph_ok.stderr));
    assert!(String::from_utf8(ph_ok.stdout).unwrap().contains("Proved"));

    // 5. TLA+ Refinement checking: Two-Phase Commit refines Abstract Atomic Commit
    let refine_ok = Command::new(env!("CARGO_BIN_EXE_bean"))
        .args([
            "refine",
            "examples/two_phase_commit.bean",
            "examples/solved/atomic_commit_abstract.bean",
        ])
        .output()
        .unwrap();
    assert!(
        refine_ok.status.success(),
        "{}",
        String::from_utf8_lossy(&refine_ok.stderr)
    );
    assert!(String::from_utf8(refine_ok.stdout)
        .unwrap()
        .contains("Refinement verified"));

    // 6. TLA+ Refinement rejects an illegal concrete step!
    let bad_conc = include_str!("../examples/two_phase_commit.bean").replace(
        "if tm is init and all prepared",
        "if tm is init",
    );
    let tmp_path = std::env::temp_dir().join(format!(
        "bean-bad-refine-{}.bean",
        std::process::id()
    ));
    fs::write(&tmp_path, &bad_conc).unwrap();
    let refine_fail = Command::new(env!("CARGO_BIN_EXE_bean"))
        .args([
            "refine",
            tmp_path.to_str().unwrap(),
            "examples/solved/atomic_commit_abstract.bean",
        ])
        .output()
        .unwrap();
    fs::remove_file(&tmp_path).unwrap();
    assert!(!refine_fail.status.success());

    // 7. Lean + Coq + Bend edges: proof certificates, Diophantine SMT, well-founded decreases,
    //    higher-order parallel tree_map, and relational inductive guarantees!
    let edges = bean(
        &["prove"],
        include_str!("../examples/solved/lean_coq_bend_edges.bean"),
        &["--show-proof"],
    );
    assert!(edges.status.success(), "{}", String::from_utf8_lossy(&edges.stderr));
    let edges_out = String::from_utf8(edges.stdout).unwrap();
    assert!(edges_out.contains("odd_never_equals_even  [direct"), "{edges_out}");
    assert!(edges_out.contains("tree_map_preserves_size  [induction t"), "{edges_out}");

    // 8. Run well-founded GCD and higher-order parallel tree_map(square)
    let gcd_run = bean(
        &["run"],
        include_str!("../examples/solved/lean_coq_bend_edges.bean"),
        &["gcd(1071, 462)"],
    );
    assert!(gcd_run.status.success(), "{}", String::from_utf8_lossy(&gcd_run.stderr));
    assert!(String::from_utf8(gcd_run.stdout).unwrap().contains("21 : Int"));

    let ho_run = bean(
        &["run"],
        include_str!("../examples/solved/lean_coq_bend_edges.bean"),
        &["range_tree(1, 1000) |> tree_map(square) |> tree_sum", "--verify-parallel"],
    );
    assert!(ho_run.status.success(), "{}", String::from_utf8_lossy(&ho_run.stderr));
    let ho_out = String::from_utf8(ho_run.stdout).unwrap();
    assert!(ho_out.contains("333833500 : Int"), "{ho_out}");
    assert!(ho_out.contains("sequential==parallel verified"), "{ho_out}");

    // 9. Well-founded `decreases` rejects a non-decreasing function!
    let bad_wf = r#"
program Bad WF
  fn bad(n: Int) -> Int
    decreases n
    if n <= 0
      0
    else
      bad(n + 1)
"#;
    let wf_fail = bean(&["prove"], bad_wf, &[]);
    assert!(!wf_fail.status.success());
    assert!(String::from_utf8(wf_fail.stderr)
        .unwrap()
        .contains("well-founded termination check failed"));
}

#[test]
fn remaining_edges_ring_contracts_calc_lambdas_generics_symmetry_and_custom_refine_maps() {
    // 1. All Edges Showcase: contracts, polynomial ring, calc chain, Gauss sum, generics, capturing lambdas
    let showcase = bean(
        &["prove"],
        include_str!("../examples/solved/all_edges_showcase.bean"),
        &["--show-proof"],
    );
    assert!(
        showcase.status.success(),
        "{}",
        String::from_utf8_lossy(&showcase.stderr)
    );
    let out = String::from_utf8(showcase.stdout).unwrap();
    for expected in [
        "theorem abs_ensures  [direct",
        "theorem safe_add_ensures  [direct",
        "theorem binomial_square  [direct",
        "theorem binomial_calc_chain  [calc (3 steps)",
        "theorem gauss_sum  [induction n",
        "theorem append_nil<T>  [induction xs",
        "theorem list_map_len<A, B>  [induction xs",
        "theorem tree_map_size<A, B>  [induction t",
        "theorem shift_double_sum  [induction t",
    ] {
        assert!(out.contains(expected), "missing '{expected}' in:\n{out}");
    }

    // 2. Parallel execution with capturing lambda verified against sequential
    let run_out = bean(
        &["run"],
        include_str!("../examples/solved/all_edges_showcase.bean"),
        &[
            "range_tree(1, 1000) |> tree_map(x => x * 2 + 1) |> tree_sum",
            "--verify-parallel",
        ],
    );
    assert!(
        run_out.status.success(),
        "{}",
        String::from_utf8_lossy(&run_out.stderr)
    );
    let run_str = String::from_utf8(run_out.stdout).unwrap();
    assert!(run_str.contains("1002000 : Int"), "{run_str}");
    assert!(run_str.contains("sequential==parallel verified"), "{run_str}");

    // 3. Broken `ensures` contract is disproved with a counterexample!
    let bad_contract = r#"
program Bad Contract
  fn broken_abs(x: Int) -> Int
    ensures result >= 0
    x - 1
"#;
    let contract_fail = bean(&["prove"], bad_contract, &[]);
    assert!(!contract_fail.status.success());
    let contract_err = String::from_utf8(contract_fail.stderr).unwrap();
    assert!(contract_err.contains("broken_abs_ensures"), "{contract_err}");

    // 4. Broken `calc` chain step is rejected!
    let bad_calc = r#"
program Bad Calc
  guarantee wrong_chain (for any a: Int, b: Int)
    (a + b) * (a + b) == a * a + 2 * a * b + b * b
    calc
      (a + b) * (a + b)
      == a * a + b * b
      == a * a + 2 * a * b + b * b
"#;
    let calc_fail = bean(&["prove"], bad_calc, &[]);
    assert!(!calc_fail.status.success());

    // 5. TLA+ Symmetry Reduction: 4-core MESI collapses 1920 -> 198 states AND still catches bugs!
    let sym_ok = bean(
        &["check"],
        include_str!("../examples/solved/mesi_symmetric.bean"),
        &[],
    );
    assert!(
        sym_ok.status.success(),
        "{}",
        String::from_utf8_lossy(&sym_ok.stderr)
    );
    let sym_out = String::from_utf8(sym_ok.stdout).unwrap();
    assert!(
        sym_out.contains("198 reachable states (symmetry-reduced)"),
        "{sym_out}"
    );

    let sym_buggy = include_str!("../examples/solved/mesi_symmetric.bean").replace(
        "for each o in cores where o != c: o.line = invalid",
        "# missing invalidation",
    );
    let sym_bug_res = bean(&["check"], &sym_buggy, &[]);
    assert!(!sym_bug_res.status.success());

    // 6. Symmetry cannot leak raw IDs. Liveness needs distinct member identities.
    let sym_id_leak = r#"
model Bad Sym Leak
  symmetric group nodes (1..3)
    val = 0
  leader = 0
  rule elect (for n in nodes)
    if leader == 0
    then leader = n
  always leader >= 0
"#;
    let leak_res = bean(&["check"], sym_id_leak, &[]);
    assert!(!leak_res.status.success());
    assert!(String::from_utf8(leak_res.stderr)
        .unwrap()
        .contains("cannot expose raw member IDs"));

    let sym_liveness = r#"
model Symmetric Progress
  symmetric group nodes (1..2)
    done = 0
  rule finish (for n in nodes)
    must run eventually
    if n.done == 0
    then n.done = 1
  always (every n in nodes: n.done >= 0)
  eventually (every n in nodes: n.done == 1)
"#;
    let sym_live_res = bean(&["check"], sym_liveness, &[]);
    assert!(sym_live_res.status.success(), "{}", String::from_utf8_lossy(&sym_live_res.stderr));
    assert!(String::from_utf8_lossy(&sym_live_res.stdout).contains("4 reachable states (member identities kept"));

    // 7. Custom Refinement Mapping (`--map "queued = lane a + lane b"`): passes valid & rejects buggy!
    let map_ok = Command::new(env!("CARGO_BIN_EXE_bean"))
        .args([
            "refine",
            "examples/solved/two_lane_queue.bean",
            "examples/solved/abstract_queue.bean",
            "--map",
            "queued = lane a + lane b",
        ])
        .output()
        .unwrap();
    assert!(
        map_ok.status.success(),
        "{}",
        String::from_utf8_lossy(&map_ok.stderr)
    );
    let map_out = String::from_utf8(map_ok.stdout).unwrap();
    assert!(map_out.contains("Refinement verified"), "{map_out}");
    assert!(map_out.contains("8 stuttering steps"), "{map_out}");

    // Dropping 2 items in one concrete step violates the single-step abstract queue refinement!
    let bad_queue = include_str!("../examples/solved/two_lane_queue.bean").replace(
        "lane a -= 1\n      lane b += 1",
        "lane a -= 2",
    );
    let tmp_q = std::env::temp_dir().join(format!("bean-bad-queue-{}.bean", std::process::id()));
    fs::write(&tmp_q, &bad_queue).unwrap();
    let map_fail = Command::new(env!("CARGO_BIN_EXE_bean"))
        .args([
            "refine",
            tmp_q.to_str().unwrap(),
            "examples/solved/abstract_queue.bean",
            "--map",
            "queued = lane a + lane b",
        ])
        .output()
        .unwrap();
    fs::remove_file(&tmp_q).unwrap();
    assert!(!map_fail.status.success());
}

#[test]
fn bend_v2_parity_verdict_kernel_refinements_existentials_affine_parallel_and_tla_sets_ltl() {
    // 1. Bend v2 LAWS.bean + PROOF.bean workflow + isolated kernel `--verdict` + `--emit-proof-terms`
    let verdict = Command::new(env!("CARGO_BIN_EXE_bean"))
        .args([
            "verdict",
            "--show-proof",
            "--emit-proof-terms",
            "examples/bend_v2_laws/PROOF.bean",
        ])
        .output()
        .unwrap();
    assert!(
        verdict.status.success(),
        "{}",
        String::from_utf8_lossy(&verdict.stderr)
    );
    let v_out = String::from_utf8(verdict.stdout).unwrap();
    assert!(
        v_out.contains("ALL PROOFS CHECK (kernel verified"),
        "{v_out}"
    );
    assert!(v_out.contains("add_positive_returns_Positive"), "{v_out}");
    assert!(v_out.contains("law cant_win :="), "{v_out}");
    assert!(v_out.contains("exists h (witness provided):"), "{v_out}");
    assert!(v_out.contains("exists ys (witness provided):"), "{v_out}");

    // 2. Sibling LAWS.bean guard: PROOF.bean beside LAWS.bean WITHOUT importing it is refused!
    let tmp_dir = std::env::temp_dir().join(format!("bean-laws-guard-{}", std::process::id()));
    fs::create_dir_all(&tmp_dir).unwrap();
    fs::write(
        tmp_dir.join("LAWS.bean"),
        "laws Secret\n  law one_eq_one\n    1 == 1\n",
    )
    .unwrap();
    fs::write(
        tmp_dir.join("PROOF.bean"),
        "proofs Sneaky\n  guarantee fake\n    2 == 2\n",
    )
    .unwrap();
    let sneaky = Command::new(env!("CARGO_BIN_EXE_bean"))
        .args(["verdict", tmp_dir.join("PROOF.bean").to_str().unwrap()])
        .output()
        .unwrap();
    fs::remove_dir_all(&tmp_dir).unwrap();
    assert!(!sneaky.status.success());
    let sneaky_err = String::from_utf8(sneaky.stderr).unwrap();
    assert!(sneaky_err.contains("SOME PROOFS FAIL"), "{sneaky_err}");
    assert!(sneaky_err.contains("without importing it"), "{sneaky_err}");

    // 3. Open `todo` law fails `bean verdict`
    let open_law = "laws Open\n  law unfinished (for any x: Int)\n    x == x\n    todo\n";
    let open_res = bean(&["verdict"], open_law, &[]);
    assert!(!open_res.status.success());
    let open_err = String::from_utf8(open_res.stderr).unwrap();
    assert!(open_err.contains("SOME PROOFS FAIL"), "{open_err}");

    // 4. Broken refinement return type is rejected!
    let bad_ref = r#"
program Bad Refinement
  type Positive = Int where it > 0
  fn bad_pos(x: Int) -> Positive
    x - 1
"#;
    let ref_fail = bean(&["verdict"], bad_ref, &[]);
    assert!(!ref_fail.status.success());
    let ref_err = String::from_utf8(ref_fail.stderr).unwrap();
    assert!(ref_err.contains("bad_pos_returns_Positive"), "{ref_err}");

    // 5. Wrong existential witness is rejected!
    let bad_wit = r#"
program Bad Witness
  law wrong_half (for any x: Int)
    there is h: Int where h + h == 2 * x
    witness x + 1
"#;
    let wit_fail = bean(&["verdict"], bad_wit, &[]);
    assert!(!wit_fail.status.success());

    // 6. Affine single-use resource (`unique enum`) statically rejects double consumption!
    let bad_affine = r#"
program Bad Affine
  unique enum Ticket
    fresh(id: Int)

  fn ticket_id(t: Ticket) -> Int
    match t
      fresh(id) => id

  fn double_spend(t: Ticket) -> Int
    ticket_id(t) + ticket_id(t)
"#;
    let aff_fail = bean(&["prove"], bad_affine, &[]);
    assert!(!aff_fail.status.success());
    let aff_err = String::from_utf8(aff_fail.stderr).unwrap();
    assert!(aff_err.contains("single-use value 't'"), "{aff_err}");

    // 7. Explicit `let a, b = parallel(e1, e2)` runs concurrently and matches sequential!
    let par_run = Command::new(env!("CARGO_BIN_EXE_bean"))
        .args([
            "run",
            "examples/bend_v2_laws/app.bean",
            "parallel_double_sum(50)",
            "--verify-parallel",
        ])
        .output()
        .unwrap();
    assert!(
        par_run.status.success(),
        "{}",
        String::from_utf8_lossy(&par_run.stderr)
    );
    let par_out = String::from_utf8(par_run.stdout).unwrap();
    assert!(par_out.contains("2550 : Int"), "{par_out}");
    assert!(par_out.contains("sequential==parallel verified"), "{par_out}");

    // 8. TLA+ Full LTL (`eventually always`, `always eventually`) + Finite `set`s pass AND catch bugs!
    let tla_ok = bean(
        &["check"],
        include_str!("../examples/solved/tla_sets_and_ltl.bean"),
        &[],
    );
    assert!(
        tla_ok.status.success(),
        "{}",
        String::from_utf8_lossy(&tla_ok.stderr)
    );
    let tla_out = String::from_utf8(tla_ok.stdout).unwrap();
    assert!(tla_out.contains("16 reachable states"), "{tla_out}");

    // Adding a fair unsync rule breaks `eventually always size of synced == 3` (`<>[]P`)!
    let broken_persist = format!(
        "{}\n  rule drop r1\n    must run eventually\n    if r1 is in synced\n    then remove r1 from synced\n",
        include_str!("../examples/solved/tla_sets_and_ltl.bean")
            .split("  # Safety")
            .next()
            .unwrap()
    ) + "  # Safety"
        + include_str!("../examples/solved/tla_sets_and_ltl.bean")
            .split("  # Safety")
            .nth(1)
            .unwrap();
    let persist_fail = bean(&["check"], &broken_persist, &[]);
    assert!(!persist_fail.status.success());
    let persist_err = String::from_utf8(persist_fail.stderr).unwrap();
    assert!(persist_err.contains("persistence claim"), "{persist_err}");

    // Removing fairness from `pulse on` breaks `always eventually heartbeat == 1` (`[]<>P`)!
    let broken_recur = include_str!("../examples/solved/tla_sets_and_ltl.bean").replace(
        "  rule pulse on\n    must run eventually",
        "  rule pulse on",
    );
    let recur_fail = bean(&["check"], &broken_recur, &[]);
    assert!(!recur_fail.status.success());
}

#[test]
fn full_parity_dependent_types_mutual_io_wgsl_queues_and_liveness_refinement() {
    // 1. Full parity showcase passes E-Graph-free kernel verdict (`bean verdict`)
    let verdict = Command::new(env!("CARGO_BIN_EXE_bean"))
        .args([
            "verdict",
            "--show-proof",
            "examples/solved/full_parity_showcase.bean",
        ])
        .output()
        .unwrap();
    assert!(
        verdict.status.success(),
        "{}",
        String::from_utf8_lossy(&verdict.stderr)
    );
    let v_out = String::from_utf8(verdict.stdout).unwrap();
    assert!(v_out.contains("ALL PROOFS CHECK (kernel verified"), "{v_out}");
    assert!(v_out.contains("clamp_returns_InRange"), "{v_out}");
    assert!(v_out.contains("vec_append_returns_SizedList"), "{v_out}");
    assert!(v_out.contains("even_not_odd"), "{v_out}");
    assert!(v_out.contains("odd_not_even"), "{v_out}");

    // 2. Value-indexed dependent type violation is rejected by prover/kernel!
    let bad_dep = include_str!("../examples/solved/full_parity_showcase.bean").replace(
        "  fn vec_append<T>(n: Int, m: Int, xs: SizedList<T>(n), ys: SizedList<T>(m)) -> SizedList<T>(n + m)\n    append(xs, ys)",
        "  fn vec_append<T>(n: Int, m: Int, xs: SizedList<T>(n), ys: SizedList<T>(m)) -> SizedList<T>(n + m)\n    xs",
    );
    let dep_fail = bean(&["verdict"], &bad_dep, &[]);
    assert!(!dep_fail.status.success());
    let dep_err = String::from_utf8(dep_fail.stderr).unwrap();
    assert!(dep_err.contains("vec_append_returns_SizedList"), "{dep_err}");

    // 3. Non-terminating mutual recursion is statically rejected!
    let bad_mutual = r#"
program Bad Mutual
  enum Nat
    Zero
    Succ(pred: Nat)

  mutual
    fn ping(n: Nat) -> Bool
      pong(n)

    fn pong(n: Nat) -> Bool
      ping(n)
"#;
    let mut_fail = bean(&["verdict"], bad_mutual, &[]);
    assert!(!mut_fail.status.success());
    let mut_err = String::from_utf8(mut_fail.stderr).unwrap();
    assert!(mut_err.contains("failed structural termination check"), "{mut_err}");

    // 4. Purity isolation: pure fn calling io fn, pure fn calling print, and law calling io fn are all rejected!
    let pure_calls_io = r#"
program Bad Purity 1
  io fn noisy(x: Int) -> Int
    print "hi"
    x

  fn sneaky(x: Int) -> Int
    noisy(x)
"#;
    let p1 = bean(&["verdict"], pure_calls_io, &[]);
    assert!(!p1.status.success());
    assert!(
        String::from_utf8_lossy(&p1.stderr).contains("cannot call io function 'noisy'"),
        "{}",
        String::from_utf8_lossy(&p1.stderr)
    );

    let pure_uses_print = r#"
program Bad Purity 2
  fn sneaky(x: Int) -> Int
    print "oops"
    x
"#;
    let p2 = bean(&["verdict"], pure_uses_print, &[]);
    assert!(!p2.status.success());
    assert!(
        String::from_utf8_lossy(&p2.stderr).contains("'print' is only allowed inside an 'io fn'"),
        "{}",
        String::from_utf8_lossy(&p2.stderr)
    );

    let law_calls_io = r#"
program Bad Purity 3
  io fn noisy(x: Int) -> Int
    print "hi"
    x

  law bad_law (for any x: Int):
    noisy(x) == x
"#;
    let p3 = bean(&["verdict"], law_calls_io, &[]);
    assert!(!p3.status.success());
    assert!(
        String::from_utf8_lossy(&p3.stderr).contains("cannot call io function 'noisy'"),
        "{}",
        String::from_utf8_lossy(&p3.stderr)
    );

    // 5. `bean run` executes `io fn` with parallel binding and prints to stdout
    let io_run = Command::new(env!("CARGO_BIN_EXE_bean"))
        .args([
            "run",
            "examples/solved/full_parity_showcase.bean",
            "report_metrics(10)",
            "--verify-parallel",
        ])
        .output()
        .unwrap();
    assert!(
        io_run.status.success(),
        "{}",
        String::from_utf8_lossy(&io_run.stderr)
    );
    let io_out = String::from_utf8(io_run.stdout).unwrap();
    assert_eq!(io_out.matches("Running verified parallel pipeline").count(), 1, "{io_out}");
    assert_eq!(io_out.matches("Combined score: 44").count(), 1, "{io_out}");
    assert!(io_out.contains("44 : Int"), "{io_out}");
    assert!(io_out.contains("sequential==parallel verified"), "{io_out}");

    // 6. WebGPU WGSL compute shader emission emits verified pure kernels and excludes io fn
    let wgsl = Command::new(env!("CARGO_BIN_EXE_bean"))
        .args(["emit", "wgsl", "examples/solved/full_parity_showcase.bean"])
        .output()
        .unwrap();
    assert!(
        wgsl.status.success(),
        "{}",
        String::from_utf8_lossy(&wgsl.stderr)
    );
    let wgsl_out = String::from_utf8(wgsl.stdout).unwrap();
    assert!(wgsl_out.contains("@compute @workgroup_size(64)"), "{wgsl_out}");
    assert!(wgsl_out.contains("fn map_double_plus_one("), "{wgsl_out}");
    assert!(wgsl_out.contains("fn reduce_sum_pair("), "{wgsl_out}");
    assert!(wgsl_out.contains("workgroupBarrier();"), "{wgsl_out}");
    assert!(!wgsl_out.contains("report_metrics"), "io fn must be excluded from WGSL: {wgsl_out}");

    // WGSL on a TLA+ model returns a clear error
    let wgsl_tla = Command::new(env!("CARGO_BIN_EXE_bean"))
        .args(["emit", "wgsl", "examples/seats.bean"])
        .output()
        .unwrap();
    assert!(!wgsl_tla.status.success());

    // 7. TLA+ FIFO queue + conditional persistence + liveness-preserving refinement (`--check-liveness`)
    let fifo_ok = Command::new(env!("CARGO_BIN_EXE_bean"))
        .args(["check", "examples/solved/fifo_broker.bean"])
        .output()
        .unwrap();
    assert!(
        fifo_ok.status.success(),
        "{}",
        String::from_utf8_lossy(&fifo_ok.stderr)
    );
    let ref_ok = Command::new(env!("CARGO_BIN_EXE_bean"))
        .args([
            "refine",
            "examples/solved/fifo_broker.bean",
            "examples/solved/abstract_broker.bean",
            "--map",
            "pending = length of jobs",
            "--check-liveness",
        ])
        .output()
        .unwrap();
    assert!(
        ref_ok.status.success(),
        "{}",
        String::from_utf8_lossy(&ref_ok.stderr)
    );
    let ref_out = String::from_utf8(ref_ok.stdout).unwrap();
    assert!(ref_out.contains("liveness preserved"), "{ref_out}");

    // Stuttering-divergent concrete broker: passes safety-only `refine`, FAILS `refine --check-liveness`!
    let stutter_conc = r#"
model StutteringBroker
  enum Job: normal, urgent

  queue jobs of Job max 3
  accepting starts at 1
  heartbeat starts at 0

  action enqueue normal
    when accepting == 1
    when jobs is not full
    push normal to jobs

  action close intake
    when accepting == 1
    set accepting to 0

  action process next
    when jobs is not empty
    pop jobs

  fair action idle heartbeat
    set heartbeat to 1 - heartbeat

  always length of jobs >= 0 and length of jobs <= 3
"#;
    let tmp_stutter = std::env::temp_dir().join(format!("bean-stutter-{}.bean", std::process::id()));
    fs::write(&tmp_stutter, stutter_conc).unwrap();
    let safety_only = Command::new(env!("CARGO_BIN_EXE_bean"))
        .args([
            "refine",
            tmp_stutter.to_str().unwrap(),
            "examples/solved/abstract_broker.bean",
            "--map",
            "pending = length of jobs",
        ])
        .output()
        .unwrap();
    assert!(
        safety_only.status.success(),
        "safety refinement alone should allow stuttering: {}",
        String::from_utf8_lossy(&safety_only.stderr)
    );
    let live_fail = Command::new(env!("CARGO_BIN_EXE_bean"))
        .args([
            "refine",
            tmp_stutter.to_str().unwrap(),
            "examples/solved/abstract_broker.bean",
            "--map",
            "pending = length of jobs",
            "--check-liveness",
        ])
        .output()
        .unwrap();
    fs::remove_file(&tmp_stutter).unwrap();
    assert!(!live_fail.status.success());
    let live_err = String::from_utf8(live_fail.stderr).unwrap();
    assert!(
        live_err.contains("liveness refinement failed") && live_err.contains("fair stuttering loop"),
        "{live_err}"
    );
}

#[test]
fn verdict_requires_something_to_check() {
    for command in [&["verdict"][..], &["prove", "--verdict"]] {
        let out = bean(command, "proofs Empty\n", &[]);
        assert!(!out.status.success());
        assert!(String::from_utf8_lossy(&out.stderr).contains("no laws or theorems"));
    }
}

#[test]
fn a_witness_must_satisfy_its_type_and_the_claim() {
    let source = "laws Booking
  type Between(low: Int, high: Int) = Int where it >= low and it <= high
  law find_seat (for any limit: Int)
    when limit >= 1
    there is seat: Between(1, limit) where seat == seat
  proof find_seat
    witness limit
";
    let ok = bean(&["verdict"], source, &["--emit-proof-terms"]);
    assert!(ok.status.success(), "{}", String::from_utf8_lossy(&ok.stderr));
    for bad in ["0", "limit + 1"] {
        let broken = source.replace("witness limit", &format!("witness {bad}"));
        for command in [&["verdict"][..], &["emit", "rust"]] {
            let out = bean(command, &broken, &[]);
            assert!(!out.status.success(), "{bad} was accepted");
            assert!(out.stdout.is_empty());
            let err = String::from_utf8_lossy(&out.stderr);
            assert!(err.contains("find_seat") && err.contains("witness"), "{err}");
        }
    }
}

#[test]
fn one_input_per_line_preserves_the_proof_and_output() {
    let compact = "program Booking
  fn reserve(used: Int, seats: Int, limit: Int) -> Int
    ensures result >= used
    if seats <= 0
      used
    else if used + seats <= limit
      used + seats
    else
      used

  law within_limit (for any used: Int, seats: Int, limit: Int)
    when used <= limit
    reserve(used, seats, limit) <= limit
";
    let readable = include_str!("../examples/booking.bean");
    for command in [
        &["verdict", "--emit-proof-terms"][..],
        &["emit", "rust"],
        &["emit", "go"],
        &["emit", "typescript"],
    ] {
        let before = bean(command, compact, &[]);
        let after = bean(command, readable, &[]);
        assert!(before.status.success(), "{}", String::from_utf8_lossy(&before.stderr));
        assert!(after.status.success(), "{}", String::from_utf8_lossy(&after.stderr));
        assert_eq!(String::from_utf8(before.stdout), String::from_utf8(after.stdout));
    }
    for (request, expected) in [(1, 3), (2, 2), (-1, 2)] {
        let call = format!("reserve(2, {request}, 3)");
        let result = bean(&["run"], readable, &[&call]);
        assert!(result.status.success());
        assert!(String::from_utf8_lossy(&result.stdout).starts_with(&format!("{expected} : Int")));
    }
    let broken = readable.replace("else if used + seats", "else if used");
    let out = bean(&["verdict"], &broken, &[]);
    assert!(!out.status.success());
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(err.contains("used = 0, seats = 1, limit = 0") && err.contains("expected 1 to be at most 0"), "{err}");
}

#[test]
fn input_diagnostics_preserve_source_lines_and_index_names() {
    let source = include_str!("../examples/booking.bean").replace("takes seats:", "takes used:");
    let out = bean(&["check"], &source, &[]);
    let error = String::from_utf8_lossy(&out.stderr);
    assert!(error.contains("line 5: duplicate parameter 'used'"), "{error}");

    let source = "laws Index names
  type Between(low: Int, high: Int) = Int where it >= low and it <= high
  law example
    for any high: Int
    when high is 2
    there is n: Between(high, 1) where n is 1
    witness 1
";
    let out = bean(&["verdict"], source, &[]);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success());
    assert!(err.contains("witness n") && err.contains("high = 2"), "{err}");
}

#[test]
fn mutual_functions_cannot_skip_a_boolean_return_condition() {
    let source = "program Confirmation
  type Confirmed = Bool where it
  mutual
    function confirm
      returns Confirmed
      true
";
    let ok = bean(&["verdict"], source, &[]);
    assert!(ok.status.success(), "{}", String::from_utf8_lossy(&ok.stderr));
    let out = bean(&["verdict"], &source.replace("true", "false"), &[]);
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("confirm_returns_Confirmed"));
}

#[test]
fn until_checks_every_prefix_and_requires_progress() {
    let source = include_str!("../examples/booking_window.bean");
    let ok = bean(&["check"], source, &[]);
    assert!(ok.status.success(), "{}", String::from_utf8_lossy(&ok.stderr));
    let too_early = source.replace("at most 1", "at most 0");
    let unfair = source.replace("    must run eventually\n", "");
    for (model, expected) in [
        (&too_early, "step 1: reserve -> seats taken = 1"),
        (&unfair, "stutters forever"),
    ] {
        let out = bean(&["check"], model, &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success());
        assert!(err.contains("until seats taken") && err.contains(expected), "{err}");
    }
    let initially_full = source.replace("starts at 0", "starts at 2").replace("at most 1", "at most 0");
    assert!(bean(&["check"], &initially_full, &[]).status.success());
    for valid in [source, &initially_full] {
        let symbolic = bean(&["prove"], valid, &[]);
        assert!(symbolic.status.success(), "{}", String::from_utf8_lossy(&symbolic.stderr));
    }
    for broken in [too_early, unfair] {
        let symbolic = bean(&["prove"], &broken, &[]);
        assert!(!symbolic.status.success() && symbolic.stdout.is_empty());
        assert!(String::from_utf8_lossy(&symbolic.stderr).contains("until seats taken"));
    }
}

#[test]
fn comparisons_agree_on_equal_and_unequal_inputs_in_both_languages() {
    for (words, expected) in [
        ("is", [false, true, false]),
        ("is not", [true, false, true]),
        ("is less than", [true, false, false]),
        ("is greater than", [false, false, true]),
        ("is at most", [true, true, false]),
        ("is at least", [false, true, true]),
    ] {
        for (x, holds) in expected.into_iter().enumerate() {
            let law = format!("laws Bounds\n  law bound\n    {x} {words} 1\n");
            let model = format!("model Bounds\n  value starts at {x}\n  always value {words} 1\n");
            for (cmd, source) in [("verdict", law), ("check", model)] {
                let out = bean(&[cmd], &source, &[]);
                let err = String::from_utf8_lossy(&out.stderr);
                assert_eq!(out.status.success(), holds, "{source}\n{err}");
                if !holds {
                    assert!(err.contains("counterexample") || err.contains("initial:"), "{err}");
                }
            }
        }
    }
}

#[test]
fn until_is_checked_on_the_projected_execution() {
    let spec = "model Delivery
  done starts at 0
  busy starts at 0

  fair action deliver
    when done is 0
    set done to 1

  action toggle
    set busy to 1 - busy

  until done is 1, done is 0
";
    let concrete = "model Retries
  done starts at 0
  busy starts at 0
  fair action toggle
    set busy to 1 - busy
  always done is 0
";
    let path = std::env::temp_dir().join(format!("bean-delivery-{}.bean", std::process::id()));
    fs::write(&path, spec).unwrap();
    let abstract_path = path.to_str().unwrap();
    let safety = bean(&["refine"], concrete, &[abstract_path]);
    let progress = bean(&["refine"], concrete, &[abstract_path, "--check-liveness"]);
    fs::remove_file(path).unwrap();
    assert!(safety.status.success(), "{}", String::from_utf8_lossy(&safety.stderr));
    assert!(!progress.status.success());
    let err = String::from_utf8_lossy(&progress.stderr);
    assert!(err.contains("abstract claim 'until done") && err.contains("fair cycle"), "{err}");
}

#[test]
fn nested_temporal_claims_follow_one_execution_at_a_time() {
    let choice = "model Choose
  value starts at 0
  fair action left
    when value is 0
    set value to 1
  fair action right
    when value is 0
    set value to 2
  on every run ";
    for (claim, holds) in [
        ("eventually value is 1 or eventually value is 2", true),
        ("not (eventually value is 1 and eventually value is 2)", true),
        ("always (value is 0 implies eventually always value is not 0)", true),
        ("value is 0 until (value is 1 or value is 2)", true),
        ("eventually (value is 0 and next value is 2)", false),
        ("next value is not 0", false), // A finite stutter is fair.
        ("always eventually value is 1", false),
        ("not (value is 0 until value is 1)", false),
    ] {
        let out = bean(&["check"], &format!("{choice}{claim}"), &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.success(), holds, "{claim}: {err}");
        if !holds {
            assert!(err.contains("loop begins"), "{err}");
        }
    }
}

#[test]
fn nested_temporal_claims_check_all_obligations_and_fairness() {
    let progress = include_str!("../examples/booking_progress.bean");
    assert!(bean(&["check"], progress, &[]).status.success());
    let unfair = progress.replace("    must run eventually\n", "");
    let out = bean(&["emit", "typescript"], &unfair, &[]);
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("stutter -> seats taken = 1"));
    let toggle = "model Toggle
  value starts at 0
  done starts at 0
  fair action switch
    set value to 1 - value
  fair action finish
    when value is 1 and done is 0
    set done to 1
  always done is 0 or done is 1
  on every run
    (always eventually value is 1 and always eventually value is 0)
    implies eventually always done is 1";
    let out = bean(&["check"], toggle, &[]);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && err.contains("switch ->"), "{err}");
    let strong = toggle.replace("fair action finish", "strongly fair action finish");
    assert!(bean(&["check"], &strong, &[]).status.success());
    for (model, expected) in [(progress, true), (&unfair[..], false), (toggle, false), (&strong[..], true)] {
        let out = bean(&["prove"], model, &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.success(), expected, "{err}");
        if !expected {
            assert!(err.contains("disproved by a repeating fair run"), "{err}");
        }
    }
    let missing_bound = progress.replace("always seats taken is at least 0", "");
    assert!(bean(&["check"], &missing_bound, &[]).status.success());
    let symbolic = bean(&["prove"], &missing_bound, &["--show-proof"]);
    assert!(symbolic.status.success());
    assert!(String::from_utf8_lossy(&symbolic.stdout)
        .contains("no violating fair cycle across 3 predicate states"));
    let limited = bean(&["check"], progress, &["--max-states", "3"]);
    assert!(String::from_utf8_lossy(&limited.stderr).contains("inconclusive"));
}

#[test]
fn nested_temporal_claims_use_the_projection_and_concrete_fairness() {
    let abstract_model = "model Delivery
  done starts at 0
  busy starts at 0
  fair action deliver
    when done is 0
    set done to 1
  action toggle
    set busy to 1 - busy
  on every run always eventually busy is 1 implies eventually always done is 1";
    let concrete = "model Retries
  busy starts at 0
  delivered starts at 0
  fair action toggle
    set busy to 1 - busy
  always delivered is 0";
    let path = std::env::temp_dir().join(format!("bean-nested-{}.bean", std::process::id()));
    fs::write(&path, abstract_model).unwrap();
    let result = bean(&["refine"], concrete, &[path.to_str().unwrap(), "--map", "done = delivered", "--check-liveness"]);
    fs::remove_file(path).unwrap();
    let err = String::from_utf8_lossy(&result.stderr);
    assert!(!result.status.success());
    assert!(err.contains("abstract claim 'on every run") && err.contains("toggle ->"), "{err}");
}

#[test]
fn later_witnesses_depend_on_earlier_values_and_must_meet_their_bounds() {
    let source = include_str!("../examples/split_bill.bean");
    let out = bean(&["verdict"], source, &["--emit-proof-terms"]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let proof = String::from_utf8_lossy(&out.stdout);
    assert!(proof.contains("exists first") && proof.contains("exists second"));
    assert_eq!(proof.matches("witness condition 1").count(), 2);

    for (from, to, expected) in [
        ("first = 1", "first = 0", "witness first condition"),
        ("first = 1", "first = 2", "witness second condition"),
        ("total - first", "total", "expected 3 to equal 2"),
        ("witness second = total - first", "", "needs a value for 'second'"),
        ("second = total - first", "first = 1", "witness second ="),
        ("first = 1", "first = second", "second"),
        ("second = total - first", "second = false", "Bool"),
    ] {
        let broken = source.replace(from, to);
        let out = bean(&["verdict"], &broken, &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && err.contains(expected), "{to}: {err}");
    }
}

#[test]
fn run_checks_inputs_before_the_function_body() {
    let source = "program Transfer
  type Positive = Int where it is greater than 0
  io function pay
    takes balance: Int
    takes amount: Positive
    returns Int
    requires amount is at most balance
    print \"Paid\"
    balance - amount";
    let ok = bean(&["run"], source, &["pay(4, 4)"]);
    assert!(ok.status.success(), "{}", String::from_utf8_lossy(&ok.stderr));
    assert!(String::from_utf8_lossy(&ok.stdout).starts_with("Paid\n0 : Int"));
    for (call, expected) in [
        ("pay(4, 0)", "amount must satisfy Positive"),
        ("pay(4, 5)", "requires amount is at most balance"),
    ] {
        let out = bean(&["run"], source, &[call]);
        assert!(!out.status.success());
        assert!(out.stdout.is_empty(), "invalid payment produced an effect");
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(err.contains("pay") && err.contains(expected), "{err}");
    }
}

#[test]
fn checked_calls_preserve_single_use_inputs_and_existing_names() {
    let source = "program Tickets
  unique enum Ticket
    fresh(id: Int)
  fn number(t: Ticket) -> Int
    match t
      fresh(id) => id
  fn accept(t: Ticket, price: Int) -> Int
    requires price is at least 0
    number(t) + price";
    let ok = bean(&["run"], source, &["accept(fresh(2), 3)"]);
    assert!(ok.status.success(), "{}", String::from_utf8_lossy(&ok.stderr));
    assert!(String::from_utf8_lossy(&ok.stdout).starts_with("5 : Int"));

    let consumed = source.replace("requires price", "requires number(t)");
    let out = bean(&["emit", "rust"], &consumed, &[]);
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("consume single-use input 't'"));

    for conflict in [
        format!("{source}\n  fn try_accept() -> Int\n    0"),
        source.replace("fresh", "try_accept"),
    ] {
        for target in ["rust", "go", "typescript"] {
            let out = bean(&["emit", target], &conflict, &[]);
            let err = String::from_utf8_lossy(&out.stderr);
            assert!(!out.status.success() && out.stdout.is_empty());
            assert!(err.contains("already in use"), "{target}: {err}");
        }
    }
}

#[test]
fn population_proofs_reject_missing_agents_and_increasing_counts() {
    let source = include_str!("../examples/token_handoff.bean");
    for (from, to, expected) in [
        ("idle and holding", "holding", "number of agents"),
        ("idle and holding", "holding and holding", "step 2: deliver"),
        ("start with holding", "start with holding and sending", "starting group"),
        ("everyone else idle", "everyone else unknown", "unknown state"),
    ] {
        let out = bean(&["emit", "lean"], &source.replace(from, to), &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(out.stdout.is_empty() && !out.status.success());
        assert!(err.contains(expected), "{err}");
    }
}

#[test]
fn theories_require_explicit_laws_and_reject_unchecked_proof_steps() {
    let source = include_str!("../examples/typed_proofs.bean");
    for (from, to, expected) in [
        ("use proof", "use sorry", "not allowed"),
        ("use proof", "use by admit", "not allowed"),
        ("use proof", "trust me", "unknown proof step"),
        ("then Paired m", "then Paired m; skip", "invalid theory expression"),
    ] {
        let out = bean(&["verdict"], &source.replace(from, to), &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(out.stdout.is_empty() && !out.status.success());
        assert!(err.contains(expected), "{err}");
    }
    let empty = bean(&["verdict"], "theory Empty\n  universe u", &[]);
    assert!(!empty.status.success());
    assert!(String::from_utf8_lossy(&empty.stderr).contains("add a law"));
}

#[test]
fn gpu_rejects_effects_and_wrong_arities_before_dispatch() {
    let source = include_str!("../examples/solved/full_parity_showcase.bean");
    for (name, expected) in [
        ("report_metrics", "cannot run on WebGPU"),
        ("sum_pair", "1 Int inputs"),
        ("missing", "unknown function"),
    ] {
        let out = bean(&["gpu"], source, &["map", name]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(out.stdout.is_empty() && !out.status.success());
        assert!(err.contains(expected), "{err}");
    }
}

#[test]
fn population_search_replays_the_rule_sequence_and_honors_the_budget() {
    let source = include_str!("../examples/token_handoff.bean");
    let broken = source.replace("idle and holding", "holding and holding");
    let out = bean(&["prove"], &broken, &[]);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success());
    assert!(err.contains("2 workers") && err.contains("step 1: send") && err.contains("step 2: deliver"), "{err}");
    assert!(err.contains("holding = 2"), "{err}");

    let safe = source.replace("in holding or sending", "in holding");
    let out = bean(&["check"], &safe, &["--max-states", "1"]);
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("inconclusive"));
}

#[test]
fn population_rules_use_distinct_agents_and_check_every_claim() {
    let source = include_str!("../examples/readers_writers.bean");
    for (from, to, claim, step) in [
        ("reading and reading become ready and idle", "reading becomes ready",
            "always at most 2 in reading", "step 3: begin reading"),
        ("idle become reading and reading", "idle become reading and writing",
            "never reading and writing together", "step 1: begin reading"),
    ] {
        let out = bean(&["verdict"], &source.replace(from, to), &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success());
        assert!(err.contains(claim) && err.contains(step), "{err}");
    }
}

#[test]
fn one_population_size_can_be_safe_when_two_workers_break_the_rule() {
    let source = include_str!("../examples/token_handoff.bean")
        .replace("idle and holding", "holding and holding");
    let one = bean(&["check"], &source, &["--param", "workers=1"]);
    assert!(one.status.success());
    assert!(String::from_utf8_lossy(&one.stdout).contains("2 reachable states and 1 enabled transitions"));
    let two = bean(&["check"], &source, &["--param", "workers=2"]);
    assert!(!two.status.success());
    let trace = String::from_utf8_lossy(&two.stderr);
    assert!(trace.contains("step 2: deliver") && trace.contains("holding = 2"), "{trace}");
    for size in ["workers=0", "workers=-1", "unknown=2"] {
        assert!(!bean(&["check"], &source, &["--param", size]).status.success());
    }
    for target in ["rust", "go", "typescript"] {
        let out = bean(&["emit", target], &source, &[]);
        assert!(!out.status.success() && out.stdout.is_empty());
        assert!(String::from_utf8_lossy(&out.stderr).contains("disproved with 2 workers"));
    }
}

#[test]
fn population_progress_needs_a_fair_exit_and_decreasing_work() {
    let source = include_str!("../examples/drain_jobs.bean");
    let six = bean(&["check"], source, &["--param", "jobs=6"]);
    assert!(six.status.success());
    assert!(String::from_utf8_lossy(&six.stdout).contains("28 reachable states and 57 enabled transitions"));

    let unfair = source.replace("    must run eventually\n    running", "    running");
    let one = bean(&["check"], &unfair, &["--param", "jobs=1"]);
    let trace = String::from_utf8_lossy(&one.stderr);
    assert!(!one.status.success());
    assert!(trace.contains("stutters forever at: waiting = 0, running = 1, done = 0"), "{trace}");

    let cycle = format!("{source}\n  rule retry\n    running becomes waiting");
    let short = bean(&["emit", "rust"], &cycle, &["--max-k", "1"]);
    assert!(!short.status.success() && short.stdout.is_empty());
    assert!(String::from_utf8_lossy(&short.stderr).contains("inconclusive: no nonnegative linear measure"));

    let duplicate = format!("{source}\n  eventually everyone stays running");
    for (model, expected) in [
        (unfair, "stutter forever at step 1"),
        (cycle, "repeat steps 1 through 2 forever"),
        (duplicate, "only one final state"),
    ] {
        let out = bean(&["emit", "lean"], &model, &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(out.stdout.is_empty() && !out.status.success());
        assert!(err.contains(expected), "{err}");
    }
}

#[test]
fn theory_matches_and_proof_cases_reject_unchecked_input() {
    let source = include_str!("../examples/first_item.bean");
    for (from, to, expected) in [
        ("=> item", "=> sorry", "not allowed"),
        ("=> item", "item", "expected 'Constructor fields => value'"),
        ("      by definition", "    by definition", "under this case"),
    ] {
        let out = bean(&["verdict"], &source.replace(from, to), &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(out.stdout.is_empty() && !out.status.success());
        assert!(err.contains(expected), "{err}");
    }
    let out = bean(&["run"], source, &["42\n#eval IO.println 123"]);
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("invalid theory expression"));
}

#[test]
fn single_use_follows_nested_fields_even_with_forward_references() {
    let source = include_str!("../examples/tickets.bean");
    let nested = source.replace("  enum Envelope", "  enum Parcel\n    wrapped(e: Envelope)\n\n  enum Envelope");
    let valid = format!("{nested}\n  fn open(p: Parcel) -> Int\n    match p\n      wrapped(e) => redeem(e)");
    let ok = bean(&["run"], &valid, &["open(wrapped(sealed(fresh(7))))"]);
    assert!(ok.status.success(), "{}", String::from_utf8_lossy(&ok.stderr));
    assert!(String::from_utf8_lossy(&ok.stdout).starts_with("7 : Int"));
    let twice = format!("{valid}\n  fn twice(p: Parcel) -> Int\n    open(p) + open(p)");
    for target in ["rust", "go", "typescript"] {
        let out = bean(&["emit", target], &twice, &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(out.stdout.is_empty() && !out.status.success());
        assert!(err.contains("single-use value 'p'") && err.contains("twice"), "{err}");
    }
    let reusable = twice.replace("single-use enum", "enum");
    let ok = bean(&["run"], &reusable, &["twice(wrapped(sealed(fresh(7))))"]);
    assert!(ok.status.success());
    assert!(String::from_utf8_lossy(&ok.stdout).starts_with("14 : Int"));
}

#[test]
fn integer_exports_refuse_unsupported_programs_before_writing() {
    for target in ["lean", "rocq"] {
        let out = bean(&["emit", target], include_str!("../examples/tickets.bean"), &[]);
        assert!(!out.status.success() && out.stdout.is_empty());
        let source = include_str!("../examples/booking.bean").replace("at least used", "greater than used");
        let out = bean(&["emit", target], &source, &[]);
        assert!(!out.status.success() && out.stdout.is_empty());
        assert!(String::from_utf8_lossy(&out.stderr).contains("reserve_ensures"));
    }
}

#[test]
fn direct_calls_require_valid_inputs_on_the_branch_that_runs() {
    let source = include_str!("../examples/checkout.bean");
    let valid = bean(&["verdict"], source, &[]);
    assert!(valid.status.success(), "{}", String::from_utf8_lossy(&valid.stderr));
    assert!(String::from_utf8_lossy(&valid.stdout).contains("checkout_calls_charge"));
    let invalid = source.replace("at most 0", "less than 0");
    for command in [
        &["check"][..], &["verdict"], &["emit", "rust"], &["emit", "go"],
        &["emit", "typescript"], &["emit", "lean"], &["emit", "rocq"],
    ] {
        let out = bean(command, &invalid, &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(out.stdout.is_empty() && !out.status.success());
        assert!(err.contains("checkout_calls_charge") && err.contains("counterexample: total = 0"), "{err}");
    }
}

#[test]
fn input_proofs_keep_arguments_and_parallel_bindings_in_their_original_scope() {
    let source = "program Order
  fn ordered(x: Int, y: Int) -> Int
    requires x <= y
    y
  fn result(x: Int, y: Int) -> Int
    requires y <= x
    ordered(y, x)";
    for valid in ["ordered(y, x)", "let x, y = parallel(y, x)\n    ordered(x, y)"] {
        let out = bean(&["verdict"], &source.replace("ordered(y, x)", valid), &[]);
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    }
    for invalid in ["ordered(x, y)", "let x, y = parallel(y, x)\n    ordered(y, x)"] {
        let out = bean(&["verdict"], &source.replace("ordered(y, x)", invalid), &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && err.contains("counterexample: x = 0, y = -1"), "{err}");
    }
}

#[test]
fn generic_helpers_distinguish_reusable_values_from_single_use_tickets() {
    let source = "program Tickets
  single-use enum Ticket
    ticket(id: Int)
  enum Pair<T>
    both(left: T, right: T)
  fn duplicate<T>(value: T) -> Pair<T>
    both(value, value)
  fn deliver<single-use T>(value: T) -> T
    value
  fn twice(n: Int) -> Int
    let x = deliver(n)
    x + x";
    for (expr, expected) in [
        ("duplicate(1)", "both(1, 1) : Pair<Int>"),
        ("deliver(ticket(7))", "ticket(7) : Ticket"),
        ("twice(2)", "4 : Int"),
    ] {
        let out = bean(&["run"], source, &[expr]);
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        assert!(String::from_utf8_lossy(&out.stdout).starts_with(expected));
    }
    for call in ["duplicate(ticket(1))", "ticket(1) |> duplicate"] {
        let out = bean(&["run"], source, &[call]);
        assert!(!out.status.success() && out.stdout.is_empty());
        assert!(String::from_utf8_lossy(&out.stderr).contains("'Ticket' is single-use"));
    }
    let invalid = source.replace("duplicate<T>", "duplicate<single-use T>");
    let out = bean(&["check"], &invalid, &[]);
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("already consumed"));
    let invalid = format!("{source}\n  fn bad(t: Ticket) -> Pair<Ticket>\n    duplicate(t)");
    let out = bean(&["emit", "rust"], &invalid, &[]);
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("'Ticket' is single-use"));
}

#[test]
fn single_use_checks_the_inferred_type_of_local_results() {
    let source = "program Tickets
  single-use enum Ticket
    fresh(id: Int)
  fn redeem(t: Ticket) -> Int
    match t
      fresh(id) => id
  fn caller(get: fn(Int) -> Ticket, n: Int) -> Int
    let ticket = get(n)
    redeem(ticket)";
    for binding in ["ticket = get(n)", "ticket, other = parallel(get(n), n)"] {
        let valid = source.replace("ticket = get(n)", binding);
        let ok = bean(&["run"], &valid, &["caller(x => fresh(x), 7)"]);
        assert!(ok.status.success(), "{}", String::from_utf8_lossy(&ok.stderr));
        assert!(String::from_utf8_lossy(&ok.stdout).starts_with("7 : Int"));
        let out = bean(&["check"], &format!("{valid} + redeem(ticket)"), &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && err.contains("single-use value 'ticket'"), "{err}");
    }
}

#[test]
fn a_witness_must_be_callable_before_it_can_prove_a_law() {
    let source = include_str!("../examples/receipt.bean");
    let invalid = source.replace("at least 2", "at least 1");
    for command in [
        &["check"][..], &["prove"], &["verdict"], &["emit", "rust"],
        &["emit", "go"], &["emit", "typescript"], &["emit", "lean"], &["emit", "rocq"],
    ] {
        let out = bean(command, &invalid, &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(out.stdout.is_empty() && !out.status.success(), "{command:?} accepted charge(0)");
        assert!(err.contains("one_receipt") && err.contains("charge") && err.contains("Positive"), "{err}");
        assert!(err.contains("counterexample: total = 1"), "{err}");
    }
    let out = bean(&["verdict"], source, &[]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert!(String::from_utf8_lossy(&out.stdout).contains("one_receipt_calls_charge"));
}

fn with_charge(declarations: &str) -> String {
    format!("program Payment
  type Positive = Int where it > 0
  fn charge(amount: Positive) -> Int
    amount
{declarations}")
}

#[test]
fn only_earlier_guards_can_justify_a_call() {
    for (header, guard, body) in [
        ("law valid\n    for any x: Int", "when", "then x > 0"),
        ("fn valid(x: Int) -> Int", "requires", "x"),
    ] {
        let first = format!("{guard} x > 0");
        let second = format!("{guard} charge(x) > 0");
        let source = |a: &str, b: &str| with_charge(&format!("  {header}\n    {a}\n    {b}\n    {body}"));
        let valid = bean(&["verdict"], &source(&first, &second), &[]);
        assert!(valid.status.success(), "{}", String::from_utf8_lossy(&valid.stderr));
        let out = bean(&["verdict"], &source(&second, &first), &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && err.contains("counterexample: x = 0"), "{err}");
    }
}

#[test]
fn claims_postconditions_and_calculations_cannot_hide_bad_calls() {
    for claim in [
        "  law paid\n    for any x: Int\n    then charge(x) is x",
        "  fn same(x: Int) -> Int\n    ensures charge(result) is x\n    x",
        "  law same\n    for any x: Int\n    then x is x\n    prove step by step\n      x\n      charge(x)\n      x",
        "  fn same(x: Int) -> Int
    requires x == x
    x
  fn pay(x: Int) -> Int
    same(x)
  proof pay_calls_same_1
    prove step by step
      x
      charge(x)
      x",
    ] {
        let out = bean(&["verdict"], &with_charge(claim), &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && err.contains("Check the call to 'charge'"), "{err}");
        assert!(err.contains("counterexample: x = 0"), "{err}");
    }
}

#[test]
fn a_valid_witness_cannot_hide_an_undefined_public_validator() {
    let source = with_charge("  type Billed = Int where charge(it) is it
  law paid
    there is amount: Billed
    where amount is 1
    witness amount = 1");
    for command in [&["verdict"][..], &["emit", "rust"], &["emit", "go"], &["emit", "typescript"]] {
        let out = bean(command, &source, &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && out.stdout.is_empty(), "{command:?}");
        assert!(err.contains("Billed_calls_charge") && err.contains("counterexample: it = 0"), "{err}");
    }
}

#[test]
fn a_later_witness_uses_the_first_value_in_its_type_and_claim() {
    for (ty, payment) in [("Billed", "amount"), ("Int", "charge(amount)")] {
        let source = with_charge(&format!("  type Billed = Int where if it > 0 then charge(it) is it else false
  law paid
    for any x: Int
    when x >= 2
    there is fee: Int
    there is amount: {ty}
    where {payment} + fee is x
    witness fee = 1
    witness amount = x - fee"));
        let out = bean(&["verdict"], &source, &[]);
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let out = bean(&["verdict"], &source.replace(">= 2", ">= 1"), &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && err.contains("counterexample: x = 1"), "{err}");
    }
}

#[test]
fn inserting_call_checks_preserves_explicit_lemma_references() {
    let source = with_charge("  law paid
    for any x: Int
    when x >= 1
    then charge(x) is x
  law zero_fee
    for any x: Int
    then x + 0 is x
  law unchanged
    for any x: Int
    then x + 0 is x
    using zero_fee");
    let out = bean(&["verdict", "--show-proof"], &source, &[]);
    let report = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success() && report.contains("paid_calls_charge"), "{report}");
    assert!(report.contains("using zero_fee"), "{report}");
}

#[test]
fn transfer_checks_the_boolean_branch_and_the_local_amount() {
    let source = include_str!("../examples/transfer.bean");
    let out = bean(&["verdict"], source, &[]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    for (call, expected) in [
        ("transfer(1, true)", 0),
        ("transfer(51, true)", 50),
        ("transfer(51, false)", 0),
        ("transfer(52, true)", 0),
    ] {
        let out = bean(&["run"], source, &[call]);
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        assert!(String::from_utf8_lossy(&out.stdout).starts_with(&format!("{expected} : Int")));
    }
    let invalid = source.replace("and amount is greater than 0", "and amount is at least 0");
    let out = bean(&["verdict"], &invalid, &[]);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && err.contains("counterexample: total = 1, enabled = true"), "{err}");
}

#[test]
fn a_boolean_guard_can_meet_a_boolean_input_contract() {
    let source = "program Approval
  fn approve(enabled: Bool) -> Bool
    requires enabled
    enabled

  law approval
    for any enabled: Bool
    when enabled
    then approve(enabled) is true";
    let out = bean(&["verdict"], source, &[]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let out = bean(&["verdict"], &source.replace("when enabled", "when not enabled"), &[]);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && err.contains("requires enabled"), "{err}");
    assert!(err.contains("counterexample: enabled = false"), "{err}");
}

#[test]
fn callbacks_check_the_amount_after_the_fee() {
    let source = include_str!("../examples/callbacks.bean");
    let invalid = source.replacen("at least 2", "at least 1", 1);
    for command in [
        &["check"][..], &["verdict"], &["emit", "lean"], &["emit", "rocq"],
        &["emit", "rust"], &["emit", "go"], &["emit", "typescript"],
    ] {
        let out = bean(command, &invalid, &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(out.stdout.is_empty() && !out.status.success(), "{command:?} accepted charge(0)");
        assert!(err.contains("charge") && err.contains("counterexample: total = 1"), "{err}");
    }
    let invalid = source.replace("tip is at least 0", "tip is at least -1");
    let out = bean(&["verdict"], &invalid, &[]);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && err.contains("total = 2, tip = -1"), "{err}");
    let out = bean(&["verdict"], source, &[]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let out = bean(&["run"], source, &["pay(2)"]);
    assert!(out.status.success() && String::from_utf8_lossy(&out.stdout).starts_with("1 : Int"));
}

#[test]
fn a_callback_cannot_bypass_termination() {
    let source = "program Loop
  fn invoke(f: fn(Int) -> Int, x: Int) -> Int
    f(x)
  fn spin(x: Int) -> Int
    invoke(spin, x)";
    for measure in ["", "    decreases x\n"] {
        let input = source.replace("    invoke(spin", &format!("{measure}    invoke(spin"));
        let out = bean(&["check"], &input, &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && err.contains("spin") && err.contains("callback"), "{err}");
    }
}

#[test]
fn recursion_compares_with_the_input_before_local_names_are_reused() {
    let source = "program Loop
  fn invoke(f: fn(Int) -> Int, x: Int) -> Int
    f(x)
  fn countdown(x: Int) -> Int
    decreases x
    if x <= 0
      0
    else
      STEP";
    for step in [
        "invoke(x => countdown(x - 1), x + 1)",
        "let x = x + 1\n      countdown(x - 1)",
        "let x, y = parallel(x + 1, x)\n      countdown(x - 1)",
        "let x, y = parallel(x - 1, x)\n      countdown(y)",
    ] {
        let out = bean(&["check"], &source.replace("STEP", step), &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && err.contains("termination check failed"), "{step}: {err}");
    }
    for step in [
        "invoke(y => countdown(x - 1), x + 1)",
        "let x = x - 1\n      countdown(x)",
        "let x, y = parallel(x + 1, x - 1)\n      countdown(y)",
    ] {
        let out = bean(&["run"], &source.replace("STEP", step), &["countdown(5)"]);
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        assert!(String::from_utf8_lossy(&out.stdout).starts_with("0 : Int"));
    }
}

#[test]
fn a_callback_parameter_is_not_a_smaller_constructor_field() {
    let source = "program Loop
  enum Nat
    zero
    next(n: Nat)
  fn invoke(f: fn(Nat) -> Int, n: Nat) -> Int
    f(n)
  fn spin(n: Nat) -> Int
    match n
      zero => 0
      next(rest) => invoke(rest => spin(rest), n)";
    let out = bean(&["check"], source, &[]);
    assert!(!out.status.success() && String::from_utf8_lossy(&out.stderr).contains("structural termination"));
    let safe = source.replace("rest => spin(rest)", "other => spin(rest)");
    let out = bean(&["run"], &safe, &["spin(next(zero))"]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
}

#[test]
fn forwarding_callbacks_preserves_guards_and_shadowed_inputs() {
    let source = with_charge("  fn send(payment: fn(Int) -> Int, total: Int) -> Int
    let amount = total - 1
    if amount > 0 then payment(amount) else 0
  fn route(payment: fn(Int) -> Int, total: Int) -> Int
    let alias = payment
    send(alias, total)
  fn pay(total: Int) -> Int
    let amount = 0
    route(amount => charge(amount), total)");
    let out = bean(&["verdict"], &source, &[]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let out = bean(&["verdict"], &source.replace("if amount > 0", "if amount >= 0"), &[]);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && err.contains("counterexample: total = 1"), "{err}");
}

#[test]
fn function_witnesses_must_accept_the_input_in_the_claim() {
    let source = include_str!("../examples/callbacks.bean");
    let invalid = source.replace("amount is at least 1", "amount is at least 0");
    let out = bean(&["verdict"], &invalid, &[]);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && err.contains("payment_keeps_the_amount"), "{err}");
    assert!(err.contains("counterexample: amount = 0"), "{err}");
}

#[test]
fn unresolved_callbacks_do_not_get_a_successful_verdict() {
    let source = with_charge("  fn choose() -> fn(Int) -> Int
    charge
  fn pay(x: Int) -> Int
    ensures result is x
    let payment = choose()
    payment(x)");
    let out = bean(&["verdict"], &source, &[]);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && err.contains("cannot verify this callback"), "{err}");
}

#[test]
fn recursive_helpers_check_the_next_callback_too() {
    let source = with_charge("  fn visit(f: fn(Int) -> Int, n: Int) -> Int
    decreases n
    if n <= 0 then 0 else f(n) + visit(f, n - 1)
  fn route(payment: fn(Int) -> Int) -> Int
    visit(payment, 2)
  fn pay() -> Int
    route(charge)");
    let valid = bean(&["verdict"], &source, &[]);
    assert!(valid.status.success(), "{}", String::from_utf8_lossy(&valid.stderr));
    let out = bean(&["run"], &source, &["pay()"]);
    assert!(out.status.success() && String::from_utf8_lossy(&out.stdout).starts_with("3 : Int"));
    let invalid = source.replace("n <= 0", "n < 0");
    let out = bean(&["verdict"], &invalid, &[]);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && err.contains("charge") && err.contains("visit.n = 0"), "{err}");
    let replaced = source.replace("visit(f, n - 1)", "visit(charge, n - 1)");
    let out = bean(&["run"], &replaced, &["visit(x => 0, 3)"]);
    assert!(out.status.success() && out.stdout.starts_with(b"3 : Int"), "{out:?}");
    let out = bean(&["verdict"], &replaced.replace("n <= 0", "n < 0"), &[]);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && err.contains("visit_calls_charge") && err.contains("n = 0"), "{err}");
}

#[test]
fn recursive_enums_can_return_themselves_but_cannot_consume_themselves() {
    let source = "program Steps
  enum Step
    done
    more(next: fn(Int) -> Step)
  law identity
    for any step: Step
    then step is step";
    let out = bean(&["verdict"], source, &[]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    for field in [
        "fn(Step) -> Int)",
        "fn(fn(Step) -> Int) -> Int)",
        "Handler<Step>)\n  enum Handler<T>\n    handle(run: fn(T) -> Int)",
        "Task)\n  enum Task\n    run(callback: fn(Step) -> Int)",
    ] {
        let invalid = source.replace("fn(Int) -> Step)", field);
        let out = bean(&["verdict"], &invalid, &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(out.stdout.is_empty() && !out.status.success(), "{field}");
        assert!(err.contains("callback input") && err.contains("Step"), "{err}");
    }
}

#[test]
fn updating_orders_keeps_the_count_for_any_item_type() {
    let source = include_str!("../examples/orders.bean");
    let out = bean(&["verdict"], source, &[]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let out = bean(&["run"], source, &[
        "count(update(x => x > 0, item(1, item(-1, empty))))",
        "--verify-parallel",
    ]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert!(String::from_utf8_lossy(&out.stdout).starts_with("2 : Int"));

    let dropped = source.replace("item(change(value), update(change, rest))", "update(change, rest)");
    for cmd in [&["verdict"][..], &["emit", "lean"], &["emit", "rocq"]] {
        let out = bean(cmd, &dropped, &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(out.stdout.is_empty() && !out.status.success(), "{cmd:?}");
        assert!(err.contains("updates_keep_the_order_count") && err.contains("item"), "{err}");
    }
}

#[test]
fn measured_and_mutual_calls_are_checked_before_export() {
    let source = include_str!("../examples/recursion.bean");
    let out = bean(&["verdict"], source, &[]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    for (from, to, reason) in [
        ("odd(previous)", "odd(n)", "termination"),
        ("total(n - 1)", "total(n + 1)", "decreases"),
        ("total(3) is 6", "total(3) is 5", "sum_of_first_three"),
        ("(6, 4) is 2", "(6, 4) is 3", "six_and_four_share_two"),
    ] {
        for cmd in [&["verdict"][..], &["emit", "lean"], &["emit", "rocq"]] {
            let out = bean(cmd, &source.replace(from, to), &[]);
            let err = String::from_utf8_lossy(&out.stderr);
            assert!(out.stdout.is_empty() && !out.status.success(), "{cmd:?}");
            assert!(err.contains(reason), "{err}");
        }
    }
}

#[test]
fn proof_export_rejects_parallel_unfold_without_partial_output() {
    let unfold = "program Tree
  enum Tree
    leaf(value: Int)
    node(left: Tree, right: Tree)
  fn double(n: Int) -> Int
    n + n
  parallel fn build(depth: Int) -> Tree
    if depth <= 0
      leaf(0)
    else
      node(build(depth - 1), build(depth - 1))
  law twice
    for any n: Int
    then double(n) is 2 * n";
    for target in ["lean", "rocq"] {
        let out = bean(&["emit", target], unfold, &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(out.stdout.is_empty() && !out.status.success(), "{target}");
        assert!(err.contains("parallel unfold"), "{err}");
    }
}

#[test]
fn parallel_recursion_must_forward_the_original_argument() {
    let source = include_str!("reference/Forward.bean");
    let out = bean(&["run"], source, &["after_last(item(1, empty), 7)"]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert!(String::from_utf8_lossy(&out.stdout).starts_with("7 : Int"));
    for branch in [
        "item(fallback, rest) => after_last(rest, fallback)",
        "item(value, rest) =>\n        let fallback = value\n        after_last(rest, fallback)",
    ] {
        let invalid = source.replace("item(_, rest) => after_last(rest, fallback)", branch);
        let out = bean(&["verdict"], &invalid, &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(out.stdout.is_empty() && !out.status.success(), "{branch}");
        assert!(err.contains("fallback") && err.contains("forwarded unchanged"), "{err}");
    }
}

#[test]
fn a_field_name_cannot_make_an_arbitrary_integer_equal_to_the_field() {
    let source = "program Boxes
  enum Box
    box(p_value: Int)
  fn read(b: Box) -> Int
    match b
      box(x) => x
  law false_equality
    for any b: Box
    for any value_1: Int
    then read(b) is value_1
    prove by checking every case of b";
    for cmd in [&["verdict"][..], &["check"], &["emit", "lean"], &["emit", "rocq"]] {
        let out = bean(cmd, source, &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(out.stdout.is_empty() && !out.status.success(), "{cmd:?}");
        assert!(err.contains("counterexample: b = box(0), value_1 = 1"), "{err}");
    }
}

#[test]
fn every_worker_keeps_its_identity_across_a_temporal_formula() {
    let source = include_str!("../examples/team_progress.bean");
    let plain = source.replace("symmetric group", "group");
    for model in [source, &plain] {
        let out = bean(&["check"], model, &[]);
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        assert!(String::from_utf8_lossy(&out.stdout).contains("8 reachable states"));
        let unfair = model.replace("    must run eventually\n", "");
        let out = bean(&["check"], &unfair, &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(err.contains("fair cycle") && err.contains("stutter"), "{err}");
    }
    let limited = bean(&["check"], source, &["--max-states", "4"]);
    assert!(!limited.status.success());
}

#[test]
fn temporal_tests_compare_the_same_edge_and_include_stutters() {
    let model = "model Toggle
  value starts at 0
  fair action flip
    set value to 1 - value
  on every run ";
    for (claim, holds) in [
        ("always eventually step (next value is greater than value)", true),
        ("always step (next value is not value)", false),
        ("always (step (next value is 1) implies next value is 1)", true),
        ("eventually (step (next value is 1) and step (next value is 0))", false),
        ("not (eventually (step (next value is 1) and step (next value is 0)))", true),
        ("value is 0 unless value is 2", false),
        ("value is 0 unless value is 1", true),
        ("value is 1 releases value is 0", false),
        ("value is 0 releases value is 0", true),
        ("not (value is 0 unless value is 1)", false),
    ] {
        let out = bean(&["check"], &format!("{model}{claim}"), &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.success(), holds, "{claim}: {err}");
        if !holds { assert!(err.contains("fair cycle"), "{err}"); }
        let bounded = model.replace("  on every run", "  always value is 0 or value is 1\n  on every run");
        let proof = bean(&["prove"], &format!("{bounded}{claim}"), &[]);
        assert_eq!(proof.status.success(), holds, "{claim}: {}", String::from_utf8_lossy(&proof.stderr));
    }
    let stay = "model Wait
  value starts at 0
  rule wait
    set value to 0
  on every run value is 0 ";
    let weak = bean(&["check"], &format!("{stay}unless value is 1"), &[]);
    assert!(weak.status.success(), "{}", String::from_utf8_lossy(&weak.stderr));
    let strong = bean(&["check"], &format!("{stay}until value is 1"), &[]);
    assert!(!strong.status.success());
}

#[test]
fn temporal_members_can_finish_at_different_times() {
    let model = "model Rotation
  group workers (1..2)
    active = 0
  fair action toggle for w in workers
    then w.active = 1 - w.active
  on every run ";
    for (claim, holds) in [
        ("every w in workers: always eventually w.active is 1", true),
        ("some w in workers: eventually always w.active is 1", false),
        ("always eventually (every w in workers: w.active is 1)", false),
        ("every w in workers where w.active is 0: eventually w.active is 1", true),
        ("every w in workers: some w in workers: always w.active is 1", false),
    ] {
        let out = bean(&["check"], &format!("{model}{claim}"), &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.success(), holds, "{claim}: {err}");
        if !holds { assert!(err.contains("fair cycle") || err.contains("shadows"), "{err}"); }
    }
}

#[test]
fn bean_checks_theories_populations_and_exports_with_an_empty_path() {
    for source in [
        include_str!("../examples/typed_proofs.bean"),
        include_str!("../examples/first_item.bean"),
        include_str!("../examples/dependent_orders.bean"),
        include_str!("../examples/infinite_progress.bean"),
        include_str!("../examples/readers_writers.bean"),
        include_str!("../examples/drain_jobs.bean"),
        include_str!("../examples/token_handoff.bean"),
    ] {
        let out = bean(&["verdict"], source, &["--show-proof"]);
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        assert!(String::from_utf8_lossy(&out.stdout).contains("Bean verified"));
        let out = bean(&["emit", "lean"], source, &[]);
        assert!(out.status.success() && String::from_utf8_lossy(&out.stdout).contains("#print axioms"));
    }
    let program = include_str!("../examples/recursion.bean");
    for target in ["lean", "rocq"] {
        let out = bean(&["emit", target], program, &[]);
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let code = String::from_utf8_lossy(&out.stdout);
        assert!(code.contains("f_odd") && code.contains("f_total"));
    }
    for target in ["rust", "go", "typescript"] {
        let out = bean(&["emit", target], include_str!("../examples/readers_writers.bean"), &[]);
        assert!(out.status.success() && !out.stdout.is_empty());
    }
}

#[test]
fn theory_queries_check_the_index_and_reduce_the_value_locally() {
    let source = include_str!("../examples/first_item.bean");
    let term = "first Nat 0 (Pack.add 0 42 Pack.empty)";
    for (command, result) in [("type", format!("{term} : Nat")), ("run", "42".to_string())] {
        let out = bean(&[command], source, &[term]);
        assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), result);
        let bad = bean(&[command], source, &["first Nat 0 Pack.empty"]);
        assert!(!bad.status.success() && bad.stdout.is_empty());
        assert!(String::from_utf8_lossy(&bad.stderr).contains("type mismatch"));
    }
    let orders = include_str!("../examples/dependent_orders.bean");
    let out = bean(&["type"], orders, &["fun n: Nat => Fin.last n"]);
    assert!(String::from_utf8_lossy(&out.stdout).contains("(n : Nat) → Fin (n + 1)"));
}

#[test]
fn native_theories_reject_false_laws_even_when_exporting_or_running() {
    let pack = include_str!("../examples/first_item.bean");
    let typed = include_str!("../examples/typed_proofs.bean");
    let orders = include_str!("../examples/dependent_orders.bean");
    let stream = include_str!("../examples/infinite_progress.bean");
    for (source, reason) in [
        (pack.replace("count T size rest", "count T n items"), "direct child"),
        (pack.replace("      Pack.empty => 0", ""), "Missing cases"),
        (pack.replace(" is n\n    induct", " is n + 1\n    induct"), "could not prove"),
        (typed.replace("Paired 4", "Paired 3"), "type mismatch"),
        (typed.replace("at least start", "at most start"), "arithmetic could not prove"),
        (orders.replace("pack key with lookup key", "pack key with key"), "Value key"),
        (orders.replace("choose limit", "choose count"), "type mismatch"),
        (stream.replace("greater than count", "at least count"), "arithmetic could not prove"),
        (stream.replace("choose start + target", "choose start"), "arithmetic could not prove"),
    ] {
        for cmd in [&["verdict"][..], &["emit", "lean"], &["run"]] {
            let args = if cmd == ["run"] { &["42"][..] } else { &[] };
            let out = bean(cmd, &source, args);
            let error = String::from_utf8_lossy(&out.stderr);
            assert!(!out.status.success() && out.stdout.is_empty(), "{cmd:?}: {source}");
            assert!(error.contains(reason), "expected {reason}, got {error}");
        }
    }
}

#[test]
fn proof_binders_cannot_capture_arguments_or_generalize_a_local_premise() {
    let wrong = "theory Capture
  function keep
    takes x: Nat
    returns Nat -> Nat
    fun y: Nat => x
  law keep_outer
    for any y: Nat
    then keep y 0 is 0
    by definition";
    let out = bean(&["verdict"], wrong, &[]);
    assert!(String::from_utf8_lossy(&out.stderr).contains("could not prove"));
    let right = wrong.replace("keep y 0 is 0", "keep y 0 is y");
    let out = bean(&["verdict"], &right, &[]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let captured = "theory Wrong induction
  law zero
    for any n: Nat
    given small: n is 0
    then n is 0
    induct on n
    case zero
      by definition
    case succ k previous
      use small";
    let out = bean(&["verdict"], captured, &[]);
    assert!(String::from_utf8_lossy(&out.stderr).contains("dependent hypotheses"));
}

#[test]
fn universe_levels_are_rigid_in_laws_and_inferred_at_each_call() {
    let source = include_str!("../examples/universes.bean");
    let out = bean(&["verdict"], source, &[]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    for (term, expected) in [
        ("Type", "Type 1"),
        ("Type (u + 1)", "Type (u + 2)"),
        ("Type (max u (u + 1))", "Type (u + 2)"),
        ("keep Nat 5", "Nat"),
        ("keep Type Nat", "Type"),
        ("keep (Type 1) Type", "Type 1"),
        ("fun A: Type u => fun B: Type v => A -> B",
         "(A : Type u) → (B : Type v) → Type (max u v)"),
    ] {
        let out = bean(&["type"], source, &[term]);
        assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), format!("{term} : {expected}"),
                   "{}", String::from_utf8_lossy(&out.stderr));
    }
    let pack = include_str!("../examples/first_item.bean");
    let out = bean(&["type"], pack, &["Pack Type 2"]);
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "Pack Type 2 : Type 1");
    let out = bean(&["run"], pack, &["first Type 0 (Pack.add 0 Nat Pack.empty)"]);
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "Nat");
}

#[test]
fn a_proof_cannot_merge_universes_or_lower_a_constructor_field() {
    for claim in ["Type u is Type v", "Type u is Type", "Type u is Type (u + 1)"] {
        let source = format!("theory Levels
  universe u
  universe v
  law collapse
    then {claim}
    by definition");
        for cmd in [&["verdict"][..], &["emit", "lean"]] {
            let out = bean(cmd, &source, &[]);
            assert!(!out.status.success() && out.stdout.is_empty());
            assert!(String::from_utf8_lossy(&out.stderr).contains("type mismatch"));
        }
    }
    let pack = include_str!("../examples/first_item.bean")
        .replace("Nat -> Type u", "Nat -> Type");
    let out = bean(&["verdict"], &pack, &[]);
    assert!(String::from_utf8_lossy(&out.stderr).contains("field exceeds family universe"));
    let source = include_str!("../examples/universes.bean");
    for term in ["Type undeclared", "Type (u - 1)", "keep Type Type", "Type 18446744073709551615"] {
        let out = bean(&["type"], source, &[term]);
        assert!(!out.status.success() && out.stdout.is_empty(), "{term}");
    }
}

#[test]
fn equality_solves_parcel_laws_and_checks_a_shared_label() {
    let source = include_str!("../examples/parcel_tracking.bean");
    let out = bean(&["verdict"], source, &["--offline", "--all"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(String::from_utf8_lossy(&out.stdout).contains("5 verified, 0 unverified, 0 disproved"));
    let helper = source.replace("    solve", "    ask matching_labels_helper");
    let saved = bean(&["emit", "bean"], &helper, &["--offline"]);
    assert!(
        saved.status.success(),
        "{}",
        String::from_utf8_lossy(&saved.stderr)
    );
    let proof = String::from_utf8(saved.stdout).unwrap();
    assert!(!proof.contains("ask "));
    assert!(bean(&["verdict"], &proof, &["--offline"]).status.success());

    let broken = source
        .replace(
            "given different: label first is not label second",
            "given matching: label first is label second",
        )
        .replace("then first is not second", "then first is second")
        .replace(
            "given same: first is second",
            "given same: first is not second",
        );
    let out = bean(&["verdict"], &broken, &["--all"]);
    assert_eq!(out.status.code(), Some(3));
    let report = String::from_utf8_lossy(&out.stderr);
    assert!(
        report.contains("3 verified, 0 unverified, 2 disproved"),
        "{report}"
    );
    assert!(report.contains("label(0) = 0, label(1) = 0"), "{report}");
    assert!(
        report.contains("tracked(0) = True, tracked(1) = False")
            || report.contains("tracked(0) = False, tracked(1) = True"),
        "{report}"
    );
    for target in ["bean", "lean", "rocq"] {
        let out = bean(&["emit", target], &broken, &[]);
        assert!(!out.status.success() && out.stdout.is_empty());
    }
}

#[test]
fn a_table_cannot_refute_a_higher_order_claim_or_a_failed_proof_branch() {
    let source = "theory Unsupported
  law hidden
    for any lookup: (Nat -> Nat) -> Nat
    for any f: Nat -> Nat
    then lookup f is 0
    solve
  law wrong_side
    for any Item: Type
    for any code: Item -> Nat
    for any first: Item
    for any second: Item
    then code first is code second or True
    left
    solve";
    let out = bean(&["verdict"], source, &["--all"]);
    assert_eq!(out.status.code(), Some(2));
    let report = String::from_utf8_lossy(&out.stderr);
    assert!(
        report.contains("0 verified, 2 unverified, 0 disproved"),
        "{report}"
    );
    assert!(!report.contains("counterexample:"));
}

#[test]
fn equality_agrees_with_all_tables_on_four_observed_values() {
    // Every assignment to x, y, f(x), f(y) uses at most four distinct values.
    let mut tables = Vec::new();
    for x in 0..4 {
        for y in 0..4 {
            for fx in 0..4 {
                for fy in 0..4 {
                    if x != y || fx == fy {
                        tables.push([x, y, fx, fy]);
                    }
                }
            }
        }
    }
    let terms = ["x", "y", "f x", "f y"];
    let mut comparisons = Vec::new();
    for i in 0..terms.len() {
        for j in 0..i {
            for (op, equal) in [("is", true), ("is not", false)] {
                let text = format!("{} {op} {}", terms[i], terms[j]);
                let truth: Vec<_> = tables.iter().map(|t| (t[i] == t[j]) == equal).collect();
                comparisons.push((text, truth));
            }
        }
    }
    let mut source = String::from("theory All tables\n");
    let mut expected = Vec::new();
    for (premise, given) in &comparisons {
        for (claim, goal) in &comparisons {
            let id = format!("rule_{}", expected.len());
            source.push_str(&format!(
                "  law {id}
    for any A: Type
    for any x: A
    for any y: A
    for any f: A -> A
    given fact: {premise}
    then {claim}
    solve\n"
            ));
            let valid = given.iter().zip(goal).all(|(&p, &q)| !p || q);
            let status = if valid { "verified" } else { "disproved" };
            expected.push(format!("{status} {id}"));
        }
    }
    let out = bean(&["verdict"], &source, &["--all", "--offline"]);
    assert_eq!(out.status.code(), Some(3));
    let report = String::from_utf8_lossy(&out.stderr);
    let actual: Vec<_> = report.lines().filter(|s| s.contains(" rule_")).collect();
    assert_eq!(actual, expected);
}

#[test]
fn propositional_proofs_need_both_routes() {
    let source = include_str!("../examples/approval.bean");
    let out = bean(&["verdict"], source, &[]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    for (change, replacement, expected) in [
        ("given guest: invited implies allowed", "given guest: allowed implies invited", "counterexample: paid = False, invited = True, allowed = False"),
        ("use guest invitation", "use ticket invitation", "type mismatch"),
        ("given refused: allowed implies False", "given refused: allowed", "counterexample: paid = True, allowed = True"),
        ("    case inr invitation\n      use guest invitation", "", "unsolved goals"),
    ] {
        let out = bean(&["verdict"], &source.replace(change, replacement), &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && err.contains(expected), "{err}");
    }
}

#[test]
fn shared_universe_constraints_apply_to_earlier_arguments_too() {
    let source = "theory Linked Levels
  universe u
  function constrained
    takes A: Type (u + 1)
    takes B: Type u
    takes a: A
    returns A
    a";
    let out = bean(&["type"], source, &["constrained Type Nat Nat"]);
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "constrained Type Nat Nat : Type");
    let wrong = "fun A: Type (u + 1) => fun a: A => constrained A Nat a";
    let out = bean(&["type"], source, &[wrong]);
    assert!(String::from_utf8_lossy(&out.stderr).contains("type mismatch"));
}

#[test]
fn each_queue_index_follows_the_matching_constructor() {
    let source = include_str!("../examples/review_queue.bean");
    let out = bean(&["verdict"], source, &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let out = bean(&["run"], source, &["swap Nat Nat 1 1 example_queue"]);
    assert_eq!(
        String::from_utf8_lossy(&out.stdout).trim(),
        "Review.add 0 1 42 (Review.flag 0 0 7 Review.empty)"
    );
    for (from, to, reason) in [
        (
            "Review.flag n m order",
            "Review.flag m n order",
            "type mismatch",
        ),
        ("Review Nat Nat 1 1", "Review Nat Nat 1 2", "type mismatch"),
        (
            "      Review.flag m n issue rest => Review.add n m issue (swap Order Issue m n rest)",
            "",
            "Missing cases: Review.flag",
        ),
        (
            "then workload Nat Nat 1 1 example_queue is 2",
            "then workload Nat Nat 1 1 example_queue is 1",
            "could not prove",
        ),
        (
            "(rest : Review Order Issue m n)",
            "(rest : Review Issue Order m n)",
            "direct children",
        ),
    ] {
        let out = bean(&["verdict"], &source.replace(from, to), &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success() && out.stdout.is_empty() && err.contains(reason),
            "{from}: {err}"
        );
    }
    let out = bean(&["type"], source, &["swap Nat Nat 1 2 example_queue"]);
    assert!(String::from_utf8_lossy(&out.stderr).contains("type mismatch"));
}

#[test]
fn families_can_have_type_parameters_without_indices() {
    let source = "theory Labels
  data Label (A : Type) (B : Type) : Type
    attach (left : A) (right : B) : Label A B
  function key
    takes A: Type
    takes B: Type
    takes item: Label A B
    returns A
    match item
      Label.attach a b => a
  law keep_key
    for any a: Nat
    then key Nat Nat (Label.attach a 0) is a
    by definition";
    let out = bean(&["type"], source, &["Label.attach 42 3"]);
    assert_eq!(
        String::from_utf8_lossy(&out.stdout).trim(),
        "Label.attach 42 3 : Label Nat Nat"
    );
}

#[test]
fn coinduction_checks_the_guard_successor_and_start() {
    let source = include_str!("../examples/paired_counters.bean");
    let out = bean(&["verdict", "--show-proof"], source, &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let proof = String::from_utf8_lossy(&out.stdout);
    assert!(proof.contains("sent = saved ∧ sent + 1 = saved + 1"));
    assert!(proof.contains("previous : (same : n = saved) → n = 0"));
    for (from, to, reason) in [
        ("saved + 1", "saved + 2", "arithmetic could not prove"),
        (
            "then InSync start start",
            "then InSync start (start + 1)",
            "could not prove",
        ),
        ("same : sent is saved", "same : sent is 0", "type mismatch"),
        (
            "keeping sent saved",
            "keeping sent",
            "expected 2 state variables",
        ),
        ("keeping sent saved", "keeping sent sent", "already in use"),
        (
            "sent is saved) (later",
            "sent is saved) (again : same is same) (later",
            "Unknown identifier 'same'",
        ),
        (
            "generalize same",
            "generalize missing",
            "unknown local name",
        ),
        ("    generalize same", "", "generalize dependent hypotheses"),
    ] {
        for cmd in [&["verdict"][..], &["emit", "lean"]] {
            let out = bean(cmd, &source.replace(from, to), &[]);
            let err = String::from_utf8_lossy(&out.stderr);
            assert!(
                !out.status.success() && out.stdout.is_empty() && err.contains(reason),
                "{from}: {err}"
            );
        }
    }
}

#[test]
fn every_possible_successor_must_preserve_the_invariant() {
    let source = "theory Choices
  coinductive CanAdvance : Nat -> Nat -> Prop
    step (x : Nat) (y : Nat) (one : CanAdvance (x + 1) (y + 1)) (two : CanAdvance (x + 2) (y + 2)) : CanAdvance x y
  law keep_both_choices
    then CanAdvance 0 1
    coinduct with CanAdvance keeping y x where x is y + 1
    introduce a b next
    both
    arithmetic
    arithmetic
    by definition";
    let out = bean(&["verdict"], source, &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let out = bean(&["verdict"], &source.replace("(y + 2)", "(y + 3)"), &[]);
    assert!(String::from_utf8_lossy(&out.stderr).contains("arithmetic could not prove"));
}

#[test]
fn generalize_moves_all_dependent_locals_in_order() {
    let source = "theory Keep Dependencies
  law keep_all
    for any A: Type
    for any a: A
    given equal: a is a
    then a is a
    generalize A
    introduce B b identity
    use identity";
    let out = bean(&["verdict"], source, &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let specialized = "theory Reorder
  law keep_the_specialized_fact
    given original: for every k: Nat, k is k
    for any n: Nat
    then n is n
    specialize original n
    generalize n
    introduce m proof
    use proof";
    let out = bean(&["verdict"], specialized, &[]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
}

#[test]
fn gpu_backend_selection_is_checked_before_loading_a_driver() {
    let source = include_str!("../examples/batch.bean");
    for (cmd, flags, expected) in [
        (
            "gpu",
            &["map", "double", "--backend", "other"][..],
            "unknown GPU backend",
        ),
        ("gpu", &["map", "double", "--backend"], "--backend needs"),
        (
            "gpu",
            &["map", "double", "--backend", "egl", "--backend", "opencl"],
            "only once",
        ),
        ("verdict", &["--backend", "opencl"], "only to bean gpu"),
        (
            "gpu",
            &["map", "product", "--backend", "opencl"],
            "1 Int inputs",
        ),
    ] {
        let out = bean(&[cmd], source, flags);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success() && out.stdout.is_empty() && err.contains(expected),
            "{flags:?}: {err}"
        );
    }
}

#[test]
fn the_key_determines_the_value_type_in_functions_and_proofs() {
    let source = include_str!("../examples/keyed_records.bean");
    let out = bean(&["verdict"], source, &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let read = "read_record Nat (fun k: Nat => Fin (k + 1)) 3 (Record.save 3 (Fin.last 3))";
    let out = bean(&["run"], source, &[read]);
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "Fin.last 3");
    for wrong in [
        read.replace("Fin.last 3", "Fin.last 4"),
        read.replace("Record.save 3", "Record.save 4"),
    ] {
        let out = bean(&["run"], source, &[&wrong]);
        assert!(!out.status.success() && out.stdout.is_empty());
        assert!(String::from_utf8_lossy(&out.stderr).contains("type mismatch"));
    }
    for (from, to) in [
        ("=> value", "=> stored"),
        ("pack key with lookup key", "pack key with key"),
        (
            "choose Record.save stored item",
            "choose Record.save stored stored",
        ),
        ("fun key: Key =>", "fun key: Nat =>"),
    ] {
        let out = bean(&["emit", "lean"], &source.replace(from, to), &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success() && out.stdout.is_empty() && err.contains("type mismatch"),
            "{from}: {err}"
        );
    }
}

#[test]
fn coinduction_accepts_enum_states_but_checks_the_start() {
    let source = "theory Status
  data State : Type
    active : State
    offline : State
  coinductive Ready : State -> Prop
    keep (s : State) (running : s is State.active) (later : Ready s) : Ready s
  law ready_stays_ready
    then Ready State.active
    coinduct with Ready keeping now where now is State.active
    introduce now good
    both
    use good
    use good
    by definition";
    let out = bean(&["verdict"], source, &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let out = bean(
        &["verdict"],
        &source.replace("then Ready State.active", "then Ready State.offline"),
        &[],
    );
    assert!(String::from_utf8_lossy(&out.stderr).contains("could not prove"));
}

#[test]
fn proof_steps_check_the_inferred_arguments_and_all_subgoals() {
    let source = include_str!("../examples/proof_steps.bean");
    let out = bean(&["verdict", "--show-proof"], source, &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(String::from_utf8_lossy(&out.stdout).contains("⊢ received message"));
    for (from, to, reason) in [
        (
            "count + 1 is at most limit\n    suffices",
            "count + 2 is at most limit\n    suffices",
            "could not prove",
        ),
        (
            "        arithmetic\n    arithmetic",
            "        arithmetic\n    use enough",
            "Unknown identifier 'enough'",
        ),
        ("apply storage", "apply delivery", "result does not match"),
        (
            "    then label original is label backup",
            "    for any other: Nat -> Nat\n    then label original is other backup",
            "type mismatch",
        ),
        ("use dispatched", "", "unsolved goals"),
        (
            "substitute first",
            "substitute value",
            "no non-circular equality",
        ),
        ("clear receipt", "clear received", "still in use"),
        ("transitivity copy", "transitivity label", "type mismatch"),
        ("use backed_up", "", "unsolved goals"),
        ("    use receipt", "", "unsolved goals"),
    ] {
        let out = bean(&["verdict"], &source.replace(from, to), &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success() && out.stdout.is_empty() && err.contains(reason),
            "{from}: {err}"
        );
    }
    let repeated = "theory Repeated
  law different
    given equal: for every n: Nat, n is n
    then 0 is 1
    apply equal";
    let out = bean(&["verdict"], repeated, &[]);
    assert!(String::from_utf8_lossy(&out.stderr).contains("result does not match"));
}

#[test]
fn delivery_needs_both_assumptions_over_infinite_sequences() {
    let source = include_str!("../examples/delivery_signals.bean");
    for command in ["check", "prove", "verdict"] {
        let out = bean(&[command], source, &["--show-proof"]);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(String::from_utf8_lossy(&out.stdout).contains("proved always eventually requested"));
    }
    for rule in [
        "assume always (requested implies eventually sent)",
        "assume always (sent implies eventually received)",
    ] {
        let out = bean(&["verdict"], &source.replace(rule, ""), &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && out.stdout.is_empty());
        assert!(
            err.contains("requested = true") && err.contains("repeat from time"),
            "{err}"
        );
    }
    let out = bean(&["prove"], source, &["--max-states", "1"]);
    assert!(!out.status.success() && String::from_utf8_lossy(&out.stderr).contains("inconclusive"));
    let out = bean(&["emit", "lean"], source, &[]);
    assert!(!out.status.success() && out.stdout.is_empty());
}

#[test]
fn temporal_checks_distinguish_recurrence_persistence_and_vacuity() {
    let source = "temporal Logic
  signal p
  signal q
  prove (p until q) implies eventually q
  prove (p releases q) implies q
  prove (p unless q) implies (always p or eventually q)
  prove always (p implies next p) implies (p implies always p)
  prove eventually always p implies always eventually p
  prove not (p until q) implies (not p releases not q)
  prove always (p or not p)
  prove next (p and q) implies (next p and next q)
  prove always true and not eventually false";
    let out = bean(&["verdict"], source, &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    for (body, reason) in [
        (
            "assume always p\n  assume eventually not p\n  prove p",
            "inconsistent assumptions",
        ),
        ("prove p unless missing", "unknown signal 'missing'"),
        ("prove p\n  assume p", "before the first claim"),
        ("signal p", "duplicate or reserved"),
        ("assume always p", "add a 'prove'"),
        (
            "prove (p unless q) implies eventually q",
            "repeat from time",
        ),
    ] {
        let out = bean(
            &["verdict"],
            &format!("temporal Test\n  signal p\n  signal q\n  {body}"),
            &[],
        );
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success() && out.stdout.is_empty() && err.contains(reason),
            "{err}"
        );
    }
    let out = bean(&["verdict"], "temporal Recurrence\n  signal p\n  assume always eventually p\n  prove eventually always p", &[]);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(
        err.contains("p = true") && err.contains("p = false") && err.contains("repeat from time"),
        "{err}"
    );
}

#[test]
fn symbolic_progress_uses_an_ordered_rank_and_checks_every_fairness_assumption() {
    let source = include_str!("../examples/finish_batch.bean");
    let out = bean(&["prove"], source, &["--show-proof"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let proof = String::from_utf8_lossy(&out.stdout);
    assert!(
        proof.contains("decreasing rank (waiting, running)"),
        "{proof}"
    );
    for rule in ["start job", "finish job"] {
        let unfair = source.replace(
            &format!("rule {rule}\n    must run eventually"),
            &format!("rule {rule}"),
        );
        let concrete = bean(&["check"], &unfair, &["--param", "size=3"]);
        assert!(!concrete.status.success());
        for command in [&["prove"][..], &["emit", "typescript"]] {
            let out = bean(command, &unfair, &[]);
            assert!(!out.status.success() && out.stdout.is_empty());
            assert!(String::from_utf8_lossy(&out.stderr).contains("stutter forever"));
        }
    }
    let refill = source.replacen(
        "  always waiting",
        "  rule reopen
    when finished is greater than 0
    decrease finished by 1
    increase waiting by 1

  always waiting",
        1,
    );
    for (model, expected) in [
        (refill.clone(), "parameters: size = 1"),
        (
            refill.replace("eventually always", "eventually"),
            "parameters: size = 2",
        ),
    ] {
        let out = bean(&["prove"], &model, &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && err.contains(expected), "{err}");
        assert!(err.contains("repeat steps 1 through 3 forever"));
        let finite = bean(&["check"], &model, &["--param", "size=2"]);
        assert!(String::from_utf8_lossy(&finite.stderr).contains("fair cycle"));
    }
}

#[test]
fn symbolic_rank_proves_an_infinite_counter_crosses_every_threshold() {
    let source = include_str!("../examples/count_forever.bean");
    let out = bean(&["prove"], source, &["--show-proof"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(String::from_utf8_lossy(&out.stdout).contains("goal - total"));
    for property in [
        "always eventually total is at least goal",
        "whenever total is 0, eventually total is at least goal",
        "on every run\n    always (total is 0 implies eventually total is at least goal)",
        "on every run\n    eventually always total is at least goal",
    ] {
        let changed = source.replace("eventually always total is at least goal", property);
        let out = bean(&["prove"], &changed, &[]);
        assert!(
            out.status.success(),
            "{property}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    for broken in [
        source.replace("increase", "decrease"),
        source.replace("by 1", "by 0"),
        source.replace("    must run eventually\n", ""),
    ] {
        assert!(!bean(&["prove"], &broken, &[]).status.success());
    }
}

#[test]
fn intermittently_enabled_progress_needs_strong_fairness() {
    let weak = "model Switch
  turn starts at 0
  done starts at 0
  rule switch
    set turn to 1 - turn
  fair rule left
    when turn is 0
    set done to 1
  fair rule right
    when turn is 1
    set done to 1
  always turn is 0 or turn is 1
  eventually done is 1";
    let strong = weak.replace("fair rule", "strongly fair rule");
    let lost = "model Pending
  pending starts at 1
  done starts at 0
  rule forget
    set pending to 0
  fair rule finish
    when pending is 1
    set done to 1
  whenever pending is 1, eventually done is 1";
    for cmd in ["check", "prove"] {
        assert!(!bean(&[cmd], weak, &[]).status.success());
        assert!(!bean(&[cmd], lost, &[]).status.success());
        let out = bean(&[cmd], &strong, &[]);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

#[test]
fn inferred_dependent_arguments_are_checked_before_reduction() {
    let source = include_str!("../examples/inferred_calls.bean");
    for (cmd, term, result) in [
        (
            "type",
            "read_entry example_entry",
            "read_entry example_entry : Fin 4",
        ),
        ("run", "read_entry example_entry", "Fin.last 3"),
        ("run", "keep (keep Type)", "Type"),
        ("run", "keep (twice (fun n => n + 1) 40)", "42"),
        ("type", "keep_item 4", "keep_item 4 : 4 = 4"),
        (
            "type",
            "sample (fun n: Nat => Fin.last n) 3",
            "sample (fun n: Nat => Fin.last n) 3 : Fin 4",
        ),
        ("run", "twice (fun x => x + 1) 40", "42"),
    ] {
        let out = bean(&[cmd], source, &[term]);
        assert_eq!(
            String::from_utf8_lossy(&out.stdout).trim(),
            result,
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    for term in [
        "read_entry 3",
        "twice (fun x => Nat) 0",
        "sample (fun n: Nat => Fin.last n) Nat",
        "sample (fun n: Nat => Fin.last n) 3 is Fin.last 4",
        "fun n => n",
        "read_entry (Entry.store 4 (Fin.last 3))",
    ] {
        let out = bean(&["type"], source, &[term]);
        assert!(!out.status.success() && out.stdout.is_empty(), "{term}");
    }
    let broken = source.replace("Entry.store 3 (Fin.last 3)", "Entry.store 3 (Fin.last 4)");
    let out = bean(&["emit", "lean"], &broken, &[]);
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("type mismatch"));
}

#[test]
fn recursion_still_has_to_shrink_after_argument_inference() {
    let source = include_str!("../examples/first_item.bean")
        .replace("takes T: Type u", "infer T: Type u")
        .replace("takes n: Nat", "infer n: Nat")
        .replace("count T size rest", "count rest")
        .replace("count T n items", "count items")
        .replace("first T n (Pack.add", "first (Pack.add");
    let source = format!(
        "{source}
  function singleton
    returns Pack Nat 1
    Pack.add 0 42 Pack.empty

  function empty_pack
    returns Pack Nat 0
    Pack.empty"
    );
    let first = bean(&["run"], &source, &["first singleton"]);
    assert_eq!(String::from_utf8_lossy(&first.stdout).trim(), "42");
    let empty = bean(&["type"], &source, &["first empty_pack"]);
    assert!(!empty.status.success());
    assert!(String::from_utf8_lossy(&empty.stderr).contains("cannot infer 'n'"));
    let out = bean(&["run"], &source, &["count (Pack.add 0 42 Pack.empty)"]);
    assert_eq!(
        String::from_utf8_lossy(&out.stdout).trim(),
        "1",
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let out = bean(
        &["verdict"],
        &source.replace("count rest", "count items"),
        &[],
    );
    assert!(String::from_utf8_lossy(&out.stderr).contains("direct child"));
}

#[test]
fn tactics_are_expanded_and_every_attempt_has_to_close_the_original_goal() {
    let source = include_str!("../examples/tactics.bean");
    let out = bean(&["verdict", "--show-proof"], source, &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let trace = String::from_utf8_lossy(&out.stdout);
    assert!(trace.contains("⊢ invited") && !trace.contains("⊢ paid\n  paid : Prop\n  invited"));
    let out = bean(&["emit", "lean"], source, &[]);
    let lean = String::from_utf8_lossy(&out.stdout);
    assert!(lean.contains("apply deliver_to_inbox") && !lean.contains("$second"));
    for (old, new, expected) in [
        ("using deliver payment", "using deliver", "needs 1 names"),
        (
            "using deliver payment",
            "using deliver $payment",
            "expected a name",
        ),
        ("use $evidence", "use $typo", "unknown tactic parameter"),
        ("        left", "        use sorry", "not allowed"),
        ("        left", "        misspelled", "unknown proof step"),
        (
            "apply $second",
            "using follow first second evidence",
            "unknown tactic",
        ),
        (
            "using follow review transfer request",
            "using follow transfer review request",
            "result does not match",
        ),
        (
            "given invitation: invited",
            "given invitation: False implies invited",
            "no attempt closed",
        ),
        ("        assumption", "", "no attempt closed"),
        ("then paid or invited", "then False", "no attempt closed"),
    ] {
        let out = bean(&["verdict"], &source.replace(old, new), &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success() && err.contains(expected) && out.stdout.is_empty(),
            "{old}: {err}"
        );
    }
}

#[test]
fn symbolic_temporal_search_keeps_stutters_initial_choices_and_edge_tests() {
    let source = include_str!("../examples/clock.bean");
    let proof = bean(&["prove"], source, &["--show-proof"]);
    assert!(
        proof.status.success(),
        "{}",
        String::from_utf8_lossy(&proof.stderr)
    );
    let out = String::from_utf8_lossy(&proof.stdout);
    assert_eq!(out.matches("no violating fair cycle").count(), 3, "{out}");
    for (broken, evidence) in [
        (
            source.replace("    must run eventually\n", ""),
            "stutter ->",
        ),
        (
            source.replace(
                "next ticks is greater than ticks",
                "next ticks is less than ticks",
            ),
            "change per repetition: ticks = 2",
        ),
        (
            format!("{source}\n  on every run always step (next ticks is greater than ticks)"),
            "stutter ->",
        ),
        (format!("{source}\n  on every run ticks is 0"), "start = 1"),
        (
            format!("{source}\n  on every run ticks is greater than 0"),
            "start = 0",
        ),
    ] {
        let proof = bean(&["prove"], &broken, &[]);
        let err = String::from_utf8_lossy(&proof.stderr);
        assert!(
            !proof.status.success()
                && err.contains("disproved by a repeating fair run")
                && err.contains(evidence),
            "{err}"
        );
    }
    let limited = bean(&["prove"], source, &["--max-states", "1"]);
    assert!(!limited.status.success());
    assert!(String::from_utf8_lossy(&limited.stderr).contains("--max-states"));
}

#[test]
fn higher_order_inference_tracks_permutations_and_rejects_scope_escape() {
    let source = include_str!("../examples/dependent_table.bean");
    let out = bean(
        &["type"],
        source,
        &["read_cell (fun a => fun b => Fin.last (a + 2 * b)) 2 4"],
    );
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(String::from_utf8_lossy(&out.stdout).ends_with(" : Fin 11\n"));
    let later = bean(&["run"], source, &["read_at (fun k => Fin.last (k + 1)) 3"]);
    assert_eq!(String::from_utf8_lossy(&later.stdout).trim(), "Fin.last 4");
    let wrong = source.replace("Cell column row", "Cell row column");
    let result = bean(&["emit", "lean"], &wrong, &[]);
    assert!(!result.status.success() && result.stdout.is_empty());

    let scoped = "theory Scope
  function select_one
    infer Family: Nat -> Type
    takes lookup: for every i: Nat, for every j: Nat, Family i
    returns Family 2
    lookup 2 4";
    let good = bean(
        &["type"],
        scoped,
        &["select_one (fun x => fun y => Fin.last x)"],
    );
    assert!(String::from_utf8_lossy(&good.stdout).ends_with(" : Fin 3\n"));
    let escape = bean(
        &["type"],
        scoped,
        &["select_one (fun x => fun y => Fin.last y)"],
    );
    assert!(!escape.status.success() && escape.stdout.is_empty());
    assert!(String::from_utf8_lossy(&escape.stderr).contains("cannot infer 'Family'"));
}

#[test]
fn proof_search_backtracks_replays_and_cannot_assume_a_missing_fact() {
    let source = include_str!("../examples/proof_search.bean");
    let out = bean(&["verdict"], source, &["--show-proof"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let trace = String::from_utf8_lossy(&out.stdout);
    assert!(trace.contains("right → apply invite → assumption"));
    assert!(trace.contains("choose second → both"));
    assert!(!trace.contains("choose first"));
    let export = bean(&["emit", "lean"], source, &[]);
    let lean = String::from_utf8_lossy(&export.stdout);
    assert!(
        lean.contains("apply deliver")
            && lean.contains("apply record")
            && lean.contains("⟨second, ?_⟩")
    );
    assert!(!lean.contains("search"));
    for (old, new, error) in [
        (
            "given receipt: paid",
            "given cycle: delivered implies sent",
            "counterexample: paid = False",
        ),
        (
            "sent implies delivered",
            "sent implies logged",
            "counterexample: paid = True, sent = True, delivered = False",
        ),
        ("apply any fact", "use sorry", "not allowed"),
        ("      right", "      search", "individual proof steps"),
        (
            "given newer: second is greater than first",
            "",
            "no proof found",
        ),
    ] {
        let out = bean(&["emit", "lean"], &source.replace(old, new), &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success() && out.stdout.is_empty() && err.contains(error),
            "{old}: {err}"
        );
    }
}

#[test]
fn theory_imports_check_every_dependency_once_and_identify_broken_laws() {
    let dir = std::env::temp_dir().join(format!("bean-library-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    let main = dir.join("share_proofs.bean");
    let helper = dir.join("proof_search.bean");
    let library = include_str!("../examples/proof_search.bean");
    fs::write(&main, include_str!("../examples/share_proofs.bean")).unwrap();
    fs::write(&helper, library).unwrap();
    fs::write(
        dir.join("dependent_table.bean"),
        include_str!("../examples/dependent_table.bean").replace(
            "theory Table Lookup",
            "theory Table Lookup\n  import \"proof_search.bean\"",
        ),
    )
    .unwrap();
    let run = |cmd, args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_bean"))
            .env("PATH", "")
            .arg(cmd)
            .arg(&main)
            .args(args)
            .output()
            .unwrap()
    };
    let result = run("verdict", &[]);
    assert!(
        String::from_utf8_lossy(&result.stdout).contains("verified 7 laws"),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let query = run("type", &["read_at (fun k => Fin.last k) 7"]);
    assert!(String::from_utf8_lossy(&query.stdout).ends_with(" : Fin 8\n"));
    let limited = run("verdict", &["--all", "--search-budget", "12", "--offline"]);
    assert_eq!(limited.status.code(), Some(2));
    let report = String::from_utf8_lossy(&limited.stderr);
    assert!(report.contains("proof_search.bean: line 22: inconclusive"), "{report}");
    assert!(report.contains("6 verified, 1 unverified, 0 disproved"));
    fs::write(&helper, library.replace("given receipt: paid", "")).unwrap();
    let broken = run("verdict", &[]);
    assert!(!broken.status.success() && broken.stdout.is_empty());
    let message = String::from_utf8_lossy(&broken.stderr);
    assert!(
        message.contains("proof_search.bean: line 12 (delivered_and_logged)"),
        "{message}"
    );
    fs::write(&helper, "theory Loop\n  import \"share_proofs.bean\"").unwrap();
    let cycle = run("verdict", &[]);
    assert!(String::from_utf8_lossy(&cycle.stderr).contains("cyclic import"));
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn inferred_facts_are_inductive_and_never_hide_a_broken_rule() {
    let source: String = include_str!("../examples/finish_batch.bean")
        .lines()
        .filter(|l| !l.starts_with("  always "))
        .collect::<Vec<_>>()
        .join("\n");
    let out = bean(&["prove"], &source, &["--show-proof"]);
    let proof = String::from_utf8_lossy(&out.stdout);
    assert!(
        proof.contains("sum of the integer fields stays constant")
            && proof.contains("running >= 0"),
        "{proof}"
    );
    let lost = source.replace("increase finished by 1", "increase finished by 0");
    assert!(!bean(&["prove"], &lost, &[]).status.success());
    assert!(!bean(&["check"], &lost, &["--param", "size=2"])
        .status
        .success());
    let only_safety = source.replace(
        "eventually always finished is size",
        "always finished is at most size",
    );
    let out = bean(&["prove"], &only_safety, &["--max-k", "1", "--show-proof"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(String::from_utf8_lossy(&out.stdout).contains("proved supporting fact"));
    let violated = only_safety.replace("increase finished by 1", "increase finished by 2");
    let err = bean(&["prove"], &violated, &[]);
    assert!(String::from_utf8_lossy(&err.stderr).contains("disproved after 2 steps"));
}

#[test]
fn weighted_progress_requires_decrease_and_fairness_even_with_unbounded_time() {
    let source = include_str!("../examples/retry_budget.bean");
    let proof = bean(&["prove"], source, &["--show-proof"]);
    assert!(
        proof.status.success(),
        "{}",
        String::from_utf8_lossy(&proof.stderr)
    );
    assert!(String::from_utf8_lossy(&proof.stdout).contains("7 * queued + 2 * retries"));
    for broken in [
        source.replace("increase retries by 3", "increase retries by 4"),
        source.replace("    must run eventually\n", ""),
        source.replace("increase seconds by 1", "increase queued by 1"),
    ] {
        let out = bean(&["emit", "typescript"], &broken, &[]);
        assert!(!out.status.success() && out.stdout.is_empty());
    }
    let looped = source.replace("increase retries by 3", "increase retries by 4");
    let short = bean(&["prove"], &looped, &["--max-k", "1"]);
    assert!(!short.status.success());
    assert!(String::from_utf8_lossy(&short.stderr)
        .contains("the target stays false under every continuation"));

    // With a way to empty the queue, the non-entry argument no longer works.
    let can_finish = looped.replace(
        "  eventually always",
        "  rule finish\n    when queued is at least 2\n    set queued to 0\n  eventually always",
    );
    let short = bean(&["prove"], &can_finish, &["--max-k", "1"]);
    assert!(
        !short.status.success() && String::from_utf8_lossy(&short.stderr).contains("inconclusive")
    );
    let out = bean(&["prove"], &looped, &["--max-k", "2"]);
    let trace = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success());
    for line in [
        "parameters: jobs = 1",
        "step 1: start",
        "step 2: retry",
        "repeat steps 1 through 2 forever",
    ] {
        assert!(trace.contains(line), "{trace}");
    }
    let finite = looped.replace("  rule tick\n    increase seconds by 1", "");
    let out = bean(&["check"], &finite, &["--param", "jobs=1"]);
    assert!(String::from_utf8_lossy(&out.stderr).contains("fair cycle"));
}

#[test]
fn compound_inference_checks_more_than_the_first_equation() {
    let source = "theory Two calls
  function select
    infer Family: Nat -> Type
    takes a: Family 0
    takes b: Family 1
    returns Family 1
    b";
    for (second, ty) in [(0, "Fin 1"), (1, "Fin 2"), (2, "Fin 3")] {
        let out = bean(
            &["type"],
            source,
            &[&format!("select (Fin.last 0) (Fin.last {second})")],
        );
        assert!(out.status.success());
        assert!(String::from_utf8_lossy(&out.stdout)
            .trim_end()
            .ends_with(ty));
    }
    let unknown = bean(&["type"], source, &["select (Fin.last 2) (Fin.last 0)"]);
    assert!(!unknown.status.success() && unknown.stdout.is_empty());
    assert!(String::from_utf8_lossy(&unknown.stderr).contains("cannot infer 'Family'"));
}

#[test]
fn verdict_all_keeps_unverified_laws_out_of_scope() {
    let source = "theory Delivery
  law sent
    for any paid: Prop
    for any shipped: Prop
    given receipt: paid
    given dispatch: paid implies shipped
    then shipped
    search
      apply any fact
      assumption
  law delivery
    for any paid: Prop
    for any shipped: Prop
    given receipt: paid
    given dispatch: paid implies shipped
    then shipped
    use sent paid shipped receipt dispatch
  law packing
    for any stock: Nat
    then stock is at most stock + 1
    solve";
    let limited = ["--all", "--search-budget", "1", "--offline"];
    let result = bean(&["verdict"], source, &limited);
    assert_eq!(result.status.code(), Some(2));
    assert!(result.stdout.is_empty());
    let report = String::from_utf8_lossy(&result.stderr);
    for expected in [
        "unverified sent",
        "inconclusive: search budget exhausted",
        "unverified delivery",
        "Unknown identifier 'sent'",
        "verified packing",
        "1 verified, 2 unverified, 0 disproved",
    ] {
        assert!(report.contains(expected), "{report}");
    }

    // One verified counterexample takes priority over an open search.
    let broken = source.replace("stock is at most stock + 1", "stock + 1 is at most stock");
    let result = bean(&["verdict"], &broken, &limited);
    assert_eq!(result.status.code(), Some(3));
    let report = String::from_utf8_lossy(&result.stderr);
    assert!(report.contains("disproved packing") && report.contains("counterexample: stock = 0"));
    assert!(report.contains("0 verified, 2 unverified, 1 disproved"));

    // A checked alternative remains usable even with a one-attempt search budget.
    let explicit = source.replace(
        "    search\n      apply any fact\n      assumption",
        "    first that works\n      try\n        search\n          apply any fact\n          assumption\n      try\n        apply dispatch\n        use receipt",
    );
    let full = bean(&["verdict"], &explicit, &limited);
    assert!(
        full.status.success(),
        "{}",
        String::from_utf8_lossy(&full.stderr)
    );
    assert!(String::from_utf8_lossy(&full.stdout).contains("3 verified, 0 unverified, 0 disproved"));
    let saved = bean(&["emit", "bean"], &explicit, &limited[1..]);
    assert!(saved.status.success());
    let saved = String::from_utf8(saved.stdout).unwrap();
    assert!(!saved.contains("search"));
    assert!(bean(&["verdict"], &saved, &limited).status.success());

    // A partial report can never serve as a proof or enable an export.
    for target in ["bean", "lean", "rocq"] {
        for options in [&limited[..], &limited[1..]] {
            let out = bean(&["emit", target], source, options);
            assert_eq!(out.status.code(), Some(1));
            assert!(out.stdout.is_empty());
        }
    }
}

#[test]
fn verdict_all_distinguishes_bad_input_from_checked_refutations() {
    for source in [
        "theory Empty",
        SEATS,
        "theory Broken\n  not_a_declaration x",
    ] {
        let out = bean(&["verdict"], source, &["--all"]);
        assert_eq!(out.status.code(), Some(1));
        assert!(out.stdout.is_empty());
    }
    let source = "theory Count
  law first
    for any stock: Nat
    then stock is greater than 0
    search
      assumption
  law next
    then True
    solve";
    let out = bean(&["verdict"], source, &["--all", "--show-proof"]);
    assert_eq!(out.status.code(), Some(3));
    let report = String::from_utf8_lossy(&out.stderr);
    assert!(report.contains("counterexample: stock = 0") && report.contains("verified next"));
    assert!(report.contains("⊢ True"));
    let invalid = source.replace("search\n      assumption", "law disproved");
    let out = bean(&["verdict"], &invalid, &["--all"]);
    assert_eq!(out.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&out.stderr).contains("1 verified, 1 unverified, 0 disproved"));
}

#[test]
fn search_can_follow_long_chains_and_fails_closed_when_interrupted() {
    let mut source = String::from("theory Long chain\n  law chain\n");
    for i in 0..=40 {
        source.push_str(&format!("    for any p{i}: Prop\n"));
    }
    source.push_str("    given start: p0\n");
    for i in 1..=40 {
        source.push_str(&format!("    given f{i}: p{} implies p{i}\n", i - 1));
    }
    source.push_str("    then p40\n    search\n      assumption\n      apply any fact");
    let out = bean(&["verdict"], &source, &["--show-proof"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(String::from_utf8_lossy(&out.stdout).contains("apply f40 → apply f39"));
    let low = bean(&["emit", "lean"], &source, &["--search-budget", "10"]);
    assert!(!low.status.success() && low.stdout.is_empty());
    assert!(String::from_utf8_lossy(&low.stderr).contains("inconclusive: search budget exhausted"));
    let proof = bean(
        &["emit", "lean"],
        &source,
        &["--search-budget", "unlimited"],
    );
    assert!(proof.status.success());
    assert!(String::from_utf8_lossy(&proof.stdout).contains("apply f40"));
    for budget in ["0", "never", "-1"] {
        let out = bean(&["verdict"], &source, &["--search-budget", budget]);
        assert!(!out.status.success() && out.stdout.is_empty());
    }
}

#[test]
fn inference_can_select_a_late_argument_without_trusting_the_first_match() {
    let source = "theory Seven
  function select
    infer Family: Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Nat -> Type
    takes a: Family 0 0 0 0 0 0 0
    takes b: Family 0 0 0 0 0 0 1
    returns Family 0 0 0 0 0 0 1
    b";
    let call = "select (Fin.last 0) (Fin.last 1)";
    let low = bean(&["type"], source, &[call, "--search-budget", "2"]);
    assert!(!low.status.success() && low.stdout.is_empty());
    assert!(
        String::from_utf8_lossy(&low.stderr).contains("inconclusive: inference budget exhausted")
    );
    let out = bean(&["type"], source, &[call, "--search-budget", "10"]);
    assert!(out.status.success());
    assert!(String::from_utf8_lossy(&out.stdout).ends_with(" : Fin 2\n"));
    let invalid = bean(
        &["type"],
        source,
        &["select (Fin.last 0) True", "--search-budget", "unlimited"],
    );
    assert!(!invalid.status.success() && invalid.stdout.is_empty());
}

#[test]
fn a_missing_host_explains_how_to_retry_without_claiming_a_verdict() {
    let source = include_str!("../examples/plugins/receipt.bean");
    let missing = bean(
        &["emit", "bean"],
        source,
        &[
            "--plugin",
            "matching_fact=examples/plugins/MatchingFact.lean",
            "--plugin-host",
            "matching_fact=missing-bean-test-host",
        ],
    );
    assert!(!missing.status.success() && missing.stdout.is_empty());
    let error = String::from_utf8_lossy(&missing.stderr);
    assert!(error.contains("cannot start missing-bean-test-host"), "{error}");
    assert!(error.contains("--plugin-host") && error.contains("--offline"), "{error}");
    assert!(!error.contains("disproved") && !error.contains("inconclusive"));

    let retry = bean(&["emit", "bean"], source, &["--offline"]);
    assert!(retry.status.success());
    let proof = String::from_utf8(retry.stdout).unwrap();
    assert!(!proof.contains("ask "));
    assert!(bean(&["verdict"], &proof, &[]).status.success());
}

#[cfg(unix)]
#[test]
fn plugins_need_an_explicit_path_and_must_return_a_complete_checked_proof() {
    use std::os::unix::fs::PermissionsExt;
    let source = include_str!("../examples/plugins/receipt.bean");
    let missing = bean(&["verdict"], source, &[]);
    assert!(!missing.status.success() && missing.stdout.is_empty());
    assert!(String::from_utf8_lossy(&missing.stderr).contains("not registered"));
    let dir = std::env::temp_dir().join(format!("bean plugin {}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let path = dir.join("suggest");
    let binding = format!("matching_fact={}", path.display());
    let run = |body: &str| {
        fs::write(&path, format!("#!/bin/sh\n{body}\n")).unwrap();
        fs::set_permissions(&path, fs::Permissions::from_mode(0o700)).unwrap();
        bean(&["emit", "lean"], source, &["--plugin", &binding])
    };
    let out = run(r#"while read -r line; do
    if [ "$line" = "⊢ paid" ]; then echo "use receipt"; fi
done"#);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let proof = String::from_utf8_lossy(&out.stdout);
    assert!(proof.contains("exact receipt") && !proof.contains("matching_fact"));
    for body in [
        "echo 'use sorry'",
        "echo 'use paid'",
        "echo 'given fake: paid'",
        "echo 'ask matching_fact'",
        "echo 'assumption'; echo 'assumption'",
        "echo 'assumption'; exit 1",
        "exit 0",
    ] {
        let out = run(body);
        assert!(!out.status.success() && out.stdout.is_empty(), "{body}");
    }
    let failed = run("/bin/cat >/dev/null; echo 'host compilation failed'; exit 1");
    assert!(!failed.status.success() && failed.stdout.is_empty());
    assert!(String::from_utf8_lossy(&failed.stderr).contains("host compilation failed"));
    fs::write(&path, "#!/bin/sh\n/bin/cat >/dev/null\necho 'law disproved' >&2\nexit 1\n").unwrap();
    let spoof = bean(&["verdict"], source, &["--all", "--plugin", &binding]);
    assert_eq!(spoof.status.code(), Some(2));
    let report = String::from_utf8_lossy(&spoof.stderr);
    assert!(report.contains("law disproved") && report.contains("unverified keep_the_receipt"));
    assert!(report.contains("0 verified, 1 unverified, 0 disproved"));
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn symbolic_recurrence_distinguishes_irrelevant_clocks_from_real_dependencies() {
    let source = include_str!("../examples/alternating.bean");
    let valid = bean(&["prove"], source, &["--show-proof"]);
    assert!(valid.status.success());
    assert!(String::from_utf8_lossy(&valid.stdout)
        .contains("no violating fair cycle across 2 predicate states"));
    let impossible = source.replace("phase is 1", "phase is 2");
    let out = bean(&["prove"], &impossible, &[]);
    let cycle = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success() && cycle.contains("repeat steps 1 through 2 forever"),
        "{cycle}"
    );
    assert!(cycle.contains("seconds can change"));
    let limited = bean(&["prove"], source, &["--max-states", "1", "--max-k", "1"]);
    assert!(
        !limited.status.success()
            && String::from_utf8_lossy(&limited.stderr).contains("inconclusive")
    );
    let drift = source.replace("phase is 1", "seconds is 0");
    let out = bean(&["prove"], &drift, &["--max-k", "3"]);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && err.contains("repeat steps 2 through 3 forever")
        && err.contains("change per repetition: seconds = 2"), "{err}");
    // The first step looks like a loop if we miss the dependency through delay.
    let delayed = include_str!("../examples/delayed.bean");
    let guarded = "model Alarm
  seconds = 0
  alarm = 0
  fair rule tick
    increase seconds by 1
  fair rule ring
    when seconds is at least 3
    set alarm to 1
  eventually alarm is 1";
    for model in [delayed, guarded] {
        let out = bean(&["prove"], model, &["--max-k", "2"]);
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let unfair = model.replace("fair rule tick", "rule tick");
        assert!(!bean(&["prove"], &unfair, &[]).status.success());
    }
}

#[test]
fn symbolic_cycle_search_honors_the_requested_depth_past_four_steps() {
    let source = "model Five
  phase = 0
  fair rule advance
    when phase is less than 4
    increase phase by 1
  fair rule reset
    when phase is 4
    set phase to 0
  # The target has an incoming edge, but the start of that edge is unreachable.
  rule unlock
    when phase is 9
    set phase to 5
  eventually phase is 5";
    let short = bean(&["prove"], source, &["--max-k", "4"]);
    assert!(
        !short.status.success() && String::from_utf8_lossy(&short.stderr).contains("inconclusive")
    );
    let long = bean(&["prove"], source, &["--max-k", "5"]);
    assert!(
        !long.status.success()
            && String::from_utf8_lossy(&long.stderr).contains("repeat steps 1 through 5 forever")
    );
    assert!(!bean(&["check"], source, &[]).status.success());
}

#[test]
fn symbolic_until_can_fail_before_a_loop_exists() {
    let valid = include_str!("../examples/booking_window.bean");
    assert!(bean(&["prove"], valid, &[]).status.success());
    let broken = valid.replace("at most 1", "at most 0");
    let out = bean(&["prove"], &broken, &["--max-k", "1"]);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success()
            && err.contains("failed before the target")
            && err.contains("step 1: reserve"),
        "{err}"
    );
}

#[test]
fn infer_ticket_sizes_and_recheck_every_observation() {
    let source = include_str!("../examples/inferred_sizes.bean");
    let proof = bean(&["emit", "lean"], source, &[]);
    assert!(
        proof.status.success(),
        "{}",
        String::from_utf8_lossy(&proof.stderr)
    );
    assert!(String::from_utf8_lossy(&proof.stdout).contains("@bundle (fun"));
    let call = "bundle (Fin.last 0) (Fin.last 2) (Fin.last 4)";
    let typed = bean(&["type"], source, &[call]);
    assert!(typed.status.success());
    assert!(String::from_utf8_lossy(&typed.stdout).ends_with("Bundle (Fin 1) (Fin 3) (Fin 5)\n"));
    let inconsistent = source.replace("Fin.last 4", "Fin.last 5");
    let out = bean(&["emit", "lean"], &inconsistent, &[]);
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("cannot infer 'Ticket'"));
    let two_inputs = source
        .replace("Ticket: Nat -> Type", "Ticket: Nat -> Nat -> Type")
        .replace("Ticket 0", "Ticket 0 0")
        .replace("Ticket 1", "Ticket 1 0")
        .replace("Ticket 2", "Ticket 0 1");
    assert!(bean(&["verdict"], &two_inputs, &[]).status.success());
}

#[test]
fn standalone_helpers_match_each_subgoal_and_cannot_invoke_other_helpers() {
    let source = "theory Approval
  law approved
    for any ordered: Prop
    for any paid: Prop
    for any sent: Prop
    given receipt: paid
    given delivery: paid implies sent
    then (ordered or paid) and sent
    ask matching_fact";
    let args = [
        "--plugin",
        "matching_fact=examples/plugins/matching_fact.bean",
    ];
    let proof = bean(&["emit", "lean"], source, &args);
    let text = String::from_utf8_lossy(&proof.stdout);
    assert!(
        proof.status.success()
            && text.contains("right")
            && text.contains("apply delivery")
            && !text.contains("ask "),
        "{text}"
    );
    let missing = bean(
        &["verdict"],
        &source.replace("given receipt: paid", ""),
        &args,
    );
    assert!(
        !missing.status.success()
            && String::from_utf8_lossy(&missing.stderr).contains("paid = False")
    );
    let limited = bean(&["verdict", "--search-budget", "1"], source, &args);
    assert!(
        !limited.status.success()
            && String::from_utf8_lossy(&limited.stderr).contains("budget exhausted")
    );
    let path = std::env::temp_dir().join(format!("helper-{}.bean", std::process::id()));
    for invalid in ["ask matching_fact", "use sorry", "given fake: paid"] {
        fs::write(&path, format!("helper matching_fact\n  for any goal\n    assumption\n  for a witness\n    {invalid}")).unwrap();
        let out = bean(
            &["emit", "lean"],
            include_str!("../examples/plugins/receipt.bean"),
            &["--plugin", &format!("matching_fact={}", path.display())],
        );
        assert!(!out.status.success() && out.stdout.is_empty());
    }
    fs::remove_file(path).unwrap();
}

#[test]
fn unlimited_attempts_still_respect_the_search_deadline() {
    let source = "theory Keep Trying
  law more
    for any n: Nat
    for any ok: Nat -> Prop
    given grow: n is n + 1
    then ok n
    search
      rewrite any equality";
    let out = bean(
        &["emit", "lean"],
        source,
        &["--search-budget", "unlimited", "--timeout-ms", "1"],
    );
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("inconclusive: search timed out"));
    for limit in ["0", "-1", "no"] {
        let out = bean(&["verdict"], source, &["--timeout-ms", limit]);
        assert!(String::from_utf8_lossy(&out.stderr).contains("positive integer"));
    }
}

#[cfg(unix)]
#[test]
fn plugin_timeout_discards_even_a_complete_answer_until_the_process_exits() {
    use std::os::unix::fs::PermissionsExt;
    let path = std::env::temp_dir().join(format!("bean-stall-{}", std::process::id()));
    fs::write(&path, "#!/bin/sh\necho 'use receipt'\nexec /bin/sleep 2\n").unwrap();
    fs::set_permissions(&path, fs::Permissions::from_mode(0o700)).unwrap();
    let out = bean(
        &["emit", "lean"],
        include_str!("../examples/plugins/receipt.bean"),
        &[
            "--timeout-ms",
            "50",
            "--plugin",
            &format!("matching_fact={}", path.display()),
        ],
    );
    fs::remove_file(path).unwrap();
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("inconclusive: plugin timed out"));
}

#[test]
fn a_repeating_run_must_survive_every_future_guard_and_update() {
    let model = "model Clock
  for any start >= 1
  seconds = start
  fair rule tick
    increase seconds by 2
  always eventually seconds is 0";
    let out = bean(&["prove"], model, &["--max-k", "1"]);
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success() && err.contains("change per repetition: seconds = 2"),
        "{err}"
    );
    let nested = model.replace("always eventually", "on every run always eventually");
    let out = bean(&["prove"], &nested, &["--max-k", "1"]);
    assert!(!out.status.success() && String::from_utf8_lossy(&out.stderr).contains("change per repetition: seconds = 2"));
    let exponential = model.replace("increase seconds by 2", "set seconds to 2 * seconds");
    let late_reset = model.replace("  always eventually", "  fair rule reset\n    when seconds is at least 100\n    set seconds to 0\n  always eventually");
    let blocked = bean(&["prove"], &exponential, &["--max-k", "2"]);
    let error = String::from_utf8_lossy(&blocked.stderr);
    assert!(
        !blocked.status.success() && error.contains("target stays false"),
        "{error}"
    );
    assert!(!error.contains("repeat steps"));
    let recovered = bean(&["prove"], &late_reset, &["--max-k", "2", "--show-proof"]);
    assert!(recovered.status.success());
    assert!(String::from_utf8_lossy(&recovered.stdout).contains("100 - seconds"));
}

#[test]
fn automatic_construction_emits_checked_terms_and_respects_the_budget() {
    let source = include_str!("../examples/automatic.bean");
    let saved = bean(&["emit", "bean"], source, &[]);
    assert!(saved.status.success(), "{}", String::from_utf8_lossy(&saved.stderr));
    let proof = String::from_utf8(saved.stdout).unwrap();
    assert!(proof.contains("use Boxed.add 1 sample (Boxed.add 0 sample Boxed.empty)"));
    assert!(proof.contains("use Even.add_two 4 (Even.add_two 2 (Even.add_two 0 Even.zero))"));
    assert!(proof.contains("choose order") && proof.contains("apply delivery"));
    assert!(proof.contains("use Boxed.add 0 signed Boxed.empty"));
    assert!(proof.contains("compare at input1\n    apply equivalent"));
    assert!(!proof.contains("prove automatically"));
    let limited = ["--search-budget", "1", "--offline"];
    assert!(bean(&["verdict"], &proof, &limited).status.success());
    let short = bean(&["verdict"], source, &limited);
    assert!(!short.status.success());
    assert!(String::from_utf8_lossy(&short.stderr).contains("search budget exhausted"));
    let offline = source.replace("prove automatically", "ask packing");
    assert_eq!(bean(&["emit", "bean"], &offline, &["--offline"]).stdout, proof.as_bytes());
    let wrong = proof.replace("Even.add_two 4", "Even.add_two 5");
    assert!(!bean(&["verdict"], &wrong, &[]).status.success());
    for broken in [
        source.replace("then Even 6", "then Even 5"),
        source.replace("    for any sample: Item\n", ""),
    ] {
        let report = bean(&["verdict"], &broken, &["--all"]);
        assert_eq!(report.status.code(), Some(2));
        assert!(String::from_utf8_lossy(&report.stderr).contains("3 verified, 1 unverified"));
        let export = bean(&["emit", "bean"], &broken, &[]);
        assert!(!export.status.success() && export.stdout.is_empty());
    }
}

#[test]
fn automatic_projection_keeps_the_value_tied_to_its_key() {
    let theory = "theory Details
  law read_the_right_detail
    for any Key: Type
    for any Detail: Key -> Type
    for any record: pair key: Key, Detail key
    then Nonempty (Detail record.1)
    prove automatically";
    let proof = bean(&["emit", "bean"], theory, &[]);
    assert!(proof.status.success());
    assert!(String::from_utf8_lossy(&proof.stdout).contains("use record.2"));
    let wrong = theory.replace("    then Nonempty (Detail record.1)",
        "    for any other: Key\n    then Nonempty (Detail other)");
    let result = bean(&["verdict"], &wrong, &["--all"]);
    assert_eq!(result.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&result.stderr).contains("0 verified, 1 unverified"));
}

#[test]
fn automatic_search_in_alternatives_and_multiple_goals_replays_without_search() {
    let source = "theory Alternatives
  law two_claims
    for any paid: Prop
    given receipt: paid
    then paid and Nonempty Nat
    both
    all goals
      first that works
        try
          fail
        try
          prove automatically";
    let out = bean(&["emit", "bean"], source, &[]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let proof = String::from_utf8(out.stdout).unwrap();
    assert!(proof.contains("assumption") && proof.contains("use 0"), "{proof}");
    assert!(!proof.contains("automatically"));
    assert!(bean(&["verdict"], &proof, &["--search-budget", "1"]).status.success());
}

#[test]
fn saved_proofs_are_checked_without_helpers_against_the_current_declarations() {
    let source = include_str!("../examples/plugins/receipt.bean");
    let binding = "matching_fact=examples/plugins/matching_fact.bean";
    let out = bean(&["emit", "bean"], source, &["--plugin", binding]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let proof = String::from_utf8(out.stdout).unwrap();
    assert!(proof.contains("    assumption\n") && !proof.contains("ask "));
    assert!(bean(&["verdict"], &proof, &[]).status.success());
    let saved = std::env::temp_dir().join(format!("saved-{}.bean", std::process::id()));
    let replay = |current: &str, text: &str| {
        fs::write(&saved, text).unwrap();
        bean(&["replay"], current, &[saved.to_str().unwrap()])
    };
    assert!(replay(source, &proof).status.success());
    let rewritten = source.replace("ask matching_fact", "use receipt");
    assert!(replay(&rewritten, &proof).status.success());
    let edited = source.replace("then paid", "then paid or paid");
    let stale = replay(&edited, &proof);
    assert!(
        !stale.status.success()
            && String::from_utf8_lossy(&stale.stderr).contains("does not match")
    );
    for tampered in [
        proof.replace("assumption", "use paid"),
        proof.replace("then paid", "then True"),
        proof.replace("assumption", "ask matching_fact"),
        proof.replace("assumption", "prove automatically"),
        proof.replace("assumption", "search\n      assumption"),
        proof.replace("given receipt: paid", "given fake: paid"),
    ] {
        let out = replay(source, &tampered);
        assert!(!out.status.success() && out.stdout.is_empty(), "{tampered}");
    }
    fs::remove_file(saved).unwrap();
    let invalid = bean(
        &["emit", "bean"],
        &source.replace("then paid", "then False"),
        &["--plugin", binding],
    );
    assert!(!invalid.status.success() && invalid.stdout.is_empty());
}

#[test]
fn portable_theories_flatten_imports_and_keep_distinct_search_results() {
    let out = Command::new(env!("CARGO_BIN_EXE_bean"))
        .env("PATH", "")
        .args(["emit", "bean", "examples/share_proofs.bean"])
        .output()
        .unwrap();
    assert!(out.status.success());
    let proof = String::from_utf8(out.stdout).unwrap();
    for keyword in ["import ", "using ", "search\n", "tactic "] {
        assert!(!proof.contains(keyword));
    }
    let out = bean(&["verdict"], &proof, &["--search-budget", "1"]);
    assert!(
        out.status.success() && String::from_utf8_lossy(&out.stdout).contains("verified 7 laws")
    );
    let several = "theory Two goals
  law keep_both
    for any paid: Prop
    for any sent: Prop
    given receipt: paid
    then paid and (sent or paid)
    both
    all goals
      search
        assumption
        right";
    let out = bean(&["emit", "bean"], several, &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let proof = String::from_utf8(out.stdout).unwrap();
    assert!(proof.contains("right") && !proof.contains("search"));
    assert!(bean(&["verdict"], &proof, &[]).status.success());
}

#[test]
fn higher_order_inference_tracks_each_field_and_checks_quadratic_sizes() {
    let record = "theory Tagged records
  data Record (A: Type) (B: Type) (C: Type): Type
    make (value: A) (count: B) (slot: C): Record A B C
  function keep_slot
    infer Row: Type -> Type
    takes number: Row Nat
    takes position: Row (Fin 1)
    returns Row (Fin 1)
    position";
    let call = "keep_slot (Record.make 1 2 (Fin.last 0)) (Record.make (Fin.last 0) 3 (Fin.last 0))";
    let out = bean(&["type"], record, &[call]);
    assert!(
        out.status.success()
            && String::from_utf8_lossy(&out.stdout).contains("Record (Fin 1) Nat (Fin 1)")
    );
    let grid = "theory Grid
  function select
    infer Cells: Nat -> Nat -> Type
    takes start: Cells 0 0
    takes left: Cells 1 0
    takes top: Cells 0 1
    takes cell: Cells 1 1
    takes bottom: Cells 2 0
    takes right: Cells 0 2
    returns Cells 1 1
    cell";
    let cells =
        "select (Fin.last 0) (Fin.last 0) (Fin.last 0) (Fin.last 1) (Fin.last 0) (Fin.last 0)";
    let out = bean(&["type"], grid, &[cells]);
    assert!(
        out.status.success()
            && String::from_utf8_lossy(&out.stdout)
                .trim()
                .ends_with(": Fin 2")
    );

    let source = include_str!("../examples/square_slots.bean");
    let out = bean(&["emit", "bean"], source, &[]);
    assert!(
        out.status.success()
            && bean(&["verdict"], &String::from_utf8(out.stdout).unwrap(), &[])
                .status
                .success()
    );
    let wrong = source.replace("Fin.last 4", "Fin.last 3");
    let out = bean(&["emit", "lean"], &wrong, &[]);
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("cannot infer 'Slots'"));
}

#[test]
fn infer_several_sizes_inside_one_container() {
    let source = "theory Packed
  data Box (A: Type) (B: Type) (C: Type): Type
    put (a: A) (b: B) (c: C): Box A B C

  function keep
    infer Slots: Type -> Nat -> Type
    takes items: Box (Slots Nat 0) (Slots Nat 1) (Slots Nat 2)
    returns Box (Slots Nat 0) (Slots Nat 1) (Slots Nat 2)
    items

  law keep_all
    then keep (Box.put (Fin.last 0) (Fin.last 1) (Fin.last 4)) is Box.put (Fin.last 0) (Fin.last 1) (Fin.last 4)
    by definition";
    let out = bean(&["emit", "lean"], source, &[]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert!(String::from_utf8_lossy(&out.stdout).contains("fun (_ : Type)"));
    let wrong = source.replace("Fin.last 4", "Fin.last 3");
    let out = bean(&["emit", "bean"], &wrong, &[]);
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("inconclusive"));
}

#[test]
fn progress_through_a_fair_rule_requires_a_reliable_guard_and_effect() {
    let source = include_str!("../examples/timed_reset.bean");
    let out = bean(&["prove"], source, &["--show-proof", "--max-k", "1"]);
    assert!(
        out.status.success() && String::from_utf8_lossy(&out.stdout).contains("limit - seconds")
    );
    let frozen = source.replace("increase seconds by 1", "increase seconds by 0");
    assert!(bean(&["prove"], &frozen, &[]).status.success());
    for broken in [
        source.replace("fair rule reset", "rule reset"),
        source.replace("at least limit", "limit"),
        source.replace("set seconds to 0", "set seconds to 1"),
        source.replace("increase seconds by 1", "decrease seconds by 1"),
    ] {
        let out = bean(&["emit", "rust"], &broken, &["--prove", "--max-k", "2"]);
        assert!(!out.status.success() && out.stdout.is_empty(), "{broken}");
    }
}

#[test]
fn export_only_used_helper_rules_and_recheck_them_on_new_goals() {
    let source = "theory Orders
  law paid_orders_ship
    for any paid: Prop
    for any sent: Prop
    given receipt: paid
    given dispatch: paid implies sent
    then paid and sent
    ask matching_fact";
    let args = [
        "--plugin",
        "matching_fact=examples/plugins/matching_fact.bean",
    ];
    let result = bean(&["emit", "helper"], source, &args);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let helper = String::from_utf8(result.stdout).unwrap();
    assert_eq!(
        helper,
        "helper matching_fact\n  for any goal\n    both\n    assumption\n    apply any fact\n"
    );

    let path = std::env::temp_dir().join(format!("learned-{}.bean", std::process::id()));
    fs::write(&path, helper).unwrap();
    let binding = format!("matching_fact={}", path.display());
    let renamed = source
        .replace("receipt", "payment")
        .replace("dispatch", "delivery");
    let offline = ["--plugin", &binding];
    assert!(bean(&["verdict"], &renamed, &offline).status.success());
    let missing = renamed.replace("    given payment: paid", "");
    let out = bean(&["emit", "bean"], &missing, &offline);
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("counterexample: paid = False"));
    fs::remove_file(path).unwrap();

    for broken in [
        source.replace("then paid and sent", "then False"),
        source.replace(
            "    ask matching_fact",
            "    both\n    assumption\n    apply dispatch\n    assumption",
        ),
    ] {
        let out = bean(&["emit", "helper"], &broken, &args);
        assert!(!out.status.success() && out.stdout.is_empty());
    }
}

#[test]
fn resolve_the_index_before_inferring_a_cubic_family() {
    let source = include_str!("../examples/cube_slots.bean");
    let out = bean(&["verdict"], source, &["--show-proof"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let call = "store sample (Fin.last 1)";
    let typed = bean(&["type"], source, &[call]);
    assert!(String::from_utf8_lossy(&typed.stdout)
        .contains("Shipment (Fin 2) (Boxes (Fin 2) (Fin 9) (Fin 28) (Fin 65))"));
    let wrong = source
        .replace("Fin 65", "Fin 64")
        .replace("Fin.last 64", "Fin.last 63");
    let out = bean(&["emit", "bean"], &wrong, &[]);
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("cannot infer 'Slots'"));
}

#[test]
fn recurring_events_need_a_fair_rule_and_the_right_before_and_after_values() {
    let source = include_str!("../examples/reset_event.bean");
    let proof = bean(&["prove"], source, &["--max-k", "1", "--show-proof"]);
    assert!(
        proof.status.success() && String::from_utf8_lossy(&proof.stdout).contains("limit - ticks")
    );
    for broken in [
        source.replace("fair rule reset", "rule reset"),
        source.replace("less than ticks", "greater than ticks"),
    ] {
        let out = bean(&["prove"], &broken, &[]);
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success() && error.contains("disproved by a repeating fair run"),
            "{error}"
        );
    }
    let short = source.replace("fair rule reset", "rule reset");
    let out = bean(&["emit", "rust"], &short, &["--prove", "--max-k", "1"]);
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("inconclusive"));

    // The trigger becomes true at tick 100. Earlier ticks cannot repeat forever.
    let late = "model Late
  ticks = 0
  fair rule tick
    increase ticks by 1
  on every run
    always eventually (step (next ticks is less than ticks) or ticks is at least 100)";
    let out = bean(&["prove"], late, &["--max-k", "2", "--show-proof"]);
    assert!(out.status.success() && String::from_utf8_lossy(&out.stdout).contains("100 - ticks"));
}

#[test]
fn each_clock_resets_but_their_resets_need_not_coincide() {
    let source = include_str!("../examples/two_clocks.bean");
    let out = bean(&["prove"], source, &["--max-k", "1", "--show-proof"]);
    let proof = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    for clock in ["east", "west"] {
        assert!(proof.contains(&format!("limit - {clock}")), "{proof}");
        let unfair = source.replace(
            &format!("fair rule reset {clock}"),
            &format!("rule reset {clock}"),
        );
        let out = bean(&["emit", "rust"], &unfair, &["--prove", "--max-k", "1"]);
        assert!(!out.status.success() && out.stdout.is_empty());
        assert!(String::from_utf8_lossy(&out.stderr).contains("inconclusive"));

        // The retry with inferred lower bounds can replay the full cycle.
        let out = bean(&["prove"], &unfair, &["--max-k", "6"]);
        let trace = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success() && trace.contains("disproved by a repeating fair run"),
            "{trace}"
        );
        assert!(
            trace.contains(&format!("change per repetition: {clock} = 1")),
            "{trace}"
        );
    }

    let together = source.replace(
        "(always eventually east is 0) and (always eventually west is 0)",
        "always eventually (east is 0 and west is 0)",
    );
    let out = bean(&["prove"], &together, &["--max-k", "5"]);
    let trace = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success() && trace.contains("disproved by a fair cycle"),
        "{trace}"
    );
    assert!(
        trace.contains("limit = 1") && trace.contains("repeat steps 2 through 5 forever"),
        "{trace}"
    );
}

#[test]
fn a_call_can_resolve_a_tie_between_two_type_functions() {
    let source = include_str!("../examples/remaining_tickets.bean");
    let out = bean(&["verdict"], source, &["--show-proof"]);
    assert!(
        out.status.success() && String::from_utf8_lossy(&out.stdout).contains("collect remaining")
    );

    let ambiguous = source.replace(
        "  function collect",
        "  function other
    takes used: Nat
    returns Type
    Fin (3 - used + used * (used - 1))

  function collect",
    );
    let out = bean(&["emit", "bean"], &ambiguous, &[]);
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("several functions match"));
    let chosen = ambiguous.replace("then collect ", "then explicit collect remaining ");
    assert!(bean(&["verdict"], &chosen, &["--search-budget", "1"])
        .status
        .success());
    let wrong = chosen.replace("Fin (4 - n)", "Fin (5 - n)");
    let out = bean(&["emit", "bean"], &wrong, &[]);
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("type mismatch"));
}

#[test]
fn imported_helpers_use_only_checked_laws_and_leave_standalone_proofs() {
    let run = |cmd: &[&str], args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_bean"))
            .env("PATH", "")
            .args(cmd)
            .arg("examples/plugins/acceptance.bean")
            .args(args)
            .output()
            .unwrap()
    };
    assert!(run(&["verdict"], &[]).status.success());
    let out = run(&["emit", "bean"], &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let proof = String::from_utf8(out.stdout).unwrap();
    assert!(proof.ends_with("    both\n    apply accept\n    apply accept\n"));
    assert!(!proof.contains("helper ") && !proof.contains("import "));
    let path = std::env::temp_dir().join(format!("acceptance-{}.bean", std::process::id()));
    fs::write(&path, proof).unwrap();
    let replay = run(&["replay"], &[path.to_str().unwrap()]);
    fs::remove_file(path).unwrap();
    assert!(replay.status.success());

    let duplicate = run(
        &["emit", "bean"],
        &["--plugin", "reuse=examples/plugins/reuse.bean"],
    );
    assert!(!duplicate.status.success() && duplicate.stdout.is_empty());
    assert!(String::from_utf8_lossy(&duplicate.stderr).contains("duplicate plugin"));
    let bad = std::env::temp_dir().join(format!("invalid-helper-{}.bean", std::process::id()));
    fs::write(
        &bad,
        "helper reuse\n  for any goal\n    assumption\nlaw hidden",
    )
    .unwrap();
    let source = include_str!("../examples/plugins/acceptance.bean")
        .replace("reuse.bean", bad.to_str().unwrap());
    let out = bean(&["emit", "bean"], &source, &[]);
    fs::remove_file(bad).unwrap();
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("expected an indented helper rule"));

    let circular = "theory Circular
  helper reuse
    for any goal
      apply any law
  law first
    then True
    ask reuse
  law later
    then True
    by definition";
    let out = bean(&["emit", "bean"], circular, &[]);
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("inconclusive"));
}

#[test]
fn exported_helpers_can_find_a_renamed_law_without_a_host() {
    let source =
        include_str!("../examples/plugins/acceptance.bean").replace("  import \"reuse.bean\"", "");
    let out = bean(
        &["emit", "helper"],
        &source,
        &["--plugin", "reuse=examples/plugins/reuse.bean"],
    );
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let rules = String::from_utf8(out.stdout).unwrap();
    assert!(rules.contains("apply any law"), "{rules}");
    let helper = rules
        .lines()
        .map(|line| format!("  {line}\n"))
        .collect::<String>();
    let renamed = source.replace("  law accept\n", "  law approve\n").replace(
        "theory Acceptance\n",
        &format!("theory Acceptance\n{helper}"),
    );
    let out = bean(&["emit", "bean"], &renamed, &[]);
    assert!(out.status.success() && String::from_utf8_lossy(&out.stdout).contains("apply approve"));
}

#[test]
fn offline_search_solves_missing_helpers_and_can_save_the_rules() {
    let source = include_str!("../examples/plugins/order_updates.bean");
    let missing = bean(&["verdict"], source, &[]);
    assert!(
        !missing.status.success()
            && String::from_utf8_lossy(&missing.stderr).contains("not registered")
    );

    let proof = bean(&["emit", "bean"], source, &["--offline"]);
    assert!(
        proof.status.success(),
        "{}",
        String::from_utf8_lossy(&proof.stderr)
    );
    let proof = String::from_utf8(proof.stdout).unwrap();
    assert!(proof.contains("apply dispatch") && !proof.contains("ask "));
    assert!(bean(&["verdict"], &proof, &[]).status.success());

    let rules = bean(&["emit", "helper"], source, &["--offline"]);
    assert!(rules.status.success());
    let text = String::from_utf8(rules.stdout).unwrap();
    assert!(text.contains("introduce\n") && text.contains("apply any fact"));
    let path = std::env::temp_dir().join(format!("orders-{}.bean", std::process::id()));
    fs::write(&path, text).unwrap();
    let renamed = source
        .replace("paid", "input1")
        .replace("dispatch", "delivery");
    let out = bean(
        &["emit", "bean"],
        &renamed,
        &["--plugin", &format!("orders={}", path.display())],
    );
    fs::remove_file(path).unwrap();
    let proof = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success()
            && proof.contains("introduce input2")
            && proof.contains("apply delivery"),
        "{proof}"
    );

    let broken = source.replace("    given dispatch: paid implies sent", "");
    let out = bean(&["emit", "helper"], &broken, &["--offline"]);
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("counterexample: paid = True, sent = False"));

    let limited = bean(&["emit", "bean"], source, &["--offline", "--search-budget", "1"]);
    assert!(!limited.status.success() && limited.stdout.is_empty());
    assert!(String::from_utf8_lossy(&limited.stderr).contains("inconclusive"));
}

#[test]
fn offline_search_respects_explicit_helpers_and_never_starts_an_executable() {
    let source = include_str!("../examples/plugins/receipt.bean");
    let binding = "matching_fact=examples/plugins/matching_fact";
    for args in [
        ["--offline", "--plugin", binding],
        ["--plugin", binding, "--offline"],
    ] {
        let out = bean(&["emit", "bean"], source, &args);
        assert!(!out.status.success() && out.stdout.is_empty());
        assert!(String::from_utf8_lossy(&out.stderr).contains("cannot run executable plugins"));
    }
    let limited = source.replace(
        "  law keep_the_receipt",
        "  helper matching_fact\n    for any goal\n      left\n  law keep_the_receipt",
    );
    let out = bean(&["emit", "bean"], &limited, &["--offline"]);
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("inconclusive"));
}

#[test]
fn multiple_missing_helpers_export_as_a_single_importable_theory() {
    let source = include_str!("../examples/plugins/order_updates.bean").replacen(
        "ask orders",
        "ask notify",
        1,
    );
    let out = bean(&["emit", "helper"], &source, &["--offline"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let path = std::env::temp_dir().join(format!("helpers-{}.bean", std::process::id()));
    fs::write(&path, out.stdout).unwrap();
    let imported = source.replacen('\n', &format!("\n  import \"{}\"\n", path.display()), 1);
    let out = bean(&["verdict"], &imported, &[]);
    fs::remove_file(path).unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn infer_one_family_across_callbacks_without_leaking_their_local_names() {
    let source = include_str!("../examples/readers.bean");
    let call = "read_plans (fun x => Fin.last (x + 1)) (fun y => Fin.last (y + 3)) (fun z => Fin.last (z + 5)) 20";
    let out = bean(&["type"], source, &[call]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(String::from_utf8_lossy(&out.stdout).ends_with("Plans (Fin 22) (Fin 24) (Fin 26)\n"));
    let hidden = source
        .replace("Nat -> Nat -> Type", "Nat -> Type")
        .replace("Slots 0 users", "Slots 0")
        .replace("Slots 1 users", "Slots 1")
        .replace("Slots 2 users", "Slots 2");
    for broken in [hidden, source.replace("z + 5", "z + 6")] {
        let out = bean(&["emit", "bean"], &broken, &[]);
        assert!(!out.status.success() && out.stdout.is_empty());
        assert!(String::from_utf8_lossy(&out.stderr).contains("cannot infer 'Slots'"));
    }
}

#[test]
fn a_fair_upload_needs_both_thresholds_to_remain_ready() {
    let source = include_str!("../examples/batch_upload.bean");
    let combined = source
        .replace("size\n    when notes", "size and notes")
        .replace(
            "step (next photos is less than photos and next notes is less than notes)",
            "(photos is 0 and notes is 0)",
        );
    for model in [source, &combined] {
        let out = bean(&["prove"], model, &["--max-k", "1", "--show-proof"]);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let proof = String::from_utf8_lossy(&out.stdout);
        assert!(
            proof.contains("size - photos") && proof.contains("size - notes"),
            "{proof}"
        );
    }
    let unfair = source.replace("fair rule upload", "rule upload");
    let out = bean(&["prove"], &unfair, &["--max-k", "2"]);
    assert!(
        !out.status.success()
            && String::from_utf8_lossy(&out.stderr).contains("repeat steps 1 through 2 forever")
    );

    // Each arrival wipes out the other counter. The first cycle overwrites the initial values.
    let alternate = source
        .replace(
            "increase notes by 1",
            "increase notes by 1\n    set photos to 0",
        )
        .replace(
            "increase photos by 1",
            "increase photos by 1\n    set notes to 0",
        );
    let short = bean(&["emit", "rust"], &alternate, &["--prove", "--max-k", "3"]);
    assert!(!short.status.success() && short.stdout.is_empty());
    assert!(String::from_utf8_lossy(&short.stderr).contains("inconclusive"));
    let out = bean(&["prove"], &alternate, &["--max-k", "4"]);
    let trace = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success() && trace.contains("repeat steps 3 through 4 forever"),
        "{trace}"
    );
}

#[test]
fn offline_search_keeps_the_same_order_through_nested_facts() {
    let source = include_str!("../examples/plugins/delivered_orders.bean");
    let proof = bean(&["emit", "bean"], source, &["--offline"]);
    assert!(
        proof.status.success(),
        "{}",
        String::from_utf8_lossy(&proof.stderr)
    );
    let proof = String::from_utf8(proof.stdout).unwrap();
    assert_eq!(proof.matches("take apart ").count(), 2);
    assert!(!proof.contains("ask "));
    assert!(bean(&["verdict"], &proof, &[]).status.success());

    let helper = bean(&["emit", "helper"], source, &["--offline"]);
    assert!(helper.status.success());
    let rules = String::from_utf8(helper.stdout).unwrap();
    assert!(rules.contains("take apart any fact"));
    let path = std::env::temp_dir().join(format!("delivery-{}.bean", std::process::id()));
    fs::write(&path, rules).unwrap();
    let renamed = source.replace("given order:", "given evidence1:");
    let out = bean(
        &["emit", "bean"],
        &renamed,
        &["--plugin", &format!("delivery={}", path.display())],
    );
    fs::remove_file(path).unwrap();
    assert!(out.status.success());
    assert!(
        String::from_utf8_lossy(&out.stdout).contains("take apart evidence1 as value1 evidence2")
    );

    let wrong_order = source.replace("implies delivered id", "implies delivered (id + 1)");
    let out = bean(&["emit", "bean"], &wrong_order, &["--offline"]);
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("inconclusive: no proof found"));
}

#[test]
fn infer_a_family_of_dependent_functions_and_check_every_call() {
    let source = include_str!("../examples/plan_functions.bean");
    let call = "plans (fun x: Nat => fun y: Nat => Fin.last (x + y + 1)) \
                     (fun a: Nat => fun b: Nat => Fin.last (a + b + 3)) \
                     (fun p: Nat => fun q: Nat => Fin.last (p + q + 5))";
    let out = bean(&["type"], source, &[call]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let types = String::from_utf8(out.stdout).unwrap();
    assert_eq!(types.matches("→ Fin").count(), 3);
    let inconsistent = source.replace("users + 5", "users + 6");
    for out in [
        bean(&["emit", "bean"], &inconsistent, &[]),
        bean(&["emit", "bean"], source, &["--search-budget", "1"]),
    ] {
        assert!(!out.status.success() && out.stdout.is_empty());
        assert!(String::from_utf8_lossy(&out.stderr).contains("inconclusive"));
    }
}

#[test]
fn a_repeating_run_can_grow_without_a_fixed_increment() {
    let source = include_str!("../examples/backoff.bean");
    let prove = |model: &str| bean(&["prove"], model, &["--max-k", "1", "--show-proof"]);
    let decreasing = source
        .replace("delay = start", "delay = -start")
        .replace("less than", "greater than");
    for (model, change) in [
        (source, "delay increases"),
        (decreasing.as_str(), "delay decreases"),
    ] {
        let out = prove(model);
        let trace = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success() && trace.contains("disproved by a repeating fair run"),
            "{trace}"
        );
        assert!(
            trace.contains(change) && !trace.contains("change per repetition"),
            "{trace}"
        );
    }

    let reset = source.replace(
        "  on every run",
        "  fair rule reset\n    when delay is at least 100\n    set delay to 1\n\n  on every run",
    );
    let out = prove(&reset);
    let proof = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success() && proof.contains("delay >= 1") && proof.contains("100 - delay"),
        "{proof}"
    );

    // A passing first step cannot establish the same guard, test or update forever.
    let cutoff = source
        .replace(
            "fair rule retry",
            "rule retry\n    when delay is less than 100",
        )
        .replace("less than delay", "at most delay");
    for model in [
        cutoff,
        source.replace(
            "2 * delay",
            "if delay is less than 100 then 2 * delay else 1",
        ),
        reset.replace("set delay to 1", "set delay to 0"),
    ] {
        let out = prove(&model);
        let diagnostic = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success() && diagnostic.contains("inconclusive"),
            "{model}\n{diagnostic}"
        );
    }
}

#[test]
fn offline_proofs_compute_values_and_functions_from_the_current_claim() {
    let source = include_str!("../examples/plugins/pickup.bean");
    let proof = bean(&["emit", "bean"], source, &["--offline"]);
    assert!(
        proof.status.success(),
        "{}",
        String::from_utf8_lossy(&proof.stderr)
    );
    let proof = String::from_utf8(proof.stdout).unwrap();
    assert!(proof.contains("choose locker order") && proof.contains("choose last + 1"));
    assert!(proof.contains("choose fun ") && !proof.contains("ask "));
    assert!(bean(&["verdict"], &proof, &[]).status.success());

    let rules = bean(&["emit", "helper"], source, &["--offline"]);
    assert!(
        rules.status.success(),
        "{}",
        String::from_utf8_lossy(&rules.stderr)
    );
    let helper = String::from_utf8(rules.stdout).unwrap();
    assert_eq!(helper.matches("choose ").count(), 1);
    assert!(helper.contains("choose any value"));
    let path = std::env::temp_dir().join(format!("pickup-{}.bean", std::process::id()));
    fs::write(&path, helper).unwrap();
    let changed = source
        .replace("locker", "storage")
        .replace("order", "input1")
        .replace("+ 1", "+ 4");
    let out = bean(
        &["emit", "bean"],
        &changed,
        &["--plugin", &format!("pickup={}", path.display())],
    );
    fs::remove_file(path).unwrap();
    let proof = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success()
            && proof.contains("choose storage input1")
            && proof.contains("choose last + 4"),
        "{proof}"
    );
    assert!(bean(&["verdict"], &proof, &[]).status.success());

    let impossible = source.replace(
        "issue count is count + 1",
        "issue count is count + 1 and issue count is count",
    );
    for out in [
        bean(&["emit", "bean"], &impossible, &["--offline"]),
        bean(
            &["emit", "helper"],
            source,
            &["--offline", "--search-budget", "1"],
        ),
    ] {
        assert!(!out.status.success() && out.stdout.is_empty());
        assert!(String::from_utf8_lossy(&out.stderr).contains("inconclusive"));
    }
}

fn find_seat_rows(total: u64, proof: &str) -> String {
    let (definition, _) = include_str!("../examples/seat_rows.bean")
        .split_once("  law ")
        .unwrap();
    format!("{definition}  law find_rows\n    then there is count: Nat, seats count is {total}\n    {proof}")
}

#[test]
fn exported_helpers_keep_a_supplied_witness_when_search_cannot_reconstruct_it() {
    let source = "theory Example
  law example
    then there is count: Nat, count * count is 1764
    ask number";
    let helper = "helper number
  for a witness
    choose 42
  for any goal
    arithmetic";
    let path = std::env::temp_dir().join(format!("number-{}.bean", std::process::id()));
    fs::write(&path, helper).unwrap();
    let binding = format!("number={}", path.display());
    let export = |theory: &str| bean(&["emit", "helper"], theory, &["--plugin", &binding]);
    let square = export(source);
    let tournament =
        export(&source.replace("count * count is 1764", "count * count - count is 1722"));
    let fallback = export(&find_seat_rows(903, "ask number"));
    fs::remove_file(path).unwrap();
    assert!(
        square.status.success()
            && String::from_utf8_lossy(&square.stdout).contains("choose any value")
    );
    assert!(
        tournament.status.success()
            && String::from_utf8_lossy(&tournament.stdout).contains("choose any value")
    );
    assert!(
        fallback.status.success()
            && String::from_utf8_lossy(&fallback.stdout).contains("choose 42")
    );
}

#[test]
fn next_state_progress_needs_a_real_arrival_and_fairness() {
    let source = include_str!("../examples/retry_threshold.bean");
    let prove = |model: &str| bean(&["prove"], model, &["--max-k", "1", "--show-proof"]);
    for (model, rank) in [
        (source.to_owned(), "limit - delay"),
        (
            source.replace("at least limit", "at least 100"),
            "100 - delay",
        ),
    ] {
        let out = prove(&model);
        assert!(
            out.status.success() && String::from_utf8_lossy(&out.stdout).contains(rank),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    for (model, failure) in [
        (source.replace("fair rule", "rule"), "stutter ->"),
        (
            source
                .replace("always eventually", "eventually")
                .replace("at least limit", "start"),
            "delay increases",
        ),
        (source.replace("at least limit", "delay"), "delay increases"),
    ] {
        let out = prove(&model);
        let trace = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success() && trace.contains("disproved") && trace.contains(failure),
            "{trace}"
        );
    }
}

#[test]
fn offline_returns_need_a_witness_in_both_branches() {
    let source = include_str!("../examples/plugins/returns.bean");
    let result = bean(&["emit", "bean"], source, &["--offline"]);
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    let proof = String::from_utf8(result.stdout).unwrap();
    assert!(proof.contains("take apart receipt as left1 or right1"));
    assert!(bean(&["verdict"], &proof, &[]).status.success());
    let partial = proof.split("    take apart right1").next().unwrap();
    assert!(!bean(&["verdict"], partial, &[]).status.success());
    let leaked = proof.replace("take apart right1", "take apart left1");
    assert!(!bean(&["verdict"], &leaked, &[]).status.success());

    let rules = bean(&["emit", "helper"], source, &["--offline"]);
    assert!(rules.status.success());
    let helper = String::from_utf8(rules.stdout).unwrap();
    assert!(helper.contains("take apart any fact"));
    let helper = helper
        .lines()
        .map(|line| format!("  {line}\n"))
        .collect::<String>();
    let renamed = source
        .replace("receipt", "left1")
        .replacen('\n', &format!("\n{helper}"), 1);
    assert!(bean(&["verdict"], &renamed, &[]).status.success());
    let broken = renamed.replace("shipped id or accepted id", "shipped id");
    let out = bean(&["emit", "bean"], &broken, &[]);
    assert!(out.stdout.is_empty() && !out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("inconclusive"));
}

#[test]
fn a_status_update_preserves_counts_but_cannot_replace_a_fair_exit() {
    let source = include_str!("../examples/drain_jobs.bean");
    let monitored = format!(
        "{source}
  rule heartbeat
    must run eventually
    running becomes running

  rule check a pair
    waiting and running become running and waiting"
    );
    let out = bean(&["prove"], &monitored, &["--show-proof"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(bean(&["check"], &monitored, &["--param", "jobs=4"])
        .status
        .success());
    let stuck = monitored.replace(
        "    must run eventually\n    running becomes done",
        "    running becomes done",
    );
    let out = bean(&["verdict"], &stuck, &["--max-k", "2"]);
    let trace = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success()
            && trace.contains("step 2: heartbeat")
            && trace.contains("repeat steps 2 through 2 forever"),
        "{trace}"
    );
}

#[test]
fn symbolic_progress_failure_selects_a_size_where_the_pair_rule_can_run() {
    let source = "population Blocked pair
  group jobs of any size
  states waiting, stuck, done
  start with waiting
  everyone else waiting
  rule finish
    must run eventually
    waiting becomes done
  rule collide
    waiting and waiting become stuck and stuck
  eventually everyone stays done";
    assert!(bean(&["check"], source, &["--param", "jobs=1"])
        .status
        .success());
    let out = bean(&["emit", "typescript"], source, &["--max-k", "1"]);
    let trace = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(
        trace.contains("jobs = 2")
            && trace.contains("step 1: collide")
            && trace.contains("stutter forever"),
        "{trace}"
    );
    let finite = bean(&["check"], source, &["--param", "jobs=2"]);
    assert!(
        !finite.status.success() && String::from_utf8_lossy(&finite.stderr).contains("stuck = 2")
    );
}

#[cfg(unix)]
#[test]
fn a_plugin_host_gets_literal_arguments_and_its_proof_is_checked() {
    let path = std::env::temp_dir().join(format!("bean helper {}.txt", std::process::id()));
    fs::write(&path, "use receipt\n").unwrap();
    let file = format!("matching_fact={}", path.display());
    let source = include_str!("../examples/plugins/receipt.bean");
    let args = [
        "--host-arg",
        "matching_fact=-c",
        "--plugin-host",
        "matching_fact=/bin/sh",
        "--host-arg",
        r#"matching_fact=[ "$0" = 'a = $b' ] && /bin/cat >/dev/null && /bin/cat "$1""#,
        "--host-arg",
        "matching_fact=a = $b",
        "--plugin",
        &file,
    ];
    let out = bean(&["emit", "bean"], source, &args);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let proof = String::from_utf8(out.stdout).unwrap();
    assert!(proof.contains("use receipt") && !proof.contains("ask "));
    assert!(bean(&["verdict"], &proof, &[]).status.success());

    fs::write(&path, "").unwrap();
    let open = bean(&["verdict"], source, &args);
    assert!(String::from_utf8_lossy(&open.stderr).contains("inconclusive"));
    let broken = source.replace("given receipt: paid", "");
    let out = bean(&["emit", "bean"], &broken, &args);
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("counterexample: paid = False"));

    fs::write(&path, "use paid\n").unwrap();
    let out = bean(&["emit", "bean"], source, &args);
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("type mismatch"));
    let out = bean(&["verdict", "--offline"], source, &args);
    assert!(String::from_utf8_lossy(&out.stderr).contains("cannot run executable plugins"));
    fs::remove_file(path).unwrap();
}

#[test]
fn plugin_hosts_require_an_unambiguous_executable_binding() {
    let source = include_str!("../examples/plugins/receipt.bean");
    let plugin = "matching_fact=examples/plugins/MatchingFact.lean";
    let host = "matching_fact=lean";
    for (args, reason) in [
        (vec!["--plugin-host", host], "requires --plugin "),
        (
            vec!["--plugin", plugin, "--host-arg", "matching_fact=--run"],
            "requires --plugin-host",
        ),
        (
            vec![
                "--plugin",
                plugin,
                "--plugin-host",
                host,
                "--plugin-host",
                host,
            ],
            "duplicate host",
        ),
        (
            vec![
                "--plugin",
                "matching_fact=examples/plugins/matching_fact.bean",
                "--plugin-host",
                host,
            ],
            "cannot use a host",
        ),
    ] {
        let out = bean(&["emit", "bean"], source, &args);
        assert!(!out.status.success() && out.stdout.is_empty());
        assert!(String::from_utf8_lossy(&out.stderr).contains(reason));
    }
}

#[test]
fn failed_search_checks_the_original_law_before_reporting_a_counterexample() {
    let law = "theory Checkout
  law keep_one_spare
    for any stock: Nat
    for any ordered: Nat
    given enough: ordered is at most stock
    given minimum: ordered is at least 250
    then ordered + 1 is at most stock
    search
      solve";
    for out in [
        bean(&["verdict"], law, &[]),
        bean(
            &["verdict"],
            &law.replace("search\n      solve", "arithmetic"),
            &[],
        ),
        bean(
            &["emit", "bean"],
            &law.replace("search\n      solve", "ask checkout"),
            &["--offline"],
        ),
    ] {
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && out.stdout.is_empty());
        assert!(
            error.contains("counterexample: stock = 250, ordered = 250"),
            "{error}"
        );
        assert!(!error.contains("inconclusive"));
    }
    let fixed = law.replace("ordered is at most stock", "ordered is less than stock");
    assert!(bean(&["verdict"], &fixed, &[]).status.success());

    // The square is at least its side. A zero square also contradicts
    // the minimum order, regardless of the unbounded stock level.
    for proved in [
        law.replace(
            "ordered + 1 is at most stock",
            "ordered * ordered is at least ordered",
        ),
        law.replace(
            "given enough: ordered is at most stock",
            "given enough: ordered * ordered is 0",
        ),
    ] {
        let out = bean(&["emit", "bean"], &proved, &["--offline"]);
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let proof = String::from_utf8(out.stdout).unwrap();
        assert!(bean(&["verdict"], &proof, &["--offline"]).status.success());
    }

    // A failed proof branch cannot refute a true law.
    for open in [
        fixed.replace("solve", "assumption"),
        law.replace(
            "then ordered + 1 is at most stock",
            "then False or True\n    left",
        ),
    ] {
        let out = bean(&["emit", "bean"], &open, &[]);
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && out.stdout.is_empty(), "{open}");
        assert!(
            error.contains("inconclusive") && !error.contains("counterexample"),
            "{error}"
        );
    }
}

#[test]
fn choose_numbers_from_bounds_and_recheck_them_against_the_entire_law() {
    let source = include_str!("../examples/plugins/tickets.bean");
    let out = bean(&["emit", "bean"], source, &["--offline"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let proof = String::from_utf8(out.stdout).unwrap();
    assert!(
        proof.contains("choose 34") && proof.contains("choose last + 1"),
        "{proof}"
    );
    assert!(proof.contains("choose 6\n    choose 3"), "{proof}");
    assert!(bean(&["verdict"], &proof, &[]).status.success());
    assert!(
        !bean(&["verdict"], &proof.replace("choose 34", "choose 33"), &[])
            .status
            .success()
    );

    let impossible = source.replace("at most 102", "at most 101");
    let out = bean(&["emit", "helper"], &impossible, &["--offline"]);
    let why = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(
        why.contains("no natural number") && !why.contains("inconclusive"),
        "{why}"
    );

    let bad_split = source.replace("children is 9", "children is 10");
    let out = bean(&["verdict"], &bad_split, &["--offline"]);
    let why = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success() && why.contains("no natural number"),
        "{why}"
    );

    let wrong = source.replace(
        "ticket is greater than last and ticket is at most last + 1",
        "ticket is less than last",
    );
    let out = bean(&["verdict"], &wrong, &["--offline"]);
    let why = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success() && why.contains("counterexample: last = 0"),
        "{why}"
    );

    let nonsquare = source.replace(
        "3 * packs is greater than 100 and 3 * packs is at most 102",
        "packs * packs is 2",
    );
    let out = bean(&["emit", "bean"], &nonsquare, &["--offline"]);
    let why = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(
        why.contains("law disproved") && why.contains("no natural number"),
        "{why}"
    );
}

#[test]
fn natural_recursion_computes_and_checks_all_branches_without_a_host() {
    let source = include_str!("../examples/seat_rows.bean");
    let result = bean(&["verdict"], source, &["--show-proof"]);
    let proof = String::from_utf8_lossy(&result.stdout);
    assert!(result.status.success() && proof.contains("Bean verified 4 laws"));
    assert!(
        proof.contains("2 * seats rows = rows * (rows + 1)"),
        "{proof}"
    );
    for (term, expected) in [("seats 0", "0"), ("seats 10", "55")] {
        let out = bean(&["run"], source, &[term]);
        assert!(out.status.success());
        assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), expected);
    }
    for (bad, expected) in [
        (
            source.replace("seats previous +", "seats rows +"),
            "direct child",
        ),
        (
            source.replace("      zero => 0\n", ""),
            "Missing cases: zero",
        ),
        (
            source.replace("zero => 0", "zero => 0\n      zero => 1"),
            "duplicate match case",
        ),
        (source.replace("+ (previous + 1)", "+ previous"), "add_row"),
    ] {
        for cmd in [&["verdict"][..], &["emit", "lean"], &["emit", "rocq"]] {
            let out = bean(cmd, &bad, &[]);
            let error = String::from_utf8_lossy(&out.stderr);
            assert!(
                !out.status.success() && out.stdout.is_empty() && error.contains(expected),
                "{cmd:?}: {error}"
            );
        }
    }
}

#[test]
fn theory_arithmetic_respects_truncated_subtraction_and_polynomial_limits() {
    let refund = "theory Refund
  law refunded
    for any paid: Nat
    for any used: Nat
    given room: used is at most paid
    then paid - used + used is paid
    arithmetic";
    assert!(bean(&["verdict"], refund, &[]).status.success());
    let broken = refund.replace("    given room: used is at most paid\n", "");
    let out = bean(&["emit", "rocq"], &broken, &[]);
    let error = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(
        error.contains("counterexample: paid = 0, used = 1"),
        "{error}"
    );

    let square = "theory Square
  law area
    for any a: Nat
    for any b: Nat
    then (a + b) * (a + b) is a * a + 2 * a * b + b * b
    solve";
    assert!(bean(&["verdict"], square, &[]).status.success());
    let huge = vec!["(a + b)"; 10].join(" * ");
    let false_law = square.replace(
        "(a + b) * (a + b) is a * a + 2 * a * b + b * b",
        &format!("{huge} is 0"),
    );
    assert!(!bean(&["verdict"], &false_law, &[]).status.success());
}

#[test]
fn rocq_replays_checked_theories_and_missing_helpers_offline() {
    for source in [
        include_str!("../examples/seat_rows.bean"),
        include_str!("../examples/typed_proofs.bean"),
        include_str!("../examples/review_queue.bean"),
        include_str!("../examples/paired_counters.bean"),
        include_str!("../examples/proof_search.bean"),
        include_str!("../examples/plugins/tickets.bean"),
    ] {
        let out = bean(&["emit", "rocq"], source, &["--offline"]);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let text = String::from_utf8_lossy(&out.stdout);
        let count = source.matches("\n  law ").count();
        assert_eq!(text.matches("Theorem ").count(), count);
        assert_eq!(text.matches("Print Assumptions ").count(), count);
        for forbidden in ["Admitted", "Axiom ", "ask ", "sorry"] {
            assert!(!text.contains(forbidden));
        }
    }
}

#[test]
fn temporal_proofs_trace_thresholds_back_through_updates() {
    let rotation = include_str!("../examples/rotation.bean");
    let limited = bean(&["prove"], rotation, &["--max-k", "1"]);
    assert!(!limited.status.success());
    assert!(String::from_utf8_lossy(&limited.stderr).contains("inconclusive"));
    let pipeline = include_str!("../examples/delayed.bean")
        .replace("to seconds", "to seconds + 1")
        .replace("to delay", "to delay + 1")
        .replace("ready is 1", "ready is 3");
    let countdown = rotation
        .replace("phase = 0", "phase = 4")
        .replace(
            "phase is 4 then 0 else phase + 1",
            "phase is 0 then 4 else phase - 1",
        )
        .replace("phase is 3", "phase is 1");
    for model in [rotation, &pipeline, &countdown] {
        let out = bean(&["prove"], model, &["--max-k", "3", "--show-proof"]);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(String::from_utf8_lossy(&out.stdout).contains("no violating fair cycle"));
        let unfair = model.replace("fair rule", "rule");
        let out = bean(&["prove"], &unfair, &["--max-k", "3"]);
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success() && error.contains("stutter forever at step 0"),
            "{error}"
        );
    }
}

#[test]
fn matching_a_natural_number_refines_the_length_of_the_result() {
    let source = "theory Pack tickets
  data Pack (T : Type) : Nat -> Type
    empty : Pack T 0
    add (n : Nat) (item : T) (rest : Pack T n) : Pack T (n + 1)

  function copies
    takes count: Nat
    takes ticket: Nat
    returns Pack Nat count
    match count
      zero => Pack.empty
      one more than previous => Pack.add previous ticket (copies previous ticket)

  law two_tickets
    then copies 2 7 is Pack.add 1 7 (Pack.add 0 7 Pack.empty)
    by definition";
    let wrong = source.replace(
        "Pack.add previous ticket (copies previous ticket)",
        "Pack.empty",
    );
    for cmd in [&["verdict"][..], &["emit", "lean"], &["emit", "rocq"]] {
        assert!(bean(cmd, source, &[]).status.success());
        let out = bean(cmd, &wrong, &[]);
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success() && out.stdout.is_empty() && error.contains("type mismatch"),
            "{cmd:?}: {error}"
        );
    }
}

#[test]
fn offline_induction_replays_and_transfers_to_a_different_function() {
    let source = include_str!("../examples/plugins/square_garden.bean");
    let proof = bean(&["emit", "bean"], source, &["--offline"]);
    let text = String::from_utf8_lossy(&proof.stdout);
    assert!(proof.status.success() && text.contains("prove by induction on side using tiles"));
    assert!(text.contains("one more than previous") && !text.contains("ask gardener"));
    assert!(bean(&["verdict"], &text, &[]).status.success());

    let helper = bean(&["emit", "helper"], source, &["--offline"]);
    let rules = String::from_utf8_lossy(&helper.stdout);
    assert!(helper.status.success() && rules.contains("try induction"));
    let other = include_str!("../examples/seat_rows.bean");
    let start = other.find("    induct on rows").unwrap();
    let end = other.find("  law seats_left").unwrap();
    let other = format!("{}    ask gardener\n\n{}", &other[..start], &other[end..]);
    let helper = rules
        .lines()
        .map(|line| format!("  {line}\n"))
        .collect::<String>();
    let other = other.replacen('\n', &format!("\n{helper}"), 1);
    let out = bean(&["verdict"], &other, &["--show-proof"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(String::from_utf8_lossy(&out.stdout).contains("prove by induction on rows using seats"));

    for broken in [
        source.replace("zero => 0", "zero => 1"),
        source.replace("2 * previous", "3 * previous"),
    ] {
        let out = bean(&["emit", "rocq"], &broken, &["--offline"]);
        assert!(!out.status.success() && out.stdout.is_empty());
    }
}

#[test]
fn a_growing_rewrite_cannot_hide_a_shorter_proof() {
    let source = include_str!("../examples/repeated_checks.bean");
    let unlimited = ["--search-budget", "unlimited", "--timeout-ms", "unlimited"];
    for options in [&[][..], &unlimited] {
        let out = bean(&["emit", "bean"], source, options);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let proof = String::from_utf8(out.stdout).unwrap();
        assert!(proof.contains("rewrite stable\n    assumption"), "{proof}");
        assert!(bean(&["verdict"], &proof, &[]).status.success());
    }
    // With no further branches to try, an unlimited search must still finish.
    let open = source.replace("      rewrite any equality\n", "");
    let out = bean(&["emit", "bean"], &open, &unlimited);
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("inconclusive: no proof found"));

    for values in [["unlimited", "1"], ["1", "unlimited"]] {
        let out = bean(
            &["verdict"],
            source,
            &["--timeout-ms", values[0], "--timeout-ms", values[1]],
        );
        assert!(!out.status.success());
        assert!(String::from_utf8_lossy(&out.stderr).contains("give --timeout-ms only once"));
    }
}

#[test]
fn enumerating_numbers_checks_the_witness_and_shares_one_budget_across_passes() {
    let source = include_str!("../examples/square_layout.bean");
    let proof = bean(&["emit", "bean"], source, &[]);
    assert!(proof.status.success());
    let text = String::from_utf8(proof.stdout).unwrap();
    assert!(text.contains("choose 17\n    by definition"), "{text}");
    assert!(
        !bean(&["verdict"], &text.replace("choose 17", "choose 16"), &[])
            .status
            .success()
    );

    // Recursive functions still use enumeration. The first solution is also 17.
    let fallback = find_seat_rows(153, "search\n      try every number\n      by definition");
    let full = bean(&["emit", "bean"], &fallback, &[]);
    assert!(full.status.success() && String::from_utf8_lossy(&full.stdout).contains("choose 17"));
    // 40 attempts cover a single pass through 0..17, but not the earlier passes as well.
    let short = bean(
        &["emit", "lean"],
        &fallback,
        &["--search-budget", "40", "--timeout-ms", "unlimited"],
    );
    assert!(!short.status.success() && short.stdout.is_empty());
    assert!(String::from_utf8_lossy(&short.stderr).contains("search budget exhausted"));
    let missing = source.replace("289", "290");
    let out = bean(
        &["emit", "rocq"],
        &missing,
        &["--search-budget", "unlimited", "--timeout-ms", "2000"],
    );
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("no natural number"));

    let hinted = source.replace("try every number", "choose any value");
    let out = bean(
        &["emit", "bean"],
        &hinted,
        &["--search-budget", "unlimited"],
    );
    assert!(out.status.success() && String::from_utf8_lossy(&out.stdout).contains("choose 17"));
    let impossible = source.replace("side * side is 289", "side + side is 289");
    let out = bean(
        &["verdict"],
        &impossible,
        &["--search-budget", "unlimited", "--timeout-ms", "2000"],
    );
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("no natural number"));
}

#[cfg(unix)]
#[test]
fn shared_library_plugins_respect_offline_and_explicit_hosts() {
    let source = include_str!("../examples/plugins/receipt.bean");
    let file = std::env::temp_dir().join(format!("bean-library-{}.so", std::process::id()));
    fs::write(&file, "/bin/cat >/dev/null\necho 'use receipt'\n").unwrap();
    let binding = format!("matching_fact={}", file.display());
    let out = bean(&["emit", "bean"], source, &["--plugin", &binding]);
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("native helper"));
    let offline = bean(&["verdict"], source, &["--plugin", &binding, "--offline"]);
    assert!(!offline.status.success());
    assert!(String::from_utf8_lossy(&offline.stderr).contains("cannot run executable plugins"));
    let hosted = bean(
        &["verdict"],
        source,
        &[
            "--plugin",
            &binding,
            "--plugin-host",
            "matching_fact=/bin/sh",
        ],
    );
    fs::remove_file(file).unwrap();
    assert!(
        hosted.status.success(),
        "{}",
        String::from_utf8_lossy(&hosted.stderr)
    );
}

#[test]
fn polynomial_witnesses_are_checked_without_counting_up_to_the_answer() {
    let source = include_str!("../examples/square_layout.bean");
    for (condition, expected) in [
        ("side * side is 18446744065119617025", "4294967295"),
        (
            "side * side is 340282366920938463463374607431768211456",
            "18446744073709551616",
        ),
        (
            "side is greater than 18446744073709551615",
            "18446744073709551616",
        ),
        (
            "(side + 1) * (side + 1) * (side + 1) is 1000000000000000000",
            "999999",
        ),
        ("side * side is 3 or side * side is 289", "17"),
        (
            "side * side is greater than 289 and side * side is at most 324",
            "18",
        ),
        ("side * side * 0 is 0", "0"),
        ("side * side - side is 272", "17"),
        ("side * side is side + 1722", "42"),
        ("(side - 3) * (15 - side) is 32", "7"),
        ("side * side + 16 is 8 * side", "4"),
        ("side * side - side is 18446744069414584320", "4294967296"),
    ] {
        let theory = source
            .replace("side * side is 289", condition)
            .replace("by definition", "solve");
        let out = bean(
            &["emit", "bean"],
            &theory,
            &["--offline", "--search-budget", "2"],
        );
        assert!(
            out.status.success(),
            "{condition}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let proof = String::from_utf8(out.stdout).unwrap();
        assert!(proof.contains(&format!("choose {expected}\n")));
        assert!(bean(&["verdict"], &proof, &["--offline"]).status.success());
    }
    for condition in [
        "side * side is 18446744073709551615",
        "side * side * 0 is 1",
        "side * side is greater than 289 and side * side is less than 324",
        "side * side is 2 or side * side is 3",
        "side * side - side is 18446744073709551615 * 18446744073709551615",
        "side * side - side is 273",
        "side * side + 17 is 8 * side",
        "(side - 3) * (15 - side) is 37",
    ] {
        let theory = source.replace("side * side is 289", condition);
        let out = bean(&["emit", "bean"], &theory, &["--search-budget", "2"]);
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && out.stdout.is_empty());
        assert!(error.contains("law disproved"), "{condition}: {error}");
    }
    // A witness alone does not justify an invalid proof step.
    let theory = source.replace(
        "side * side is 289",
        "side is greater than 18446744073709551615",
    );
    let out = bean(&["emit", "bean"], &theory, &["--search-budget", "50"]);
    let error = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(
        error.contains("inconclusive") && !error.contains("disproved"),
        "{error}"
    );
}

#[test]
fn garden_dimensions_are_found_or_ruled_out_without_an_external_solver() {
    let source = include_str!("../examples/plugins/garden_layout.bean");
    let proof = bean(&["emit", "bean"], source, &["--offline"]);
    assert!(
        proof.status.success(),
        "{}",
        String::from_utf8_lossy(&proof.stderr)
    );
    let proof = String::from_utf8(proof.stdout).unwrap();
    assert!(proof.contains("choose 17\n    choose 23"), "{proof}");
    assert!(bean(&["verdict"], &proof, &[]).status.success());
    assert!(
        !bean(&["verdict"], &proof.replace("choose 23", "choose 24"), &[])
            .status
            .success()
    );

    let impossible = source.replace("391", "392");
    let out = bean(
        &["emit", "lean"],
        &impossible,
        &[
            "--offline",
            "--search-budget",
            "unlimited",
            "--timeout-ms",
            "2000",
        ],
    );
    let why = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(
        why.contains("law disproved") && why.contains("no natural number"),
        "{why}"
    );

    // A bound under 'or' or on a product with a zero factor is not global.
    for condition in [
        "(x is at most 2 and x * x is 2) or x * x - x is 1722",
        "x * 0 is 0 and x * x - x is 1722",
    ] {
        let theory = format!(
            "theory Test\n  law test\n    then there is x: Nat, {condition}\n    ask layout"
        );
        let out = bean(&["emit", "bean"], &theory, &["--offline"]);
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success() || error.contains("inconclusive"),
            "{error}"
        );
        assert!(!error.contains("disproved"));
    }
}

#[cfg(unix)]
#[test]
fn solver_output_supplies_only_numbers_and_must_pass_replay() {
    use std::os::unix::fs::PermissionsExt;
    let source = include_str!("../examples/plugins/garden_layout.bean");
    let file = std::env::temp_dir().join(format!("bean-smt-{}", std::process::id()));
    let binding = format!("layout={}", file.display());
    let run = |reply: &str, status: i32| {
        let script =
            format!("#!/bin/sh\n/bin/cat >/dev/null\nprintf '%s\\n' '{reply}'\nexit {status}\n");
        fs::write(&file, script).unwrap();
        fs::set_permissions(&file, fs::Permissions::from_mode(0o700)).unwrap();
        bean(
            &["emit", "bean"],
            source,
            &["--plugin-protocol", "layout=smtlib", "--plugin", &binding],
        )
    };
    let correct = "sat\n((w1 23)\n (w0 17))";
    let out = run(correct, 0);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let proof = String::from_utf8(out.stdout).unwrap();
    assert!(
        proof.contains("choose 17\n    choose 23\n    solve"),
        "{proof}"
    );
    for (reply, status, expected) in [
        ("sat ((w0 16) (w1 24))", 0, "could not prove"),
        ("unsat", 0, "inconclusive"),
        ("unknown", 0, "inconclusive"),
        ("sat", 0, "inconclusive"),
        ("sat ((w0 17) (w0 23))", 0, "inconclusive"),
        ("sat ((w0 17) (w2 23))", 0, "inconclusive"),
        ("sat ((w0 17) (w1 -23))", 0, "inconclusive"),
        ("sat ((w0 17) (w1 18446744073709551616))", 0, "inconclusive"),
        ("sat ((w0 17) (w1 23))\nsolve", 0, "inconclusive"),
        (correct, 1, "exit status"),
    ] {
        let out = run(reply, status);
        let why = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && out.stdout.is_empty(), "{reply}");
        assert!(
            why.contains(expected) && !why.contains("disproved"),
            "{reply}: {why}"
        );
    }
    for (extra, expected) in [
        (vec!["--offline"], "cannot run executable plugins"),
        (vec!["--plugin-protocol", "layout=cvc5"], "already has"),
        (vec!["--plugin-host", "layout=/bin/sh"], "already has"),
        (vec!["--plugin-entry", "layout=root:f64"], "already has"),
    ] {
        let mut options = vec!["--plugin", &binding, "--plugin-protocol", "layout=z3"];
        options.extend(extra);
        let out = bean(&["verdict"], source, &options);
        assert!(!out.status.success() && String::from_utf8_lossy(&out.stderr).contains(expected));
    }
    fs::remove_file(file).unwrap();
}

#[test]
fn the_tournament_has_a_checked_witness_and_a_verified_impossibility() {
    let source = include_str!("../examples/plugins/tournament.bean");
    let proof = bean(&["emit", "bean"], source, &["--offline"]);
    assert!(proof.status.success());
    assert!(String::from_utf8_lossy(&proof.stdout).contains("choose 42"));
    let impossible = source.replace("1722", "1723");
    let out = bean(
        &["emit", "bean"],
        &impossible,
        &[
            "--offline",
            "--search-budget",
            "unlimited",
            "--timeout-ms",
            "2000",
        ],
    );
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("no natural number"));

    let universal = "theory Tournament
  law impossible_schedule
    for any count: Nat
    then count * count - count is not 1723
    solve";
    assert!(bean(&["verdict"], universal, &[]).status.success());
    let false_law = universal.replace("1723", "1722");
    let bad = bean(&["emit", "bean"], &false_law, &[]);
    assert!(!bad.status.success() && bad.stdout.is_empty());
    assert!(String::from_utf8_lossy(&bad.stderr).contains("counterexample: count = 42"));
    let restricted = false_law.replace(
        "    then",
        "    given small: count is less than 42\n    then",
    );
    assert!(bean(&["verdict"], &restricted, &[]).status.success());
    let allowed = restricted.replace("less than 42", "at most 42");
    let out = bean(&["verdict"], &allowed, &[]);
    assert!(!out.status.success() && String::from_utf8_lossy(&out.stderr).contains("count = 42"));
}

#[test]
fn large_polynomial_cuts_do_not_wrap_around_the_literal_limit() {
    let source = include_str!("../examples/square_layout.bean");
    let large = source.replace("side * side is 289", "side - 18446744073709551615 is 7");
    let out = bean(&["emit", "bean"], &large, &["--search-budget", "5"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let proof = String::from_utf8(out.stdout).unwrap();
    assert!(proof.contains("choose 18446744073709551622"), "{proof}");
    assert!(bean(&["verdict"], &proof, &[]).status.success());
    let wrong = proof.replace("18446744073709551622", "6");
    assert!(!bean(&["verdict"], &wrong, &[]).status.success());
}

#[test]
fn product_and_square_bounds_work_without_an_explicit_upper_limit() {
    let source = include_str!("../examples/plugins/packaging.bean");
    let proof = bean(&["emit", "bean"], source, &["--offline"]);
    assert!(
        proof.status.success(),
        "{}",
        String::from_utf8_lossy(&proof.stderr)
    );
    let proof = String::from_utf8(proof.stdout).unwrap();
    assert!(proof.contains("choose 17\n    choose 23"));
    assert!(proof.contains("choose 5\n    choose 12"));
    assert!(bean(&["verdict"], &proof, &[]).status.success());

    let prime = source.replace("391", "397");
    let out = bean(&["emit", "bean"], &prime, &["--offline"]);
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("no natural number"));

    for wrong in [
        "rows is 18",
        "rows is 17 and columns is 22",
        "rows is less than 17 or columns is greater than 23",
    ] {
        let changed = source.replace("rows is 17", wrong);
        let out = bean(&["emit", "bean"], &changed, &["--offline"]);
        assert!(!out.status.success() && out.stdout.is_empty());
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(
            error.contains("counterexample: rows = 17, columns = 23"),
            "{error}"
        );
    }
}

#[test]
fn remainders_prove_unbounded_laws_and_matching_residues_require_real_values() {
    let source = include_str!("../examples/plugins/remainders.bean");
    let checked = bean(&["verdict"], source, &["--offline"]);
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );
    for (offset, expected) in [
        ("2", "counterexample: width = 1, height = 1, groups = 0"),
        (
            "402",
            "counterexample: width = 15, height = 15, groups = 12",
        ),
    ] {
        let wrong = source.replace("groups + 3", &format!("groups + {offset}"));
        let out = bean(&["emit", "bean"], &wrong, &["--offline"]);
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && out.stdout.is_empty());
        assert!(error.contains(expected), "{error}");
    }

    let layout = "theory Tiles
  law find_a_layout
    then there is width: Nat, there is height: Nat, there is groups: Nat, width * width + height * height is 4 * groups + 3
    ask layout";
    let out = bean(&["emit", "bean"], layout, &["--offline"]);
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("no natural number"));
    let possible = layout.replace("groups + 3", "groups + 2");
    let proof = bean(&["emit", "bean"], &possible, &["--offline"]);
    assert!(proof.status.success());
    assert!(
        bean(&["verdict"], &String::from_utf8(proof.stdout).unwrap(), &[])
            .status
            .success()
    );
}

#[test]
fn large_counterexamples_are_checked_without_narrowing_to_machine_integers() {
    let source = "theory Limits
  law more_than_a_literal
    for any width: Nat
    for any height: Nat
    then width + height is not 18446744073709551615 + 18446744073709551615 + 1
    solve";
    let out = bean(&["verdict"], source, &["--offline"]);
    let why = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success() && why.contains("width = 36893488147419103231, height = 0"),
        "{why}"
    );

    let huge = "340282366920938463463374607431768211456";
    let equality = format!(
        "theory Totals
  law over_128_bits
    for any total: Nat
    given above: total is greater than 18446744073709551615
    then total is not {huge}
    solve"
    );
    let out = bean(&["verdict"], &equality, &[]);
    let why = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success() && why.contains(&format!("total = {huge}")),
        "{why}"
    );
    let impossible = equality.replace("greater than", "less than");
    assert!(bean(&["verdict"], &impossible, &[]).status.success());
}

#[test]
fn square_proofs_reject_false_and_strict_versions() {
    let source = include_str!("../examples/plugins/squares.bean");
    assert!(bean(&["verdict"], source, &["--offline"]).status.success());
    for (from, to) in [
        ("2 * width", "3 * width"),
        ("is at least", "is greater than"),
        ("a * c + b * d", "a * c + b * d + 1"),
    ] {
        let wrong = source.replace(from, to);
        let out = bean(&["emit", "bean"], &wrong, &["--offline"]);
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success() && out.stdout.is_empty() && error.contains("counterexample:"),
            "{error}"
        );
    }
}

#[test]
fn joint_remainders_use_one_assignment_for_all_equations() {
    let source = "theory Packing
  law leftovers
    for any side: Nat
    for any boxes: Nat
    for any pairs: Nat
    given packed: side * side is 4 * boxes + 1
    then side is not 2 * pairs
    solve";
    assert!(bean(&["verdict"], source, &[]).status.success());
    let wrong = source.replace("boxes + 1", "boxes");
    let out = bean(&["verdict"], &wrong, &[]);
    assert!(
        !out.status.success()
            && String::from_utf8_lossy(&out.stderr).contains("side = 0, boxes = 0, pairs = 0")
    );
    let existential = "theory Packing
  law leftovers
    then there is side: Nat, there is groups: Nat, there is pairs: Nat, side * side is 4 * groups + 1 and side is 2 * pairs
    ask layout";
    let out = bean(&["verdict"], existential, &["--offline"]);
    assert!(
        !out.status.success() && String::from_utf8_lossy(&out.stderr).contains("no natural number")
    );
    let possible = existential.replace("and side", "or side");
    assert!(bean(&["verdict"], &possible, &["--offline"])
        .status
        .success());
}

#[test]
fn a_border_witness_works_for_every_rectangle_and_replays_offline() {
    let source = include_str!("../examples/plugins/border.bean");
    let out = bean(&["emit", "bean"], source, &["--offline"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let proof = String::from_utf8(out.stdout).unwrap();
    assert!(proof.contains("choose 1 + width + height"), "{proof}");
    assert!(bean(&["verdict"], &proof, &["--offline"]).status.success());
    let missing_corner = proof.replace("choose 1 + width", "choose width");
    let out = bean(&["emit", "lean"], &missing_corner, &["--offline"]);
    assert!(!out.status.success() && out.stdout.is_empty());
}

#[test]
fn joint_remainders_cover_branches_helpers_and_natural_subtraction() {
    let template = "theory Grouping
  function square
    takes n: Nat
    returns Nat
    n * n

  law count
    for any x: Nat
    for any y: Nat
    for any p: Nat
    for any q: Nat
    for any unused: Nat
    CONDITIONS
    solve";
    for conditions in [
        "given total: square x + square y is 4 * p + 2\n    given even: x * y is 2 * q\n    then False",
        "given odd: x is 4 * p + 1 or x is 4 * p + 3\n    then square x is not 4 * q",
        "then square x - 1 is not 4 * p + 2 or x is not 2 * y + 1",
        "then square x is not 17 * p + 3 or y is not 2 * p + 1",
    ] {
        let theory = template.replace("CONDITIONS", conditions);
        let out = bean(&["verdict"], &theory, &["--offline"]);
        assert!(out.status.success(), "{conditions}: {}", String::from_utf8_lossy(&out.stderr));
    }
    for (conditions, witness) in [
        (
            "then square x - 2 is not 4 * p or x is not 2 * y + 1",
            "x = 1, y = 0, p = 0",
        ),
        (
            "given maybe: x is 4 * p + 1 or x is 0\n    then square x is not 4 * q",
            "x = 0",
        ),
    ] {
        let theory = template.replace("CONDITIONS", conditions);
        let out = bean(&["emit", "bean"], &theory, &["--offline"]);
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success() && out.stdout.is_empty() && error.contains(witness),
            "{error}"
        );
    }
}

#[test]
fn an_overflowing_range_can_still_contain_a_checked_counterexample() {
    let law = "theory Powers
  law groups
    for any x: Nat
    for any y: Nat
    for any k: Nat
    given large: x is greater than 9
    then x * x * x * x * x * x is not 4 * k or y is not x
    solve";
    let out = bean(&["emit", "bean"], law, &["--offline"]);
    let error = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(error.contains("x = 10, y = 10, k = 250000"), "{error}");
}

#[test]
fn comparing_squares_of_natural_differences_respects_saturation() {
    let source = "theory Differences
  law bound
    for any a: Nat
    for any b: Nat
    then (a - b) * (a - b) + 2 * a * b is at most a * a + b * b
    solve";
    assert!(bean(&["verdict"], source, &["--offline"]).status.success());
    let wrong = source.replace("at most", "at least");
    let out = bean(&["emit", "bean"], &wrong, &["--offline"]);
    let error = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(error.contains("a = 0, b = 1"), "{error}");
}

#[test]
fn theory_number_limit_rejects_oversized_input_before_export() {
    let source = |n| {
        let digits = "9".repeat(n);
        format!("theory Large\n  law written\n    then {digits} is {digits}\n    by definition")
    };
    assert!(bean(&["verdict"], &source(1620), &["--offline"]).status.success());
    let out = bean(&["emit", "bean"], &source(1621), &["--offline"]);
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("at most 1620 digits"));
}

#[test]
fn cubic_descent_replays_and_requires_real_nonzero_cubes() {
    let source = include_str!("../examples/solved/three_cubes.bean");
    let auto = source.replace("by descent", "solve");
    for proof in [
        source.to_owned(),
        auto.clone(),
        auto.replace("    solve", "    search\n      solve"),
        auto.replace("    given third: target is greater than 0\n", ""),
        auto.replace(
            "cube small + cube large is not cube target",
            "cube target is not cube large + cube small",
        ),
        auto.replace("cube small", "cube (small * small)"),
        source.replace("cube large", "cube small"),
        auto.replace("cube large", "8"),
        auto.replace("side * side * side", "(side + 1) * (side + 1) * (side + 1)"),
        auto.replace("cube large is not cube target", "cube large + 5 is not cube target + 5"),
    ] {
        let out = bean(&["emit", "bean"], &proof, &["--offline"]);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let replay = String::from_utf8(out.stdout).unwrap();
        let out = bean(&["verdict"], &replay, &["--show-proof", "--offline"]);
        assert!(
            out.status.success(),
            "{replay}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(String::from_utf8_lossy(&out.stdout).contains("Infinite descent"));
    }

    for (from, to) in [
        ("small is greater than 0", "small is at least 0"),
        ("large is greater than 0", "large is at least 0"),
        ("side * side * side", "side * side"),
        ("cube small + cube large", "cube small + cube large + 6"),
        ("cube small", "cube (small - small)"),
        ("cube large", "7"),
        ("cube large", "cube (large - large)"),
    ] {
        let out = bean(&["emit", "bean"], &source.replace(from, to), &["--offline"]);
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && out.stdout.is_empty(), "{from}");
        assert!(error.contains("counterexample:"), "{from}: {error}");
    }
}

#[test]
fn descent_exports_only_to_bean_and_the_ring_checks_stand_alone() {
    for source in [
        include_str!("../examples/solved/three_cubes.bean"),
        include_str!("../examples/impossible/fermat_frontier.bean"),
    ] {
        for target in ["lean", "rocq"] {
            let out = bean(&["emit", target], source, &[]);
            assert!(!out.status.success() && out.stdout.is_empty());
            assert!(String::from_utf8_lossy(&out.stderr).contains("native Bean proof"));
        }
    }
    // Existing proofs by assumption should still export without the native rule.
    let given = include_str!("../examples/solved/three_cubes.bean")
        .replace(
            "    then cube",
            "    given already: cube small + cube large is not cube target\n    then cube",
        )
        .replace("by descent", "solve");
    for target in ["lean", "rocq"] {
        let out = bean(&["emit", target], &given, &[]);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    let identities = include_str!("../examples/solved/cubic_identities.bean");
    let out = bean(&["verdict"], identities, &["--emit-proof-terms"]);
    assert!(out.status.success());
    assert!(!String::from_utf8_lossy(&out.stdout).contains("infinite descent"));
    let bad = identities.replace("9 * s * norm", "8 * s * norm");
    assert!(!bean(&["verdict"], &bad, &[]).status.success());
}

#[test]
fn ratios_and_ordered_products_replay_offline_and_reject_false_neighbors() {
    let source = include_str!("../examples/solved/whole_numbers.bean");
    let out = bean(&["emit", "bean"], source, &["--offline"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let proof = String::from_utf8(out.stdout).unwrap();
    let out = bean(&["verdict"], &proof, &["--offline", "--show-proof"]);
    let trace = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success() && trace.contains("Bean verified 4 laws"));
    for explanation in ["modulo 3", "modulo 2", "modulo 7", "six input orders"] {
        assert!(trace.contains(explanation), "{trace}");
    }
    for (before, after, witness) in [
        (
            "side is greater than 0",
            "side is at least 0",
            "side = 0, diagonal = 0",
        ),
        ("2 * side", "4 * side", "side = 1, diagonal = 2"),
        ("27 * x", "28 * x", "x = 1, y = 1, z = 1"),
    ] {
        let changed = source.replace(before, after);
        let out = bean(&["emit", "bean"], &changed, &["--offline"]);
        assert!(!out.status.success() && out.stdout.is_empty());
        assert!(String::from_utf8_lossy(&out.stderr).contains(witness));
    }
}

#[test]
fn a_large_sum_of_consecutive_products_is_even() {
    let mut source = String::from("theory Pairing\n  law even\n    for any pairs: Nat\n");
    let mut terms = vec![];
    for i in 0..16 {
        source.push_str(&format!("    for any x{i}: Nat\n"));
        terms.push(format!("x{i} * (x{i} + 1)"));
    }
    source.push_str(&format!(
        "    then {} is not 2 * pairs + 1\n    solve",
        terms.join(" + ")
    ));
    let out = bean(&["verdict"], &source, &["--offline"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let broken = source.replace("x15 + 1", "x15 + 2");
    let out = bean(&["verdict"], &broken, &["--offline"]);
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("counterexample:"));
}
