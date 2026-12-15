mod common;

use common::bean;
use std::process::Output;
use std::sync::atomic::{AtomicUsize, Ordering};

const EXAMPLE: &str = include_str!("../examples/tactic_choices.bean");

fn law(parameters: &str, proof: &str) -> String {
    format!("theory Choices\n  law claim\n{parameters}\n{proof}\n")
}

const ORDER: &str = "    for any paid: Prop
    for any packed: Prop
    given payment: paid
    given packing: packed";

fn stdout(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn stderr(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

fn verified(source: &str) -> String {
    let out = bean(&["verdict", "--show-proof"], source, &[]);
    assert!(out.status.success(), "{}", stderr(&out));
    stdout(&out)
}

// No mode may accept the claim or print a proof for it.
fn rejected(source: &str, expected: &str) {
    for command in [&["verdict"][..], &["emit", "bean"], &["emit", "lean"], &["emit", "rocq"]] {
        let out = bean(command, source, &[]);
        let why = stderr(&out);
        assert!(
            !out.status.success() && out.stdout.is_empty() && why.contains(expected),
            "{command:?}: {why}"
        );
    }
}

fn replays(source: &str) -> String {
    let saved = bean(&["emit", "bean"], source, &[]);
    assert!(saved.status.success(), "{}", stderr(&saved));
    let proof = stdout(&saved);
    static NEXT_FILE: AtomicUsize = AtomicUsize::new(0);
    let path = std::env::temp_dir().join(format!(
        "bean-choices-{}-{}.bean",
        std::process::id(),
        NEXT_FILE.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::write(&path, &proof).unwrap();
    let replay = bean(&["replay"], source, &[path.to_str().unwrap()]);
    std::fs::remove_file(path).unwrap();
    assert!(replay.status.success(), "{}", stderr(&replay));
    assert!(stdout(&replay).contains("ALL PROOFS CHECK (replayed"));
    proof
}

#[test]
fn the_example_checks_replays_and_exports_each_choice() {
    assert!(verified(EXAMPLE).contains("ALL PROOFS CHECK (Bean verified 4 laws)"));
    let proof = replays(EXAMPLE);
    assert!(proof.contains("first that applies") && proof.contains("if possible"));
    assert!(!proof.contains("using settle"));

    let lean = bean(&["emit", "lean"], EXAMPLE, &[]);
    assert!(lean.status.success(), "{}", stderr(&lean));
    let lean = stdout(&lean);
    assert!(lean.contains(
        "  first\n  | focus\n      constructor\n      exact payment\n      exact payment\n  | focus\n      constructor\n      exact payment\n  exact packing"
    ));
    assert!(lean.contains("  try focus\n    left\n    assumption\n  right\n  assumption"));

    let rocq = bean(&["emit", "rocq"], EXAMPLE, &[]);
    assert!(rocq.status.success(), "{}", stderr(&rocq));
    let rocq = stdout(&rocq);
    assert!(rocq.contains(
        "  first [(constructor); [(exact b_payment) | idtac ..]; [(exact b_payment) | idtac ..] | (constructor); [(exact b_payment) | idtac ..]].\n  exact b_packing."
    ));
    assert!(rocq.contains("  try ((left); [(assumption) | idtac ..]).\n  right."));
    assert!(rocq.contains("  all: (first [(exact b_stock) | (bean_arithmetic)])."));
}

#[test]
fn a_failed_attempt_gives_back_the_goal_after_its_first_steps_succeeded() {
    // The first attempt names a fact, proves a claim and closes one goal
    // before it fails. The second attempt can reuse the name only if the
    // context was restored.
    let source = law(
        "    for any paid: Prop
    for any packed: Prop
    given payment: paid
    given packing: paid implies packed
    then paid implies packed",
        "    first that applies
      try
        introduce again
        have known: packed
          use packing again
        use payment
      try
        introduce again
    use packing again",
    );
    let trace = verified(&source);
    assert!(!trace.contains("known : packed"), "{trace}");
    replays(&source);

    // Split the claim, prove the left part, then fail on the right part.
    let split = law(
        ORDER,
        "    then paid and packed
    first that applies
      try
        both
        use payment
        use payment
      try
        both
        use payment
    use packing",
    );
    let trace = verified(&split);
    assert_eq!(trace.matches("⊢ paid\n").count(), 1, "{trace}");
    // Without the last step the goal that the chosen attempt left stays open.
    rejected(&split.replace("\n    use packing\n", "\n"), "unsolved goals");
    // Each attempt of the older form still has to close the goal.
    rejected(
        &split.replace("first that applies", "first that works"),
        "no attempt closed the goal",
    );
}

#[test]
fn an_attempt_cannot_reach_goals_outside_its_own_goal() {
    let source = law(
        ORDER,
        "    then paid and packed
    both
    first that applies
      try
        use payment
        use packing
      try
        use payment
    use packing",
    );
    verified(&source);
    let lean = stdout(&bean(&["emit", "lean"], &source, &[]));
    assert!(lean.contains("  | focus\n      exact payment\n      exact packing\n  | focus"));
    let rocq = stdout(&bean(&["emit", "rocq"], &source, &[]));
    assert!(rocq.contains("first [(exact b_payment); [(exact b_packing) | idtac ..] | (exact b_payment)]."));
}

#[test]
fn optional_steps_are_undone_as_a_whole() {
    let source = law(
        "    for any printed: Prop
    for any emailed: Prop
    given email: emailed",
        "    then printed or emailed
    if possible
      left
      assumption
    right
    assumption",
    );
    let trace = verified(&source);
    assert!(!trace.contains("⊢ printed\n"), "{trace}");
    replays(&source);
    // The steps stay applied when all of them succeed.
    rejected(
        &source.replace("      left\n      assumption", "      right"),
        "expected a disjunction",
    );
}

#[test]
fn a_nested_failure_returns_to_the_enclosing_choice() {
    let source = law(
        "    for any refunded: Prop
    for any credited: Prop
    given credit: credited",
        "    then refunded or credited
    first that applies
      try
        left
        first that works
          try
            use credit
          try
            if possible
              use credit
            assumption
      try
        right
        first that applies
          try
            fail
          try
            use credit",
    );
    let trace = verified(&source);
    assert!(!trace.contains("⊢ refunded\n"), "{trace}");
    replays(&source);
    let lean = bean(&["emit", "lean"], &source, &[]);
    assert!(lean.status.success(), "{}", stderr(&lean));
    assert!(bean(&["emit", "rocq"], &source, &[]).status.success());
    rejected(
        &source.replace("given credit: credited", "given credit: credited implies refunded"),
        "no attempt applied to the goal",
    );
}

#[test]
fn a_search_in_a_failed_attempt_is_not_saved_as_a_proof() {
    let source = law(
        ORDER,
        "    then paid and packed
    first that applies
      try
        both
        search
          assumption
        fail
      try
        both
        prove automatically
    if possible
      prove automatically
      fail
    search
      assumption",
    );
    verified(&source);
    let proof = replays(&source);
    assert!(proof.contains(
        "      try\n        both\n        fail\n        fail\n      try\n        both\n        assumption\n    if possible\n      fail\n      fail\n    assumption\n"
    ), "{proof}");
}

#[test]
fn choices_do_not_prove_unprovable_claims() {
    // Every attempt fails.
    rejected(
        &law(
            ORDER,
            "    then False
    first that applies
      try
        left
      try
        use payment",
        ),
        "no attempt applied to the goal",
    );
    // An attempt applies, but the claim needs evidence that does not exist.
    let missing = "    for any paid: Prop
    for any packed: Prop
    given payment: paid";
    rejected(
        &law(
            missing,
            "    then paid and packed
    first that applies
      try
        both
        use payment
    if possible
      assumption",
        ),
        "unsolved goals",
    );
    // Skipped optional steps leave the claim unproved.
    rejected(
        &law(missing, "    then packed\n    if possible\n      use payment"),
        "unsolved goals",
    );
    // A counterexample to the law is reported, not skipped.
    rejected(
        &law(
            "    for any stock: Nat",
            "    then stock + 1 is at most stock
    if possible
      arithmetic
    first that applies
      try
        arithmetic",
        ),
        "counterexample: stock = 0",
    );
}

#[test]
fn malformed_choices_are_rejected() {
    for (proof, expected) in [
        ("    first that applies\n      use payment", "expected 'try'"),
        ("    first that applies\n    use payment", "add a proof step"),
        ("    if possible\n    use payment", "add a proof step"),
        ("    try\n      use payment", "Use 'if possible'"),
        (
            "    first that applies\n      try\n        misspelled\n      try\n        use payment",
            "unknown proof step",
        ),
    ] {
        rejected(&law(ORDER, &format!("    then paid\n{proof}")), expected);
    }
}
