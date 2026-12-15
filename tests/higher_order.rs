//! 'prove automatically' on equalities between functions and calls.
mod common;

use common::bean;
use std::process::Output;

const EXAMPLE: &str = include_str!("../examples/higher_order.bean");

fn stdout(output: &Output) -> String {
    String::from_utf8_lossy(&output.stdout).into_owned()
}

fn law(givens: &[&str], claim: &str) -> String {
    let mut source = String::from(
        "theory Functions\n\n  law claim\n    for any Item: Type\n    for any first: Item -> Item\n    for any second: Item -> Item\n    for any merge: Item -> Item -> Item\n    for any other: Item -> Item -> Item\n    for any twice: (Item -> Item) -> Item\n    for any start: Item\n",
    );
    for given in givens {
        source.push_str(&format!("    given {given}\n"));
    }
    source.push_str(&format!("    then {claim}\n    prove automatically\n"));
    source
}

fn lean_proof(givens: &[&str], claim: &str) -> String {
    let source = law(givens, claim);
    let checked = bean(&["check"], &source, &[]);
    assert!(
        checked.status.success(),
        "{claim}: {}{}",
        stdout(&checked),
        String::from_utf8_lossy(&checked.stderr)
    );
    let lean = stdout(&bean(&["emit", "lean"], &source, &[]));
    assert!(!lean.contains("prove automatically"), "{lean}");
    lean
}

const AGREE: &str = "agree: for every item: Item, first item is second item";

#[test]
fn the_example_checks_and_exports_function_extensionality() {
    let checked = bean(&["check"], EXAMPLE, &[]);
    assert!(
        checked.status.success(),
        "{}{}",
        stdout(&checked),
        String::from_utf8_lossy(&checked.stderr)
    );
    assert!(stdout(&checked).contains("5 laws"), "{}", stdout(&checked));
    let lean = stdout(&bean(&["emit", "lean"], EXAMPLE, &[]));
    assert!(lean.contains("funext input1\n  funext input2"), "{lean}");
    assert!(lean.contains("congr 1\n  funext input1"), "{lean}");
    assert!(!lean.contains("prove automatically"), "{lean}");
    let rocq = stdout(&bean(&["emit", "rocq"], EXAMPLE, &[]));
    assert!(
        rocq.contains("apply functional_extensionality_dep; intro b_input1."),
        "{rocq}"
    );
}

#[test]
fn a_pointwise_fact_closes_the_compared_functions() {
    let lean = lean_proof(&[AGREE], "first is second");
    assert!(lean.contains("funext input1"), "{lean}");
}

#[test]
fn a_new_input_name_avoids_names_already_in_scope() {
    let lean = lean_proof(
        &["input1: for every item: Item, first item is second item"],
        "first is second",
    );
    assert!(lean.contains("funext input2"), "{lean}");
}

#[test]
fn curried_functions_are_compared_at_each_input() {
    let lean = lean_proof(
        &["agree: for every left: Item, for every right: Item, merge left right is other left right"],
        "merge is other",
    );
    assert!(lean.contains("funext input1\n  funext input2"), "{lean}");
}

#[test]
fn a_function_argument_is_proved_equal_under_its_caller() {
    let lean = lean_proof(&[AGREE], "twice first is twice second");
    assert!(lean.contains("congr 1\n  funext input1"), "{lean}");
}

#[test]
fn a_pointwise_fact_is_specialized_to_each_call_in_the_goal() {
    let lean = lean_proof(
        &[AGREE],
        "merge (first start) (first (second start)) is merge (second start) (second (second start))",
    );
    assert!(lean.contains("rewrite [agree start]"), "{lean}");
}

#[test]
fn a_reversed_pointwise_fact_still_proves_the_equality() {
    let lean = lean_proof(
        &["agree: for every item: Item, second item is first item"],
        "first is second",
    );
    assert!(lean.contains("funext input1"), "{lean}");
}

#[test]
fn an_equality_between_functions_rewrites_a_call() {
    let lean = lean_proof(
        &["same: first is second"],
        "merge (first start) start is merge (second start) start",
    );
    assert!(lean.contains("rewrite [same]"), "{lean}");
}

#[test]
fn functions_without_a_shared_fact_stay_unproved() {
    for (givens, claim) in [
        (&[][..], "first is second"),
        (
            &["once: first start is second start"][..],
            "first is second",
        ),
        (&[AGREE][..], "merge is other"),
        // A growing rewrite must not keep the search running.
        (
            &["grow: for every item: Item, first item is first (first item)"][..],
            "first start is second start",
        ),
    ] {
        let out = bean(&["verdict"], &law(givens, claim), &["--all"]);
        let reason = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(2), "{claim}: {}", stdout(&out));
        assert!(reason.contains("inconclusive"), "{claim}: {reason}");
    }
}

#[test]
fn infer_from_all_calls_before_visiting_subsets_of_sixteen_inputs() {
    let source = format!(
        "theory Wide
  function select
    infer Family: {}Type
    takes a: Family {fixed}0
    takes b: Family {fixed}1
    takes c: Family {fixed}2
    returns Family {fixed}2
    c",
        "Nat -> ".repeat(16),
        fixed = "0 ".repeat(15)
    );
    let call = "select (Fin.last 0) (Fin.last 2) (Fin.last 4)";
    let out = bean(&["type"], &source, &[call, "--search-budget", "10"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(stdout(&out).ends_with(" : Fin 5\n"));
    let inconsistent = call.replace("last 4", "last 3");
    let out = bean(
        &["type"],
        &source,
        &[&inconsistent, "--search-budget", "10"],
    );
    assert!(!out.status.success() && out.stdout.is_empty());
}

#[test]
fn search_can_reach_a_fifth_pointwise_rewrite() {
    let source = "theory Rewrites
  law zero_fee
    for any fee: Nat -> Nat
    for any total: Nat -> Nat -> Nat
    for any a: Nat -> Nat
    for any b: Nat -> Nat
    for any c: Nat -> Nat
    for any d: Nat -> Nat
    given first: for every n: Nat, fee n is a n
    given second: for every n: Nat, fee n is b n
    given third: for every n: Nat, fee n is c n
    given fourth: for every n: Nat, fee n is d n
    given free: for every n: Nat, fee n is 0
    then total (fee 7) 1 is total 0 1
    search
      compare functions
      by definition";
    let out = bean(&["emit", "bean"], source, &[]);
    assert!(out.status.success() && stdout(&out).contains("rewrite free 7"));
}

#[test]
fn strict_rocq_keeps_the_claim_and_rejects_extensionality() {
    let source = include_str!("../examples/callback_agreement.bean");
    let strict = ["--no-funext", "--offline"];
    let command = ["emit", "rocq"];
    let out = bean(&command, source, &strict);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(stdout(&out).contains("(b_original = b_saved)"));
    assert!(!stdout(&out).contains("FunctionalExtensionality"));
    assert_eq!(out.stdout, bean(&command, source, &[]).stdout);

    for source in [EXAMPLE, include_str!("../examples/dependent_orders.bean")] {
        let out = bean(&command, source, &strict);
        assert!(!out.status.success() && out.stdout.is_empty());
        assert!(String::from_utf8_lossy(&out.stderr).contains("compare at"));
    }
    let alternatives = law(&["same: first is second"], "first is second").replace(
        "prove automatically",
        "first that works\n      try\n        compare at item\n        rewrite same\n        by definition\n      try\n        assumption",
    );
    let out = bean(&command, &alternatives, &strict);
    assert!(out.status.success() && !stdout(&out).contains("functional_extensionality"));
    assert!(!bean(&["verdict"], source, &strict).status.success());
}

#[test]
fn forwarding_requires_the_exact_input_and_an_independent_callee() {
    for wrapper in ["first (first item)", "merge item item"] {
        let source = law(&[], &format!("first is (fun item: Item => {wrapper})"))
            .replace("prove automatically", "by definition");
        let out = bean(&["verdict"], &source, &[]);
        assert!(!out.status.success());
        assert!(String::from_utf8_lossy(&out.stderr).contains("by definition could not prove"));
    }
}

#[test]
fn infer_the_result_of_a_callback_in_a_type() {
    let source = include_str!("../examples/pricing_rules.bean");
    let call = "quote (fun x => Fin.last (x + 1)) (fun y => Fin.last (2 * y)) 6";
    let checked = bean(&["type"], source, &[call]);
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );
    assert!(stdout(&checked).ends_with(" : Quotes (Fin 8) (Fin 13)\n"));
    let wrong = source.replace("Fin.last (2 * y)", "Fin.last (3 * y)");
    let out = bean(&["emit", "lean"], &wrong, &[]);
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("cannot infer 'Ticket'"));
}

#[test]
fn decreasing_sizes_require_a_consistent_third_sample() {
    let source = "theory Available seats
  function select
    infer Available: Nat -> Type
    takes start: Available 0
    takes one: Available 1
    takes two: Available 2
    returns Available 2
    two";
    let call = "select (Fin.last 6) (Fin.last 4) (Fin.last 2)";
    let typed = bean(&["type"], source, &[call]);
    assert!(typed.status.success() && stdout(&typed).ends_with(" : Fin 3\n"));
    let wrong = call.replace("last 2", "last 3");
    let typed = bean(&["type"], source, &[&wrong]);
    assert!(!typed.status.success() && typed.stdout.is_empty());
}

#[test]
fn a_concrete_report_needs_only_the_observed_calls() {
    let source = include_str!("../examples/reports.bean");
    let saved = bean(&["emit", "bean"], source, &[]);
    let proof = stdout(&saved);
    assert!(saved.status.success() && !proof.contains("compare at"));
    assert!(proof.contains("unfold report") && proof.contains("rewrite same 2"));
    let strict = ["--no-funext"];
    assert!(bean(&["emit", "rocq"], source, &strict).status.success());
    let opaque = source
        .lines()
        .filter(|l| !l.contains("given respects:"))
        .collect::<Vec<_>>()
        .join("\n");
    let out = bean(&["emit", "rocq"], &opaque, &strict);
    assert!(!out.status.success() && out.stdout.is_empty());
}

#[test]
fn conditional_export_preserves_the_claim_and_discloses_the_premise() {
    let command = ["emit", "rocq"];
    let out = bean(&command, EXAMPLE, &["--funext-premise"]);
    let text = stdout(&out);
    assert!(out.status.success() && !text.contains("Logic.FunctionalExtensionality"));
    assert!(text.contains("Variable functional_extensionality_dep"));
    assert!(text.contains(" : (b_first = b_second)."));
    assert!(text.contains("End BeanTheory.\nCheck b_same_answers_mean_same_function."));
    for flags in [
        ["--no-funext", "--funext-premise"],
        ["--funext-premise", "--no-funext"],
    ] {
        let out = bean(&command, EXAMPLE, &flags);
        assert!(!out.status.success() && out.stdout.is_empty());
    }
    let plain = include_str!("../examples/callback_agreement.bean");
    assert_eq!(
        bean(&command, plain, &["--funext-premise"]).stdout,
        bean(&command, plain, &[]).stdout
    );
}

#[test]
fn an_unused_callback_does_not_change_a_numeric_fit() {
    let source = "theory Seats
  function double
    takes x: Nat
    returns Nat
    2 * x
  function select
    infer Family: (Nat -> Nat) -> Nat -> Type
    takes a: Family double 0
    takes b: Family double 1
    returns Family double 1
    b";
    let out = bean(&["type"], source, &["select (Fin.last 0) (Fin.last 3)"]);
    assert!(out.status.success() && stdout(&out).ends_with(" : Fin 4\n"));
}

#[test]
fn infer_a_callback_applied_to_two_distinct_inputs() {
    let source = "theory Group bookings
  function add
    takes a: Nat
    takes b: Nat
    returns Nat
    a + b
  function times
    takes a: Nat
    takes b: Nat
    returns Nat
    a * b
  function quote
    infer Ticket: (Nat -> Nat -> Nat) -> Nat -> Nat -> Type
    takes basic: for every n: Nat, for every m: Nat, Ticket add n m
    takes premium: for every n: Nat, for every m: Nat, Ticket times n m
    takes users: Nat
    takes days: Nat
    returns Ticket times users days
    premium users days";
    let call =
        "quote (fun a => fun b => Fin.last (a + b)) (fun a => fun b => Fin.last (a * b)) 6 4";
    let out = bean(&["type"], source, &[call]);
    assert!(out.status.success() && stdout(&out).ends_with(" : Fin 25\n"));
    let wrong = call.replace("a * b", "a * a");
    let out = bean(&["type"], source, &[&wrong]);
    assert!(!out.status.success() && out.stdout.is_empty());
    let limited = bean(&["type"], source, &[call, "--search-budget", "1"]);
    assert!(String::from_utf8_lossy(&limited.stderr).contains("inference budget exhausted"));
}

#[test]
fn infer_the_order_of_two_callbacks_in_a_type() {
    let source = include_str!("../examples/pricing_rules.bean");
    let call = "combined (fun x => Fin.last (2 * x + 1)) (fun y => Fin.last (2 * (y + 1))) 6";
    let out = bean(&["type"], source, &[call]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(stdout(&out).ends_with(" : Quotes (Fin 14) (Fin 15)\n"));
    // Apply the outer rule again after the other two calls.
    let three =
        "combined (fun x => Fin.last (2 * (x + 1) + 1)) (fun y => Fin.last (2 * (2 * y + 1))) 6";
    let out = bean(&["type"], source, &[three]);
    assert!(out.status.success() && stdout(&out).ends_with(" : Quotes (Fin 16) (Fin 27)\n"));
    let swapped = source.replace("(Fin.last 13) (Fin.last 14)", "(Fin.last 14) (Fin.last 13)");
    let out = bean(&["emit", "lean"], &swapped, &[]);
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("type mismatch"));
}
