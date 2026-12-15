mod common;

use common::bean;
use std::process::Output;
use std::sync::atomic::{AtomicUsize, Ordering};

const EXAMPLE: &str = include_str!("../examples/propositional.bean");

fn law(claim: &str, proof: &str) -> String {
    format!(
        "theory Logic\n  law claim\n    for any a: Prop\n    for any b: Prop\n    then {claim}\n{proof}\n"
    )
}

fn stdout(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn stderr(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

fn passes(command: &[&str], source: &str) -> String {
    let out = bean(command, source, &[]);
    assert!(out.status.success(), "{command:?}: {}", stderr(&out));
    stdout(&out)
}

// No mode may accept the claim or print a proof for it.
fn rejected(source: &str, expected: &str) {
    for command in [
        &["verdict"][..],
        &["emit", "bean"],
        &["emit", "lean"],
        &["emit", "rocq"],
    ] {
        let out = bean(command, source, &[]);
        let why = stderr(&out);
        assert!(
            !out.status.success() && out.stdout.is_empty() && why.contains(expected),
            "{command:?}: {why}"
        );
    }
}

fn replay(source: &str, saved: &str) -> Output {
    static NEXT_FILE: AtomicUsize = AtomicUsize::new(0);
    let path = std::env::temp_dir().join(format!(
        "bean-propositional-{}-{}.bean",
        std::process::id(),
        NEXT_FILE.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::write(&path, saved).unwrap();
    let out = bean(&["replay"], source, &[path.to_str().unwrap()]);
    std::fs::remove_file(path).unwrap();
    out
}

#[test]
fn example_laws_check_and_replay_from_explicit_steps() {
    assert!(passes(&["verdict"], EXAMPLE).contains("ALL PROOFS CHECK (Bean verified 11 laws)"));
    let saved = passes(&["emit", "bean"], EXAMPLE);
    assert!(!saved.contains("tautology"), "{saved}");
    assert!(
        saved.contains("take apart offered as fact1 or fact2"),
        "{saved}"
    );
    let out = replay(EXAMPLE, &saved);
    assert!(out.status.success(), "{}", stderr(&out));
    assert!(stdout(&out).contains("ALL PROOFS CHECK (replayed 11 laws)"));
}

#[test]
fn exports_contain_the_found_steps_not_an_automation_call() {
    let lean = passes(&["emit", "lean"], EXAMPLE);
    assert!(lean.contains("theorem not_not_excluded_middle"), "{lean}");
    let rocq = passes(&["emit", "rocq"], EXAMPLE);
    let (_, rocq_proofs) = rocq.split_once("Theorem ").unwrap();
    for export in [lean.as_str(), rocq_proofs] {
        for automation in [
            "tautology",
            "tauto",
            "grind",
            "intuition",
            "firstorder",
            "bean_arithmetic",
        ] {
            assert!(!export.contains(automation), "{automation}:\n{export}");
        }
    }
}

#[test]
fn show_proof_prints_the_found_steps() {
    let source = law("(a and b) implies (b and a)", "    tautology");
    let shown = passes(&["verdict", "--show-proof"], &source);
    assert!(
        shown.contains(
            "tautology found: introduce fact1 → both → take apart fact1 as fact2 fact3 → use fact3 → take apart fact1 as fact4 fact5 → use fact4"
        ),
        "{shown}"
    );
}

#[test]
fn classical_only_claims_are_rejected_in_every_mode() {
    for claim in [
        "a or (a implies False)",
        "((a implies False) implies False) implies a",
        "((a implies b) implies a) implies a",
        "(a implies b) implies ((a implies False) or b)",
        "((a and b) implies False) implies ((a implies False) or (b implies False))",
    ] {
        rejected(
            &law(claim, "    tautology"),
            "tautology found no constructive proof",
        );
    }
}

#[test]
fn false_claims_are_rejected_in_every_mode() {
    for claim in [
        "a implies b",
        "(a or b) implies a",
        "a implies False",
        "False",
    ] {
        rejected(
            &law(claim, "    tautology"),
            "tautology found no constructive proof",
        );
    }
}

#[test]
fn excluded_middle_checks_once_the_case_split_is_explicit() {
    let source = law(
        "a or (a implies False)",
        "    consider a as known\n    case pos\n      tautology\n    case neg\n      tautology",
    );
    assert!(passes(&["verdict"], &source).contains("ALL PROOFS CHECK"));
    let saved = passes(&["emit", "bean"], &source);
    assert!(
        saved.contains("consider a as known") && !saved.contains("tautology"),
        "{saved}"
    );
    assert!(replay(&source, &saved).status.success());
}

#[test]
fn a_failed_attempt_falls_through_to_the_next_choice() {
    let source = law(
        "a implies (b or a)",
        "    introduce given\n    first that works\n      try\n        left\n        tautology\n      try\n        tautology",
    );
    let saved = passes(&["emit", "bean"], &source);
    assert!(
        saved.contains("fail") && saved.contains("use given"),
        "{saved}"
    );
    assert!(replay(&source, &saved).status.success());
}

#[test]
fn replay_rejects_a_changed_step_a_changed_claim_and_an_unexpanded_step() {
    let source = law("(a and b) implies (b and a)", "    tautology");
    let saved = passes(&["emit", "bean"], &source);
    assert!(replay(&source, &saved).status.success());

    let swapped = saved.replace("use fact3", "use fact2");
    assert_ne!(swapped, saved);
    let out = replay(&source, &swapped);
    assert!(
        !out.status.success() && out.stdout.is_empty(),
        "{}",
        stderr(&out)
    );

    let other = law("(a and b) implies (a and b)", "    tautology");
    let out = replay(&other, &saved);
    assert!(
        !out.status.success() && stderr(&out).contains("does not match the current definitions"),
        "{}",
        stderr(&out)
    );

    let out = replay(&source, &source);
    assert!(
        !out.status.success()
            && stderr(&out).contains("expected a standalone proof with explicit steps"),
        "{}",
        stderr(&out)
    );
}

#[test]
fn values_that_are_not_propositions_are_never_used_as_facts() {
    let source = "theory Logic\n  law claim\n    for any n: Nat\n    for any ready: Nat -> Prop\n    then ready n\n    tautology\n";
    rejected(source, "tautology found no constructive proof");
}

#[test]
fn tautology_obeys_the_search_budget_but_saved_steps_need_no_search() {
    let source = law("(a and b) implies (b and a)", "    tautology");
    let limited = bean(&["emit", "bean"], &source, &["--search-budget", "1"]);
    assert!(!limited.status.success() && limited.stdout.is_empty());
    assert!(stderr(&limited).contains("budget exhausted"));
    let saved = passes(&["emit", "bean"], &source);
    let checked = bean(&["verdict"], &saved, &["--search-budget", "1"]);
    assert!(checked.status.success(), "{}", stderr(&checked));
}

#[test]
fn circuit_replay_checks_each_bit_and_the_current_gate_definition() {
    let source = include_str!("../examples/gates.bean");
    let proof = passes(&["emit", "bean"], source);
    assert_eq!(proof.matches("by definition").count(), 4);
    assert!(!proof.contains("check every combination"));
    assert!(replay(source, &proof).status.success());
    let incomplete = proof.replacen("by definition", "", 1);
    for bad in [source, incomplete.as_str()] {
        assert!(!replay(source, bad).status.success());
    }
    let changed = source.replace("Bit.low => Bit.high", "Bit.low => Bit.low");
    assert!(!replay(&changed, &proof).status.success());
    let wrong = source.replace("either_high (invert", "both_high (invert");
    for command in [
        &["verdict"][..],
        &["emit", "bean"],
        &["emit", "rocq"],
        &["emit", "lean"],
    ] {
        let out = bean(command, &wrong, &[]);
        assert!(
            !out.status.success() && out.stdout.is_empty(),
            "{command:?}"
        );
    }
    assert!(passes(&["emit", "rocq"], source).contains("destruct b_front"));
    assert!(passes(&["emit", "lean"], source).contains("cases front"));
}

#[test]
fn finite_cases_reject_missing_inputs_and_exhaustion() {
    let source = include_str!("../examples/gates.bean");
    for (from, to, expected) in [
        ("front, back", "front, front", "repeated input"),
        ("front, back", "missing", "finite enum"),
        ("for any front: Bit", "for any front: Nat", "type mismatch"),
    ] {
        let out = bean(&["verdict"], &source.replace(from, to), &[]);
        assert!(
            !out.status.success() && stderr(&out).contains(expected),
            "{}",
            stderr(&out)
        );
    }
    let natural = "theory Unbounded\n  law test\n    for any n: Nat\n    then n is n\n    check every combination of n";
    rejected(natural, "finite enum");
    let limited = bean(&["verdict"], source, &["--search-budget", "3"]);
    assert!(
        !limited.status.success() && stderr(&limited).contains("finite cases budget exhausted")
    );
    assert!(bean(&["verdict"], source, &["--search-budget", "4"])
        .status
        .success());
}
