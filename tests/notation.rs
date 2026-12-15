mod common;

use common::bean;
use std::process::Output;
use std::sync::atomic::{AtomicUsize, Ordering};

const EXAMPLE: &str = include_str!("../examples/notation.bean");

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

// No mode may accept the theory or print a proof for it.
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

fn replay(source: &str, saved: &str) -> Output {
    static NEXT_FILE: AtomicUsize = AtomicUsize::new(0);
    let path = std::env::temp_dir().join(format!(
        "bean-notation-{}-{}.bean",
        std::process::id(),
        NEXT_FILE.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::write(&path, saved).unwrap();
    let out = bean(&["replay"], source, &[path.to_str().unwrap()]);
    std::fs::remove_file(path).unwrap();
    out
}

fn theory(declarations: &str, law: &str) -> String {
    format!("theory Notation\n{declarations}\n  law claim\n{law}\n")
}

const WITHIN: &str = "  notation within limit spent means spent is at most limit";

#[test]
fn example_checks_and_every_export_shows_only_plain_expressions() {
    assert!(passes(&["verdict"], EXAMPLE).contains("ALL PROOFS CHECK (Bean verified 4 laws)"));
    let saved = passes(&["emit", "bean"], EXAMPLE);
    assert!(saved.contains("    then (((price + 60) is at most 100))"), "{saved}");
    let lean = passes(&["emit", "lean"], EXAMPLE);
    let rocq = passes(&["emit", "rocq"], EXAMPLE);
    for output in [&saved, &lean, &rocq] {
        for word in ["notation", "within", "spare", "Notation "] {
            assert!(!output.contains(word), "{word}:\n{output}");
        }
    }
    let out = replay(EXAMPLE, &saved);
    assert!(out.status.success(), "{}", stderr(&out));
    assert!(stdout(&out).contains("ALL PROOFS CHECK (replayed 4 laws)"));
}

#[test]
fn a_notation_proves_exactly_what_its_plain_expression_proves() {
    let law = |claim: &str| format!("    for any n: Nat\n    given small: n is at most 3\n    then {claim}\n    arithmetic");
    passes(&["verdict"], &theory(WITHIN, &law("within 5 n")));
    passes(&["verdict"], &theory("", &law("n is at most 5")));
    // Swapped arguments state a different claim, which the facts do not prove.
    for claim in ["within n 5", "within 2 n"] {
        let with = bean(&["verdict"], &theory(WITHIN, &law(claim)), &[]);
        assert!(!with.status.success(), "{claim}");
    }
    rejected(&theory(WITHIN, &law("within 2 n")), "line 7");
}

#[test]
fn arguments_keep_their_grouping() {
    let declarations = "  notation twice x means x * 2";
    let law = "    then (twice (1 + 2)) is 6\n    arithmetic";
    let saved = passes(&["emit", "bean"], &theory(declarations, law));
    assert!(saved.contains("then (((1 + 2) * 2)) is 6"), "{saved}");
    rejected(&theory(declarations, "    then (twice (1 + 2)) is 5\n    arithmetic"), "line 5");
}

#[test]
fn a_notation_is_in_scope_only_between_its_declaration_and_removal() {
    let law = "    then within 5 3\n    arithmetic";
    passes(&["verdict"], &theory(WITHIN, law));
    let later = format!("theory Notation\n\n  law claim\n{law}\n\n{WITHIN}\n");
    rejected(&later, "(claim)");
    let removed = theory(&format!("{WITHIN}\n  remove notation within"), law);
    rejected(&removed, "(claim)");
    rejected(&theory("  remove notation within", law), "'remove notation' needs the name of a declared notation");
}

#[test]
fn a_binder_in_the_notation_never_captures_an_argument() {
    let declarations = "  notation spare limit spent means there is rest: Nat, spent + rest is limit";
    let captured = "    for any rest: Nat\n    then spare (rest + 1) rest\n    choose 1\n    arithmetic";
    rejected(&theory(declarations, captured), "notation 'spare' binds 'rest' itself. Rename 'rest' in its argument");
    let renamed = "    for any left: Nat\n    then spare (left + 1) left\n    choose 1\n    arithmetic";
    passes(&["verdict"], &theory(declarations, renamed));
}

#[test]
fn a_local_name_never_captures_a_name_the_notation_takes_from_the_theory() {
    let declarations = "  function base\n    returns Nat\n    7\n\n  notation above n means n is greater than base";
    passes(
        &["verdict"],
        &theory(declarations, "    then above 8\n    unfold base\n    arithmetic"),
    );
    for binder in [
        "    for any base: Nat\n    then above (base + 8)\n    arithmetic",
        "    then for every base: Nat, above (base + 8)\n    introduce x\n    arithmetic",
        "    then for every n: Nat, above (n + 8)\n    introduce base\n    unfold base\n    arithmetic",
    ] {
        let out = bean(&["verdict"], &theory(declarations, binder), &[]);
        assert!(!out.status.success() && out.stdout.is_empty(), "{binder}");
    }
    rejected(
        &theory(declarations, "    then for every base: Nat, above (base + 8)\n    introduce x\n    arithmetic"),
        "notation 'above' refers to 'base' from the theory. Rename the local 'base'",
    );
}

#[test]
fn malformed_and_clashing_notations_are_rejected() {
    let law = "    then 1 is 1\n    by definition";
    for (declarations, expected) in [
        ("  notation within limit spent", "expected 'notation NAME PARAMETERS means EXPRESSION'"),
        ("  notation and x means x", "'and' already has a meaning"),
        ("  notation same x x means x", "duplicate notation parameter 'x'"),
        ("  notation same same means same", "duplicate notation parameter 'same'"),
        (&format!("{WITHIN}\n{WITHIN}"), "'within' already has a meaning"),
        ("  function base\n    returns Nat\n    7\n  notation base x means x", "'base' already has a meaning"),
        (&format!("{WITHIN}\n  function within\n    returns Nat\n    7"), "'within' is a notation"),
        ("  notation all n means for every n: Nat, n is n", "the notation binds its own parameter 'n'"),
    ] {
        rejected(&theory(declarations, law), expected);
    }
    rejected(
        &theory(WITHIN, "    then within 5\n    arithmetic"),
        "notation 'within' needs 2 arguments",
    );
}

#[test]
fn a_notation_cannot_refer_to_itself_or_to_a_later_notation() {
    let law = "    then forever 1\n    arithmetic";
    rejected(&theory("  notation forever x means forever x", law), "(claim)");
    let later = "  notation first x means second x\n  notation second x means x is x";
    rejected(&theory(later, "    then first 1\n    by definition"), "(claim)");
    let earlier = "  notation second x means x is x\n  notation first x means second x";
    passes(&["verdict"], &theory(earlier, "    then first 1\n    by definition"));
}

#[test]
fn replay_rejects_a_saved_proof_that_declares_notation_or_changes_a_claim() {
    let source = theory(WITHIN, "    then within 5 3\n    arithmetic");
    let saved = passes(&["emit", "bean"], &source);
    assert!(replay(&source, &saved).status.success());
    let out = replay(&source, &format!("{saved}\n{WITHIN}\n"));
    assert!(
        !out.status.success() && stderr(&out).contains("expected a standalone proof with explicit steps"),
        "{}",
        stderr(&out)
    );
    let weaker = saved.replace("3 is at most 5", "3 is at most 9");
    assert_ne!(weaker, saved);
    let out = replay(&source, &weaker);
    assert!(
        !out.status.success() && stderr(&out).contains("does not match the current definitions"),
        "{}",
        stderr(&out)
    );
}

#[test]
fn notation_works_in_proof_steps_and_tactics() {
    let declarations = format!("{WITHIN}\n\n  tactic bound limit\n    have room: within $limit 3\n      arithmetic\n    use room");
    let source = theory(
        &declarations,
        "    for any cap: Nat\n    given big: within cap 3\n    then within cap 3\n    using bound cap",
    );
    let saved = passes(&["emit", "bean"], &source);
    assert!(saved.contains("have room: (3 is at most cap)"), "{saved}");
    assert!(replay(&source, &saved).status.success());
}
