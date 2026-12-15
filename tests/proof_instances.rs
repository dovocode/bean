mod common;

use common::bean;
use std::process::Output;
use std::sync::atomic::{AtomicUsize, Ordering};

const EXAMPLE: &str = include_str!("../examples/instances.bean");

const ROUTES: &str = "theory Routes
  proposition Fast : Nat -> Prop
    two : Fast 2
  proposition Cheap : Nat -> Prop
    three : Cheap 3
  proposition Offered : Nat -> Prop
    fast (n : Nat) (why : Fast n) : Offered n
    cheap (n : Nat) (why : Cheap n) : Offered n

  law two_is_fast
    then Fast 2
    use Fast.two

  law three_is_cheap
    then Cheap 3
    use Cheap.three

  law offer_fast
    for any n: Nat
    given why: Fast n
    then Offered n
    use Offered.fast n why

  law offer_cheap
    for any n: Nat
    given why: Cheap n
    then Offered n
    use Offered.cheap n why
";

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
        "bean-instances-{}-{}.bean",
        std::process::id(),
        NEXT_FILE.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::write(&path, saved).unwrap();
    let out = bean(&["replay"], source, &[path.to_str().unwrap()]);
    std::fs::remove_file(path).unwrap();
    out
}

fn routes(declarations: &str, claim: &str, proof: &str) -> String {
    format!("{ROUTES}\n{declarations}\n  law claim\n    then {claim}\n{proof}\n")
}

const ALL: &str = "  instance two_is_fast\n  instance three_is_cheap\n  instance offer_cheap\n  instance offer_fast";

fn steps_of(source: &str) -> String {
    let saved = passes(&["emit", "bean"], source);
    let (_, proof) = saved.rsplit_once("  law claim\n").unwrap();
    proof.lines().skip(1).map(str::trim).collect::<Vec<_>>().join("; ")
}

#[test]
fn example_checks_and_replays_from_apply_steps_only() {
    assert!(passes(&["verdict"], EXAMPLE).contains("ALL PROOFS CHECK (Bean verified 10 laws)"));
    let saved = passes(&["emit", "bean"], EXAMPLE);
    assert!(!saved.contains("instance"), "{saved}");
    let out = replay(EXAMPLE, &saved);
    assert!(out.status.success(), "{}", stderr(&out));
    assert!(stdout(&out).contains("ALL PROOFS CHECK (replayed 10 laws)"));
}

#[test]
fn exports_contain_the_resolved_steps_and_no_instance_search() {
    let lean = passes(&["emit", "lean"], EXAMPLE);
    assert!(lean.contains("apply ship_by_sorting"), "{lean}");
    let rocq = passes(&["emit", "rocq"], EXAMPLE);
    let (_, rocq_proofs) = rocq.split_once("Theorem ").unwrap();
    for export in [lean.as_str(), rocq_proofs] {
        for automation in ["instance", "infer_instance", "typeclasses eauto", "exact _", "grind", "bean_arithmetic"] {
            assert!(!export.contains(automation), "{automation}:\n{export}");
        }
    }
}

#[test]
fn the_newest_instance_is_tried_first_at_equal_priority() {
    // Both routes prove nothing for 3 through 'fast', so the order shows in the first step.
    let source = routes(ALL, "Offered 2", "    find instance");
    assert_eq!(steps_of(&source), "apply offer_fast; apply two_is_fast");
}

#[test]
fn a_higher_priority_is_tried_first_and_a_lower_one_last() {
    let both = "  proposition Any : Prop\n    first : Any\n    second : Any\n
  law by_first\n    then Any\n    use Any.first\n
  law by_second\n    then Any\n    use Any.second\n";
    let claim = "\n  law claim\n    then Any\n    find instance\n";
    let steps = |order: &str| steps_of(&format!("theory Order\n{both}\n{order}{claim}"));
    assert_eq!(steps("  instance by_first\n  instance by_second\n"), "apply by_second");
    assert_eq!(steps("  instance by_first priority 1001\n  instance by_second\n"), "apply by_first");
    assert_eq!(steps("  instance by_first\n  instance by_second priority 999\n"), "apply by_first");
}

#[test]
fn a_failed_premise_backtracks_to_the_next_instance_without_keeping_its_steps() {
    // 'offer_fast' matches Offered 3 but Fast 3 has no instance.
    let source = routes(ALL, "Offered 3", "    find instance");
    assert_eq!(steps_of(&source), "apply offer_cheap; apply three_is_cheap");
    let shown = passes(&["verdict", "--show-proof"], &source);
    assert!(
        shown.contains("find instance among offer_fast offer_cheap three_is_cheap two_is_fast found: apply offer_cheap → apply three_is_cheap"),
        "{shown}"
    );
    let saved = passes(&["emit", "bean"], &source);
    assert!(replay(&source, &saved).status.success());
}

#[test]
fn no_instance_is_rejected_in_every_mode() {
    rejected(&routes(ALL, "Offered 4", "    find instance"), "find instance found no instance");
    rejected(&routes("", "Offered 2", "    find instance"), "no instance is in scope");
}

#[test]
fn an_instance_is_in_scope_only_between_its_declaration_and_removal() {
    let later = format!(
        "{ROUTES}\n  instance offer_fast\n\n  law claim\n    then Offered 2\n    find instance\n\n  instance two_is_fast\n"
    );
    rejected(&later, "tried offer_fast.");
    let removed = routes(&format!("{ALL}\n  remove instance two_is_fast"), "Offered 2", "    find instance");
    rejected(&removed, "find instance found no instance");
    let named = routes(
        &format!("{ALL}\n  remove instance two_is_fast"),
        "Offered 2",
        "    find instance using two_is_fast",
    );
    assert_eq!(steps_of(&named), "apply offer_fast; apply two_is_fast");
}

#[test]
fn a_fact_of_one_law_is_tried_first_there_and_is_not_an_instance_elsewhere() {
    let local = format!(
        "{ROUTES}\n{ALL}\n\n  law local\n    given other: Fast 2\n    then Offered 2\n    find instance\n\n  law claim\n    then Offered 2\n    find instance\n"
    );
    let saved = passes(&["emit", "bean"], &local);
    assert!(saved.contains("    apply offer_fast\n    apply other\n"), "{saved}");
    assert_eq!(steps_of(&local), "apply offer_fast; apply two_is_fast");
    let leaked = format!(
        "{ROUTES}\n  instance offer_fast\n\n  law local\n    given other: Fast 2\n    then Offered 2\n    find instance\n\n  law claim\n    then Offered 2\n    find instance\n"
    );
    rejected(&leaked, "line 39: find instance found no instance: tried offer_fast.");
}

#[test]
fn only_an_earlier_proved_law_can_be_an_instance() {
    for (declaration, expected) in [
        ("  instance missing", "'instance' needs the name of an earlier law"),
        ("  instance Fast.two", "'instance' needs the name of an earlier law"),
        ("  instance offer_fast priority high", "expected a priority"),
        ("  instance offer_fast\n  instance offer_fast", "'offer_fast' is already an instance"),
        ("  remove instance offer_fast", "'remove instance' needs the name of a declared instance"),
    ] {
        rejected(&routes(declaration, "Offered 2", "    find instance"), expected);
    }
    rejected(
        &routes(ALL, "Offered 2", "    find instance using claim"),
        "'find instance using' needs an earlier law, not 'claim'",
    );
    rejected(
        &routes(ALL, "Offered 2", "    find instance among two_is_fast"),
        "expected 'find instance' or 'find instance using LAWS'",
    );
}

#[test]
fn a_wrong_instance_cannot_prove_a_false_claim() {
    // The instance list never widens what 'apply' accepts.
    rejected(&routes(ALL, "Fast 3", "    find instance"), "find instance found no instance");
    rejected(&routes(ALL, "Cheap 2", "    find instance using three_is_cheap"), "find instance found no instance");
}

#[test]
fn an_endless_instance_chain_stops_and_resolution_continues_or_reports_the_limit() {
    let looping = "theory Loop
  proposition Ready : Nat -> Prop
    start : Ready 0
    wait (n : Nat) (later : Ready (n + 1)) : Ready n

  law ready_now
    then Ready 0
    use Ready.start

  law ready_later
    for any n: Nat
    given later: Ready (n + 1)
    then Ready n
    use Ready.wait n later

  instance ready_now
  instance ready_later
";
    let stuck = format!("{looping}\n  law claim\n    then Ready 1\n    find instance\n");
    rejected(&stuck, "find instance found no instance within 32 nested premises");
    let saved_by_fallback = format!("{looping}\n  law claim\n    then Ready 0\n    find instance\n");
    assert_eq!(steps_of(&saved_by_fallback), "apply ready_now");
}

#[test]
fn replay_rejects_a_changed_step_and_an_unresolved_step() {
    let source = routes(ALL, "Offered 3", "    find instance");
    let saved = passes(&["emit", "bean"], &source);
    let wrong = saved.replace("apply three_is_cheap", "apply two_is_fast");
    assert_ne!(wrong, saved);
    let out = replay(&source, &wrong);
    assert!(!out.status.success() && out.stdout.is_empty(), "{}", stderr(&out));
    for unresolved in [
        saved.replace("    apply offer_cheap\n    apply three_is_cheap", "    find instance"),
        format!("{saved}\n  instance offer_cheap\n"),
    ] {
        assert_ne!(unresolved, saved);
        let out = replay(&source, &unresolved);
        assert!(
            !out.status.success() && stderr(&out).contains("expected a standalone proof with explicit steps"),
            "{}",
            stderr(&out)
        );
    }
}

#[test]
fn resolution_works_inside_choices_tactics_and_before_other_steps() {
    let source = format!(
        "{ROUTES}\n{ALL}\n\n  tactic offer law\n    find instance using $law\n
  law claim\n    then Offered 2 and (Offered 3 and (Offered 4 implies Offered 4))\n    both\n    using offer two_is_fast\n    both\n    first that works\n      try\n        apply offer_fast\n        find instance\n      try\n        find instance\n    tautology\n"
    );
    let saved = passes(&["emit", "bean"], &source);
    assert!(saved.contains("fail") && saved.contains("apply three_is_cheap"), "{saved}");
    assert!(replay(&source, &saved).status.success());
    passes(&["emit", "lean"], &source);
    passes(&["emit", "rocq"], &source);
}
