mod common;
use common::bean;

const MODEL: &str = include_str!("../examples/choices.bean");

#[test]
fn emits_both_roots_and_every_labeled_transition() {
    let output = bean(&["check"], MODEL, &["--graph"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(
        String::from_utf8(output.stdout).unwrap(),
        concat!(
            "digraph Bean {\n",
            "  0 [label=\"door = shut\", initial=true];\n",
            "  1 [label=\"door = open\", initial=true];\n",
            "  0 -> 0 [label=\"choose\"];\n",
            "  0 -> 1 [label=\"choose\"];\n",
            "  0 -> 0 [label=\"stay\"];\n",
            "  1 -> 0 [label=\"reset\"];\n",
            "}\n"
        )
    );
}

#[test]
fn the_second_root_counts_for_safety_and_progress() {
    for claim in [
        "always door is shut",
        "eventually door is shut",
        "on every run eventually door is shut",
    ] {
        let changed = MODEL.replace("never gets stuck", claim);
        let output = bean(&["check"], &changed, &["--graph"]);
        let error = String::from_utf8(output.stderr).unwrap();
        assert!(!output.status.success() && output.stdout.is_empty());
        assert!(error.contains("initial: door = open"), "{error}");
    }
}

const SWAP: &str = include_str!("../examples/swap.bean");

#[test]
fn branches_read_the_same_state_and_all_roots_enter_the_symbolic_base_case() {
    let repeated = SWAP.replace("  rule turn", "  also start with right = size\n  rule turn");
    let checked = bean(&["check"], &repeated, &["--graph", "--param", "size=3"]);
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );
    let graph = String::from_utf8(checked.stdout).unwrap();
    assert_eq!(graph.matches("initial=true").count(), 2);
    assert_eq!(graph.matches(" -> ").count(), 4);
    assert!(
        graph.contains("0 -> 1") && graph.contains("1 -> 0"),
        "{graph}"
    );
    assert!(bean(&["prove"], SWAP, &[]).status.success());
    let broken = SWAP.replace("left + right == size", "left == 0");
    let output = bean(&["prove"], &broken, &[]);
    let error = String::from_utf8(output.stderr).unwrap();
    assert!(
        !output.status.success() && error.contains("disproved after 0 steps"),
        "{error}"
    );
    assert!(error.contains("right = 0"), "{error}");
    for target in ["rust", "go", "typescript"] {
        let out = bean(&["emit", target], &broken, &[]);
        assert!(!out.status.success() && out.stdout.is_empty());
    }
}

#[test]
fn refinement_checks_initial_membership_even_for_reachable_states() {
    let single = MODEL.replace("  also start with door = open\n", "");
    let model = concat!(env!("CARGO_MANIFEST_DIR"), "/examples/choices.bean");
    assert!(bean(&["refine"], &single, &[model]).status.success());
    let result = bean(&["refine", model], &single, &[]);
    let error = String::from_utf8(result.stderr).unwrap();
    assert!(
        !result.status.success()
            && error.contains("door = open")
            && error.contains("not an abstract initial"),
        "{error}"
    );
}

#[test]
fn invalid_roots_and_branches_do_not_publish_a_partial_graph() {
    for (model, expected) in [
        (
            MODEL.replace(
                "  also start",
                "  queue jobs of (1..2) max 2\n  also start with jobs len = 42\n  also start",
            ),
            "queue storage",
        ),
        (
            MODEL.replace(
                "  also start",
                "  set seen of Position\n  also start with seen open = 42\n  also start",
            ),
            "set storage",
        ),
        (
            MODEL.replace("with door =", "with window ="),
            "unknown field",
        ),
        (
            MODEL.replace("with door =", "with door = shut, door ="),
            "duplicate initial field",
        ),
        (
            MODEL.replace("with door = open", "with door = closed"),
            "not a state",
        ),
        (
            MODEL.replace("or rule choose", "or rule toss"),
            "earlier rule",
        ),
        (
            MODEL.replace("or rule choose", "rule choose"),
            "duplicate action",
        ),
        (
            SWAP.replace("with left = size", "with left = right"),
            "initial value",
        ),
        (
            SWAP.replace("with left = size", "with left = size + 2147483647"),
            "overflow",
        ),
    ] {
        let params = if model.starts_with("model Swap") {
            vec!["--graph", "--param", "size=3"]
        } else {
            vec!["--graph"]
        };
        let result = bean(&["check"], &model, &params);
        let error = String::from_utf8(result.stderr).unwrap();
        assert!(
            !result.status.success() && result.stdout.is_empty() && error.contains(expected),
            "{expected}: {error}"
        );
    }
    let limited = bean(&["check"], MODEL, &["--graph", "--max-states", "1"]);
    assert!(!limited.status.success() && limited.stdout.is_empty());
    assert!(String::from_utf8(limited.stderr)
        .unwrap()
        .contains("state limit"));
    assert!(!bean(&["prove"], MODEL, &["--graph"]).status.success());
}
