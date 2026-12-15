mod common;

use common::bean;

const EXAMPLE: &str = include_str!("../examples/dependent_equality.bean");

#[test]
fn move_a_record_and_its_proof_together() {
    let saved = bean(&["emit", "bean"], EXAMPLE, &["--offline"]);
    assert!(
        saved.status.success(),
        "{}",
        String::from_utf8_lossy(&saved.stderr)
    );
    let proof = String::from_utf8(saved.stdout).unwrap();
    assert!(!proof.contains("prove automatically"));
    assert!(proof.contains("choose record\n    assumption"), "{proof}");
    assert!(proof.contains("rewrite step1 in record"), "{proof}");
    let out = bean(&["verdict"], &proof, &["--search-budget", "1"]);
    assert!(out.status.success());
    assert!(String::from_utf8_lossy(&out.stdout).contains("verified 7 laws"));
}

#[test]
fn a_search_can_join_computed_indices_at_a_common_key() {
    let source = EXAMPLE.replace(
        "prove automatically",
        "search\n      assumption\n      construct\n      use equal indices\n      choose any value",
    );
    let out = bean(&["verdict"], &source, &["--all"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn a_missing_link_never_moves_a_record_to_an_unrelated_key() {
    for (from, to) in [
        (
            "given second_eq: target is middle",
            "given second_eq: first is middle",
        ),
        ("given same_col: c2 is c1", ""),
        (
            "given step2: tag target is tag middle",
            "given step2: tag first is tag middle",
        ),
        ("given valid: Valid first record", ""),
    ] {
        let broken = EXAMPLE.replace(from, to);
        let out = bean(&["verdict"], &broken, &["--all"]);
        let report = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(2), "{from}: {report}");
        assert!(
            report.contains("6 verified, 1 unverified, 0 disproved"),
            "{report}"
        );
        for target in ["bean", "lean", "rocq"] {
            let out = bean(&["emit", target], &broken, &[]);
            assert!(
                !out.status.success() && out.stdout.is_empty(),
                "{from}: {target}"
            );
        }
    }
}
