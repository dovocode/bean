mod common;
use common::bean;

const INPUT: &str = "theory Confirm
  law needs_stock
    for any stock: Nat
    then stock is greater than 0
    search
      assumption
  law next
    then True
    solve";

#[test]
fn json_keeps_statuses_and_original_locations() {
    for (proof, code, status) in [
        ("search\n      assumption", 3, "disproved"),
        ("law disproved", 2, "unverified"),
        ("solve", 3, "disproved"),
    ] {
        let input = INPUT.replace("search\n      assumption", proof);
        let out = bean(&["verdict"], &input, &["--all", "--json", "--show-proof"]);
        let text = String::from_utf8(out.stdout).unwrap();
        assert_eq!(
            out.status.code(),
            Some(code),
            "{text} {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(out.stderr.is_empty());
        assert!(
            text.contains(&format!(r#""law":"needs_stock","status":"{status}""#)),
            "{text}"
        );
        assert!(text.contains(r#""law":"next","status":"verified""#));
        assert!(
            text.contains(r#""line":2"#) && text.contains("⊢ True"),
            "{text}"
        );
        if code == 3 {
            assert!(text.contains("counterexample: stock = 0"));
        }
    }
    let valid = INPUT
        .replace("greater than 0", "at least 0")
        .replace("search\n      assumption", "arithmetic");
    let out = bean(&["verdict"], &valid, &["--all", "--json"]);
    assert_eq!(
        out.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&out.stdout)
    );
    assert!(String::from_utf8(out.stdout)
        .unwrap()
        .contains(r#""verified":2,"unverified":0,"disproved":0"#));
    for cmd in [&["verdict"][..], &["emit", "bean"], &["emit", "rocq"]] {
        let out = bean(cmd, &valid, &["--json"]);
        assert!(!out.status.success() && out.stdout.is_empty());
    }
}

#[test]
fn formatting_preserves_indentation_comments_and_proof_meaning() {
    let source = INPUT.replace("  law next", "  # Second claim 🫘\n  law next");
    let messy = source.replace('\n', "  \r\n") + "   ";
    let output = bean(&["format"], &messy, &[]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let clean = String::from_utf8(output.stdout).unwrap();
    assert_eq!(clean, source + "\n");
    assert_eq!(bean(&["format"], &clean, &[]).stdout, clean.as_bytes());
    assert!(bean(&["format"], &clean, &["--check"]).status.success());
    assert!(!bean(&["format"], &messy, &["--check"]).status.success());
    for text in [&clean, &messy] {
        assert_eq!(bean(&["verdict"], text, &["--all"]).status.code(), Some(3));
    }
}
