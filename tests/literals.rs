mod common;
use common::bean;

#[test]
fn print_preserves_unicode_quotes_and_hashes_but_ignores_trailing_comments() {
    let source = include_str!("../examples/receipt_text.bean");
    let out = bean(&["run"], source, &["receipt(42)"]);
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        text.starts_with("Order #7 🫘\nCafe\u{301} \"to go\" \\ %s: 42\n\n42 : Int"),
        "{text}"
    );
    let broken = source.replace("🫘\"", "🫘");
    let err = bean(&["emit", "go"], &broken, &[]);
    assert!(!err.status.success() && err.stdout.is_empty());
    assert!(String::from_utf8_lossy(&err.stderr).contains("unterminated string"));
}

#[test]
fn quantifying_over_a_higher_universe_still_gives_a_proposition() {
    let source = include_str!("../examples/universes.bean");
    for term in [
        "for every A: Type 1, True",
        "for every p: Prop, p implies p",
    ] {
        let out = bean(&["type"], source, &[term]);
        assert_eq!(
            String::from_utf8_lossy(&out.stdout).trim(),
            format!("{term} : Prop")
        );
    }
    for term in ["True and Nat", "True or Type", "for every x: Nat, x"] {
        let out = bean(&["type"], source, &[term]);
        assert!(!out.status.success() && out.stdout.is_empty(), "{term}");
    }
}
