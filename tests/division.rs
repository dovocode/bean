mod common;
use common::bean;

fn rejects_undefined(source: &str) {
    for command in [
        &["verdict"][..],
        &["emit", "lean"],
        &["emit", "rocq"],
        &["emit", "rust"],
        &["emit", "go"],
        &["emit", "typescript"],
    ] {
        let out = bean(command, source, &[]);
        let message = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success() && out.stdout.is_empty(),
            "{command:?} accepted {source}"
        );
        assert!(message.contains("divisor"), "{command:?} {message}");
    }
}

#[test]
fn undefined_expressions_cannot_prove_their_own_equality() {
    for op in ["/", "%"] {
        rejects_undefined(&format!(
            "program Undefined
  fn quotient(a: Int, b: Int) -> Int
    a {op} b
  law hidden
    for any x: Int
    then quotient(x, 0) is quotient(x, 0)"
        ));
        rejects_undefined(&format!(
            "program Undefined
  law hidden
    for any x: Int
    then x {op} 0 is x {op} 0"
        ));
    }
}

#[test]
fn a_standalone_refinement_validator_needs_a_defined_predicate() {
    rejects_undefined(
        "program Invalid
  type Small = Int where 1 / it > 0
  law example
    then 1 is 1",
    );
}

#[test]
fn a_later_condition_cannot_justify_an_earlier_denominator() {
    rejects_undefined(
        "program Ordering
  fn divide(a: Int, b: Int) -> Int
    requires a / b > 0
    requires b > 0
    a / b
  law ok
    then 1 is 1",
    );
}

#[test]
fn guards_follow_bindings_and_callback_arguments() {
    let source = "program Guarded
  fn use_input(f: fn(Int) -> Int, n: Int) -> Int
    f(n)
  fn split(x: Int, parts: Int) -> Int
    let d = parts - 1
    if d == 0 then 0 else use_input(y => x / y, d)
  law example
    then split(-7, 4) is -2";
    for cmd in [&["verdict"][..], &["emit", "lean"], &["emit", "rocq"]] {
        let result = bean(cmd, source, &[]);
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
    }
    rejects_undefined(&source.replace("d == 0", "d < 0"));
}

#[test]
fn signed_division_and_remainder_round_toward_zero() {
    let source = include_str!("../examples/signed_division.bean");
    for (command, markers) in [
        ("lean", ["Int.tdiv", "Int.tmod"]),
        ("rocq", ["Z.quot", "Z.rem"]),
    ] {
        let out = bean(&["emit", command], source, &[]);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let text = String::from_utf8(out.stdout).unwrap();
        for marker in markers {
            assert!(text.contains(marker));
        }
    }
    for (input, expected) in [
        ("quotient(-7, 3)", -2),
        ("quotient(7, -3)", -2),
        ("remainder(-7, 3)", -1),
        ("remainder(7, -3)", 1),
    ] {
        let out = bean(&["run"], source, &[input]);
        assert!(
            out.status.success()
                && String::from_utf8_lossy(&out.stdout).starts_with(&format!("{expected} : Int"))
        );
    }
}
