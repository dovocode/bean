mod common;
use common::bean;
use std::process::Command;

#[test]
fn version_matches_the_build_and_needs_no_source_file() {
    let out = Command::new(env!("CARGO_BIN_EXE_bean"))
        .arg("--version")
        .output()
        .unwrap();
    assert!(out.status.success());
    assert_eq!(
        String::from_utf8(out.stdout).unwrap().trim(),
        concat!("bean ", env!("CARGO_PKG_VERSION"))
    );
}

#[test]
fn checking_a_library_does_not_run_its_io_functions() {
    let source = "program Library
  io fn report(x: Int) -> Int
    print \"ran report\"
    x + 1";
    let checked = bean(&["check"], source, &[]);
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );
    assert!(!String::from_utf8_lossy(&checked.stdout).contains("ran report"));
    let executed = bean(&["run"], source, &["report(41)"]);
    let text = String::from_utf8_lossy(&executed.stdout);
    assert!(
        executed.status.success() && text.contains("ran report") && text.contains("42 : Int"),
        "{text}"
    );
    assert!(!bean(&["run"], source, &["report(false)"]).status.success());
}

#[test]
fn list_checks_imports_and_indexes_signatures_without_running_effects() {
    let run = || {
        Command::new(env!("CARGO_BIN_EXE_bean"))
            .args(["list", "lib/base.bean"])
            .env("PATH", "")
            .output()
            .unwrap()
    };
    let result = run();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert_eq!(result.stdout, run().stdout);
    let list = String::from_utf8(result.stdout).unwrap();
    for line in [
        "enum Result<A, E>",
        "  ok(value: A)",
        "  err(error: E)",
        "function result_bind<A, B, E>(next: fn(A) -> Result<B, E>, outcome: Result<A, E>) -> Result<B, E>",
        "law result_bind_short_circuits_err<A, B, E>(next: fn(A) -> Result<B, E>, error: E)",
    ] {
        assert_eq!(list.lines().filter(|s| *s == line).count(), 1, "{line}");
    }
    assert_eq!(list.lines().filter(|s| s.starts_with("law ")).count(), 82);
    let source = "program Shop
  io fn report(x: Int) -> Int
    print \"ran report\"
    x
  law broken (for any x: Int)
    x == x + 1";
    let bad = bean(&["list"], source, &[]);
    assert!(!bad.status.success() && bad.stdout.is_empty());
    let ok = bean(&["list"], &source.replace("x + 1", "x"), &[]);
    let text = String::from_utf8_lossy(&ok.stdout);
    assert!(
        ok.status.success()
            && text.contains("io function report(x: Int) -> Int")
            && !text.contains("ran report")
    );
    assert!(
        !bean(&["list"], include_str!("../examples/choices.bean"), &[])
            .status
            .success()
    );
}
