mod common;
use common::bean;
use std::fs;
use std::process::Command;

const RECEIPT: &str = include_str!("../examples/receipt_history.bean");
const AUDIT: &str = "examples/receipt_audit.bean";

#[test]
fn hiding_retains_each_possible_history_after_the_concrete_state_merges() {
    let check = |source: &str, extra: &[&str]| {
        let mut args = vec![AUDIT, "--hide", "method"];
        args.extend(extra);
        bean(&["refine"], source, &args)
    };
    assert!(!bean(&["refine"], RECEIPT, &[AUDIT]).status.success());
    let result = check(RECEIPT, &[]);
    assert!(result.status.success(), "{result:?}");
    assert!(String::from_utf8_lossy(&result.stdout).contains("5 history states"));
    for flags in [
        &["--check-liveness"][..],
        &["--hide", "absent"],
        &["--map", "method = 1"],
        &["--hide", "phase", "--hide", "receipt"],
    ] {
        assert!(!check(RECEIPT, flags).status.success());
    }
    let renamed = RECEIPT.replace("receipt", "slip");
    assert!(check(&renamed, &["--map", "receipt = slip"])
        .status
        .success());
    let bad = RECEIPT.replace(
        "  always",
        "  rule reset\n    when phase is 2\n    set phase to 0\n  always",
    );
    let result = check(&bad, &[]);
    assert!(!result.status.success());
    assert!(
        String::from_utf8_lossy(&result.stderr).contains("print -> close -> reset"),
        "{result:?}"
    );
}

#[test]
fn interrupted_layers_resume_in_order_and_reject_a_changed_prefix() {
    let dir = std::env::temp_dir().join(format!("bean-resume-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let path = dir.join("first");
    let copy = dir.join("second");
    let p = path.to_str().unwrap();
    let q = copy.to_str().unwrap();
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_bean"))
            .args(["check", "examples/raft_election.bean", "--graph"])
            .args(args)
            .output()
            .unwrap()
    };
    let fresh = run(&[]);
    assert!(fresh.status.success());
    let paused = run(&["--checkpoint", p, "--pause-after", "2"]);
    assert!(!paused.status.success() && paused.stdout.is_empty());
    assert!(String::from_utf8_lossy(&paused.stderr).contains("paused after"));
    let first = fs::read_to_string(p).unwrap();
    assert!(!run(&["--checkpoint", p]).status.success());
    assert_eq!(fs::read_to_string(p).unwrap(), first);
    assert!(
        !run(&["--resume", p, "--checkpoint", q, "--pause-after", "1"])
            .status
            .success()
    );
    let second = fs::read_to_string(q).unwrap();
    assert!(second.starts_with(&first) && second.len() > first.len());
    fs::write(q, format!("{second}incomplete")).unwrap();
    let resumed = run(&["--resume", q]);
    assert!(resumed.status.success(), "{resumed:?}");
    assert!(String::from_utf8_lossy(&resumed.stderr).contains("Replayed 3 checked layers"));
    assert_eq!(fresh.stdout, resumed.stdout);
    assert!(!bean(&["check"], RECEIPT, &["--resume", q]).status.success());
    fs::write(p, format!("{first}forged\n")).unwrap();
    assert!(!run(&["--resume", p]).status.success());
    assert!(!run(&["--pause-after", "2"]).status.success());
    fs::remove_dir_all(dir).unwrap();
}
