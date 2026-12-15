mod common;

use common::bean;

const INBOX: &str = include_str!("targets/inbox.bean");

#[test]
fn push_and_pop_respect_the_declared_capacity() {
    let checked = bean(&["check"], INBOX, &[]);
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );
    let report = String::from_utf8(checked.stdout).unwrap();
    assert!(
        report.contains("7 reachable states") && report.contains("12 enabled transitions"),
        "{report}"
    );
}

#[test]
fn invalid_ranges_values_and_direct_storage_updates_are_rejected() {
    for (from, to, reason) in [
        ("1..2", "1..oops", "queue range"),
        ("1..2", "1..0", "queue range"),
        ("push 1", "push 0", "outside"),
        ("push 2", "push 1 + 2", "outside"),
        ("pop jobs", "set jobs len to 9", "queue storage"),
    ] {
        let out = bean(&["emit", "typescript"], &INBOX.replace(from, to), &[]);
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success() && out.stdout.is_empty() && error.contains(reason),
            "{to}: {error}"
        );
    }
}

#[test]
fn only_selected_queue_operations_guard_the_whole_action() {
    let model = "model Intake
  queue jobs of (1..2) max 2
  ticket starts at 0

  action submit
    if ticket > 0
      push ticket to jobs
    increase ticket by 1

  action process
    pop jobs

  always ticket <= 3 and length of jobs >= 0
  always jobs is empty or front of jobs is at least 1";
    let out = bean(&["check"], model, &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let wrong = model.replace("ticket <= 3", "ticket <= 2");
    let out = bean(&["check"], &wrong, &[]);
    let error = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success() && error.contains("ticket = 3"),
        "{error}"
    );
    let blocked = model.replace("ticket > 0", "ticket >= 0");
    let out = bean(&["check"], &format!("{blocked}\n  never deadlocks"), &[]);
    let error = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success() && error.contains("deadlock") && error.contains("ticket = 0"),
        "{error}"
    );
}
