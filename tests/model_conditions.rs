mod common;
use common::bean;

#[test]
fn enabled_follows_alternatives_and_hides_the_middle_state() {
    let source = include_str!("../examples/choices.bean");
    for command in [
        &["check"][..],
        &["prove"],
        &["emit", "rust"],
        &["emit", "go"],
        &["emit", "typescript"],
    ] {
        let out = bean(command, source, &[]);
        assert!(
            out.status.success(),
            "{command:?} {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    let broken = source.replace("then door = open", "then door = shut");
    let out = bean(&["check"], &broken, &[]);
    assert!(
        !out.status.success()
            && String::from_utf8_lossy(&out.stderr).contains("violated after 0 steps")
    );
}

#[test]
fn enabled_uses_simultaneous_updates_and_automatic_queue_guards() {
    let source = "model Transfer
  left = 1
  right = 0
  queue jobs of (1..2) max 1

  rule swap
    then left = right
    then right = left

  rule send
    when left == 0 and right == 1
    push right to jobs

  rule receive
    pop jobs

  rule offline
    when false
    then left = 0

  always not enabled(offline)
  whenever jobs is empty and left == 1, enabled(swap, send)
  whenever jobs is full, not enabled(send) and enabled(receive)
  whenever enabled(send), enabled(send, receive)";
    let out = bean(&["check"], source, &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    for broken in [
        source.replace("enabled(offline)", "enabled(missing)"),
        source.replace("enabled(send, receive)", "enabled(send, receive, swap)"),
        source.replace("rule send", "always enabled(swap)\n  rule send"),
    ] {
        let out = bean(&["check"], &broken, &[]);
        assert!(!out.status.success() && String::from_utf8_lossy(&out.stderr).contains("line "));
    }
}

#[test]
fn parameters_definitions_and_conditionals_respect_precedence() {
    let source = "model Orders
  for any capacity >= 1
  used = 0
  define price = 1 + 2 * capacity # multiply before adding
  define total = if used == 0 then 0 else price * used
  rule reserve
    when used < capacity
    then used += 1
  whenever used == 2, total == 10";
    let args = ["--param", "capacity=2"];
    let ok = bean(&["check"], source, &args);
    assert!(
        ok.status.success(),
        "{}",
        String::from_utf8_lossy(&ok.stderr)
    );
    let wrong = bean(&["check"], &source.replace("1 + 2", "(1 + 2)"), &args);
    assert!(String::from_utf8_lossy(&wrong.stderr).contains("violated after 2 steps"));
    let invalid = bean(&["check"], &source.replace("2 * capacity", "2 *"), &args);
    assert!(String::from_utf8_lossy(&invalid.stderr).contains("line 4"));
    assert!(!bean(&["check"], source, &["--param", "capacity=0"])
        .status
        .success());
}

#[test]
fn the_same_label_in_two_enums_does_not_make_their_values_interchangeable() {
    let source = "model Kinds
  enum Payment: paid, waiting
  enum Shipping: sent, waiting
  payment: Payment = waiting
  shipping: Shipping = waiting
  rule ship
    when payment is paid
    then shipping = sent
  always payment is waiting and shipping is waiting";
    let bad = source.replace("waiting and shipping is waiting", "shipping");
    for command in [
        &["check"][..],
        &["prove"],
        &["emit", "rust"],
        &["emit", "go"],
        &["emit", "typescript"],
    ] {
        let good = bean(command, source, &[]);
        assert!(
            good.status.success(),
            "{}",
            String::from_utf8_lossy(&good.stderr)
        );
        let out = bean(command, &bad, &[]);
        assert!(!out.status.success() && out.stdout.is_empty());
        assert!(String::from_utf8_lossy(&out.stderr).contains("state type mismatch"));
    }
}
