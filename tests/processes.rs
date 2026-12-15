mod common;
use common::bean;

const INPUT: &str = include_str!("../examples/checkout_process.bean");

fn check(source: &str) -> String {
    let out = bean(&["check"], source, &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).unwrap()
}

fn fails(source: &str, expected: &str) {
    let out = bean(&["check"], source, &[]);
    let error = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && error.contains(expected), "{error}");
}

#[test]
fn await_and_jumps_preserve_every_interleaving_and_the_assertion_location() {
    assert!(check(INPUT).contains("9 reachable states and 13 enabled transitions"));
    let bad = INPUT.replace("waiting is 0 or ", "");
    fails(
        &bad,
        "line 15 in cashier check payment: assert waiting is 1",
    );
    fails(&bad, "step 2: customer leave");
    fails(
        &INPUT.replace("await paid is 1", "await paid is 0"),
        "cashier finished",
    );
}

#[test]
fn splitting_one_step_opens_a_race_and_updates_read_the_old_state() {
    let transfer = "model Transfer
  left = 1
  right = 0
  process bank:
    step swap
      set left to right
      set right to left
  always left + right is 1
  whenever bank finished, right is 1";
    assert!(check(transfer).contains("2 reachable states"));
    fails(
        &transfer.replace("      set right", "    step deposit\n      set right"),
        "step 1: bank swap",
    );
}

#[test]
fn a_last_step_can_loop_or_jump_back_to_an_earlier_label() {
    let source = "model Retry
  process worker:
    step begin
      skip
    step retry
      go to retry or begin
  always worker at begin or worker at retry
  never gets stuck";
    assert!(check(source).contains("2 reachable states and 3 enabled transitions"));
    fails(
        &source.replace("retry or begin", "other"),
        "line 6: unknown step 'other'",
    );
    fails(
        &source.replace("step retry", "step begin"),
        "duplicate step 'begin'",
    );
    fails(
        &source.replace("skip", "finish\n      skip"),
        "a jump must end the step",
    );
    fails(
        &source.replace("skip", "set worker position to 0"),
        "use a jump",
    );
    fails(
        &source.replace("  always", "  or rule worker retry\n    when true\n  always"),
        "add choices inside process step",
    );
}

#[test]
fn fair_steps_finish_but_an_unfair_stutter_can_wait_forever() {
    let model = "model Line
  process worker:
    step deliver
      must run eventually
      skip
  eventually worker finished";
    check(model);
    fails(
        &model.replace("      must run eventually\n", ""),
        "stutters forever",
    );
}

#[test]
fn two_atomic_writers_observe_different_previous_values() {
    use std::sync::{
        atomic::{AtomicI32, Ordering},
        Barrier,
    };
    let model = include_str!("../examples/atomic_counter.bean");
    let graph = bean(&["check"], model, &["--graph"]);
    assert!(graph.status.success());
    let text = String::from_utf8(graph.stdout).unwrap();
    let outcomes: Vec<_> = text
        .lines()
        .filter(|line| line.contains("total = 2"))
        .collect();
    assert_eq!(outcomes.len(), 2);
    for (a, b) in [(0, 1), (1, 0)] {
        assert!(outcomes
            .iter()
            .any(|line| line.contains(&format!("first saw = {a}, second saw = {b}"))));
    }
    let counter = AtomicI32::new(0);
    let start = Barrier::new(2);
    let add = || {
        start.wait();
        counter.fetch_add(1, Ordering::SeqCst)
    };
    let (a, b) = std::thread::scope(|s| {
        let first = s.spawn(add);
        let b = add();
        (first.join().unwrap(), b)
    });
    let total = counter.load(Ordering::SeqCst);
    assert!(outcomes.iter().any(|line| line.contains(&format!(
        "total = {total}, first saw = {a}, second saw = {b}"
    ))));
    fails(
        &model.replace("set first saw to total", "set first saw to total + 1"),
        "first saw + second saw",
    );
}

#[test]
fn closing_a_full_channel_returns_the_unsent_item_and_drains_exactly_once() {
    use std::sync::mpsc::{sync_channel, TryRecvError, TrySendError};
    let (sender, receiver) = sync_channel(1);
    sender.try_send(1).unwrap();
    assert_eq!(sender.try_send(2), Err(TrySendError::Full(2)));
    drop(sender);
    assert_eq!(receiver.try_recv(), Ok(1));
    assert_eq!(receiver.try_recv(), Err(TryRecvError::Disconnected));

    let model = include_str!("../examples/closing_channel.bean");
    assert!(check(model).contains("8 reachable states"));
    fails(&model.replace("pop inbox", "skip"), "assert inbox is empty");
    fails(
        &model.replace("set returned to 2", "set returned to 0"),
        "returned is 2",
    );
}
