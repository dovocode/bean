mod common;
use common::bean;

const BATCHES: &str = include_str!("../examples/payment_batches.bean");

fn receipts() -> String {
    include_str!("../examples/payment_receipts.bean").replace(
        "payment_batches.bean",
        concat!(env!("CARGO_MANIFEST_DIR"), "/examples/payment_batches.bean"),
    )
}

fn verify(source: &str, checks: &[&str]) {
    let out = bean(&["verdict"], source, &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let report = String::from_utf8_lossy(&out.stdout);
    assert!(
        !report.contains("Read ") && !report.contains("Paid "),
        "{report}"
    );
    for check in checks {
        assert!(report.contains(check), "missing {check} in {report}");
    }
}

fn reject(source: &str, reason: &str) {
    for command in [
        &["verdict"][..],
        &["emit", "rust"],
        &["emit", "go"],
        &["emit", "typescript"],
        &["emit", "lean"],
        &["emit", "rocq"],
    ] {
        let out = bean(command, source, &[]);
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success() && out.stdout.is_empty(),
            "{command:?} accepted {source}"
        );
        assert!(
            error.contains(reason),
            "{command:?} expected {reason} in {error}"
        );
    }
}

#[test]
fn positive_amounts_are_checked_before_parallel_work_or_printing() {
    verify(
        &receipts(),
        &[
            "pay_batch_calls_charge",
            "countdown_calls_countdown",
            "pay_countdown_calls_charge",
            "receipt_calls_report",
            "receipt_calls_charge",
        ],
    );
    for (call, result) in [
        ("pay_batch(both(one(0), one(7)))", "7 : Int"),
        ("pay_countdown(3)", "6 : Int"),
        ("receipt(0)", "0 : Int"),
        ("receipt(7)", "Paid 7\n7 : Int"),
    ] {
        let out = bean(&["run"], &receipts(), &[call, "--verify-parallel"]);
        assert!(
            out.status.success() && out.stdout.starts_with(result.as_bytes()),
            "{call} {out:?}"
        );
    }
}

#[test]
fn parallel_matches_and_explicit_folds_check_the_leaf_value() {
    let unsafe_batch = BATCHES.replace(
        "amount => if amount is greater than 0 then charge(amount) else 0",
        "charge",
    );
    reject(&unsafe_batch, "Check the call to 'charge' in 'pay_batch'");
    let fold = unsafe_batch.replace("match batch", "fold batch").replace(
        "total(payment, left) + total(payment, right)",
        "left + right",
    );
    reject(&fold, "Check the call to 'charge' in 'pay_batch'");
}

#[test]
fn bend_checks_the_callback_and_the_next_state_separately() {
    let wrong_amount = receipts().replace("payment(remaining)", "payment(remaining - 1)");
    reject(
        &wrong_amount,
        "Check the call to 'charge' in 'pay_countdown'",
    );
    let out = bean(&["verdict"], &wrong_amount, &[]);
    let error = String::from_utf8_lossy(&out.stderr);
    assert!(
        error.contains("checks this step independently")
            && error.contains("countdown.remaining = 1"),
        "{error}"
    );
    reject(
        &receipts().replace("fork(remaining - 1)", "fork(remaining - 2)"),
        "Check the call to 'countdown' in 'countdown'",
    );
    reject(
        &receipts().replace("fork(remaining - 1)", "fork(charge(remaining - 1))"),
        "Check the call to 'charge' in 'countdown'",
    );
}

#[test]
fn io_checks_arguments_printed_values_and_the_return_expression() {
    reject(
        &receipts().replace(
            "if amount is greater than 0 then report",
            "if amount is at least 0 then report",
        ),
        "Check the call to 'report' in 'receipt'",
    );
    reject(
        &receipts().replace(
            "payment(amount)\n    amount",
            "payment(amount - 1)\n    amount",
        ),
        "Check the call to 'charge' in 'receipt'",
    );
    reject(
        &receipts().replace(
            "payment(amount)\n    amount",
            "amount\n    charge(amount - 1)",
        ),
        "Check the call to 'charge' in 'report'",
    );
}

#[test]
fn folds_check_discarded_children_and_use_results_as_callback_inputs() {
    reject(
        "program Nonempty
  enum List
    empty
    item(value: Int, rest: List)
  fn first(xs: List) -> Int
    requires xs != empty
    fold xs
      empty => 0
      item(value, _) => value",
        "item.rest = empty",
    );

    let source = format!(
        "{BATCHES}
  fn pay_left(payment: fn(Int) -> Int, batch: Batch<Int>) -> Int
    fold batch
      one(n) => n
      both(left, _) => if left > 0 then payment(left) else 0
  fn settle(batch: Batch<Int>) -> Int
    pay_left(charge, batch)"
    );
    verify(&source, &["settle_calls_charge"]);
    reject(
        &source.replace("left > 0", "left >= 0"),
        "Check the call to 'charge' in 'settle'",
    );
}

#[test]
fn lowered_parallel_recursion_must_keep_the_same_callback() {
    let source = format!(
        "{BATCHES}
  parallel fn retry(payment: fn(Int) -> Int, n: Int) -> Int
    if n <= 0 then payment(1) else retry(payment, n - 1)
  fn collect(n: Int) -> Int
    retry(charge, n)"
    );
    verify(&source, &["collect_calls_charge"]);
    reject(
        &source.replace("payment(1)", "payment(0)"),
        "Check the call to 'charge' in 'collect'",
    );
    reject(
        &source.replace("retry(payment, n - 1)", "retry(charge, n - 1)"),
        "must forward callback 'payment' unchanged",
    );
}

#[test]
fn recursive_helpers_preserve_fixed_inputs() {
    let source = format!(
        "{BATCHES}
  fn repeat(payment: fn(Int) -> Int, amount: Int, times: Int) -> Int
    bend times
      when times <= 0 => 0
      otherwise => payment(amount) + fork(times - 1)
  fn pay(times: Int) -> Int
    repeat(charge, 7, times)"
    );
    verify(&source, &["pay_calls_charge"]);
    reject(
        &source.replace("charge, 7", "charge, 0"),
        "Check the call to 'charge' in 'pay'",
    );
}

#[test]
fn guarded_fork_results_are_checked_independently() {
    for binding in [
        "let earlier = fork(remaining - 1)",
        "let earlier, other = parallel(fork(remaining - 1), fork(remaining - 1))",
        "let earlier, other = parallel(fork(remaining - 1), remaining)",
    ] {
        let source = receipts().replace(
            "otherwise => payment(remaining) + fork(remaining - 1)",
            &format!("otherwise =>\n        {binding}\n        if earlier > 0 then payment(earlier) else 0"),
        );
        verify(&source, &["pay_countdown_calls_charge"]);
        reject(
            &source.replace("earlier > 0", "earlier >= 0"),
            "Check the call to 'charge' in 'pay_countdown'",
        );
    }
    let mixed = receipts()
        .replace("remaining is 0 => 0", "remaining <= 1 => remaining")
        .replace(
            "otherwise => payment(remaining) + fork(remaining - 1)",
            "otherwise =>
        let a, b = parallel(fork(remaining - 1), fork(remaining - 2))
        if a > 0 then payment(b) else 0",
        );
    reject(&mixed, "result.b = 0");
}

#[test]
fn checking_a_receipt_does_not_print_or_assume_the_result() {
    let source = format!(
        "{BATCHES}
  io fn log(amount: Int) -> Int
    print \"Read\", amount
    amount
  io fn pay(amount: Int) -> Int
    let received = log(amount)
    if received > 0 then charge(received) else 0"
    );
    verify(&source, &["pay_calls_charge"]);
    let out = bean(&["run"], &source, &["pay(1)", "--verify-parallel"]);
    let output = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success() && output.starts_with("Read 1\n1 : Int"),
        "{out:?}"
    );
    assert_eq!(output.matches("Read ").count(), 1);
    reject(
        &source.replace("received > 0", "received >= 0"),
        "result.received = 0",
    );
}
