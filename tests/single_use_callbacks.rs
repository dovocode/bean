mod common;
use common::bean;

const FEES: &str = include_str!("../examples/ticket_fees.bean");

fn reject(source: &str, expected: &str) {
    for command in [
        &["verdict"][..],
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
        assert!(message.contains(expected), "{message}");
    }
}

#[test]
fn inline_and_returned_callbacks_consume_the_ticket_once() {
    let checked = bean(&["verdict"], FEES, &[]);
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );
    let report = String::from_utf8_lossy(&checked.stdout);
    assert!(report.contains("same_total"));
    for call in [
        "total(fresh(7))",
        "pay_later(fresh(7))",
        "checkout(prepare(fresh(7)), 2)",
    ] {
        let out = bean(&["run"], FEES, &[call]);
        assert!(
            out.status.success() && out.stdout.starts_with(b"9 : Int"),
            "{call}"
        );
    }
    let inline = FEES.split_once("  function prepare").unwrap().0;
    reject(
        &inline.replace("single-use fn", "fn"),
        "cannot capture single-use value 'ticket'",
    );
    for twice in [
        "finish(fee) + finish(1)",
        "let alias = finish\n    finish(fee) + alias(1)",
        "let a, b = parallel(finish(fee), finish(1))\n    a + b",
    ] {
        reject(
            &FEES.replace("finish(fee)", twice),
            "single-use value 'finish'",
        );
    }
    reject(
        &FEES.replace("checkout(finish, 2)", "checkout(finish, 2) + finish(1)"),
        "single-use value 'finish'",
    );
    for call in [
        "checkout(finish, 2)",
        "checkout(fee => redeem(ticket) + fee, 2)",
    ] {
        reject(
            &FEES.replace(call, &format!("{call} + redeem(ticket)")),
            "single-use value 'ticket'",
        );
    }
}

#[test]
fn forwarding_a_callback_respects_its_type_and_exclusive_branches() {
    let source = "program Fees
  fn checkout(f: single-use fn(Int) -> Int, n: Int) -> Int
    f(n)
  fn route(f: single-use fn(Int) -> Int, n: Int) -> Int
    let pay = f
    if n > 0 then checkout(pay, n) else pay(0)";
    for (call, expected) in [
        ("route(x => x + 1, 7)", "8 : Int"),
        ("route(x => x + 1, -7)", "1 : Int"),
    ] {
        let out = bean(&["run"], source, &[call]);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(out.stdout.starts_with(expected.as_bytes()));
    }
    reject(
        &source.replacen("single-use fn", "fn", 1),
        "got 'single-use fn(Int) -> Int'",
    );
    reject(
        &source.replace("    f(n)", "    requires f(n) > 0\n    f(n)"),
        "would consume single-use input 'f'",
    );
}

#[test]
fn reusable_functions_can_flow_into_single_use_inputs() {
    let source = "program Fees
  fn add_fee(n: Int) -> Int
    n + 2
  fn checkout(payment: single-use fn(Int) -> Int) -> Int
    payment(7)";
    for call in ["checkout(add_fee)", "add_fee |> checkout"] {
        let out = bean(&["run"], source, &[call]);
        assert!(out.status.success() && out.stdout.starts_with(b"9 : Int"));
    }
}

#[test]
fn returned_callbacks_check_the_input_at_the_point_of_use() {
    let payments = include_str!("../examples/callbacks.bean");
    for callback in ["charge", "n => charge(n)"] {
        let valid = payments.replace(
            "prepare_payment(charge,",
            &format!("prepare_payment({callback},"),
        );
        let checked = bean(&["verdict"], &valid, &[]);
        assert!(
            checked.status.success(),
            "{}",
            String::from_utf8_lossy(&checked.stderr)
        );
        assert!(String::from_utf8_lossy(&checked.stdout).contains("pay_later_calls_charge_1"));
        reject(
            &valid.replace("greater than 2", "greater than 1"),
            "counterexample: amount = 2",
        );
    }
}

#[test]
fn capturing_a_ticket_cannot_hide_a_bad_payment() {
    let source = "program Ticket
  single-use enum Ticket
    fresh(n: Int)
  fn redeem(t: Ticket) -> Int
    match t
      fresh(n) => n
  fn charge(amount: Int) -> Int
    requires amount > 0
    amount
  fn prepare(ticket: Ticket) -> single-use fn(Int) -> Int
    fee => charge(fee) + redeem(ticket)
  fn total(t: Ticket) -> Int
    let pay = prepare(t)
    pay(2)";
    let out = bean(&["run"], source, &["total(fresh(7))"]);
    assert!(out.status.success() && out.stdout.starts_with(b"9 : Int"));
    reject(
        &source.replace("pay(2)", "pay(0)"),
        "expected 0 to be greater than 0",
    );
}

const PENDING: &str = include_str!("../examples/pending.bean");

#[test]
fn stored_callbacks_move_with_their_container() {
    let checked = bean(&["verdict"], PENDING, &[]);
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );
    assert!(String::from_utf8_lossy(&checked.stdout).contains("scheduled_total"));
    let source = format!(
        "{PENDING}
  enum Letter
    sealed(payment: Payment)
  fn pack(f: single-use fn(Int) -> Int) -> Letter
    sealed(pending(f))
  fn open(letter: Letter) -> Int
    match letter
      sealed(pending(f)) => f(2)
      sealed(cancelled) => 0"
    );
    for (call, expected) in [
        ("open(pack(fee => fee + 7))", "9 : Int"),
        ("open(sealed(schedule(fresh(7))))", "9 : Int"),
        ("collect(cancelled)", "0 : Int"),
    ] {
        let out = bean(&["run"], &source, &[call]);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(out.stdout.starts_with(expected.as_bytes()), "{call}");
    }
    for body in [
        "open(letter) + open(letter)",
        "let copy = letter\n    open(copy) + open(letter)",
        "let a, b = parallel(open(letter), open(letter))\n    a + b",
    ] {
        reject(
            &format!("{source}\n  fn twice(letter: Letter) -> Int\n    {body}"),
            "single-use value 'letter'",
        );
    }
    reject(
        &source.replace("=> f(2)", "=> f(2) + f(1)"),
        "single-use value 'f'",
    );
    reject(
        &source.replace("=> finish(2)", "=> finish(2) + finish(1)"),
        "single-use value 'finish'",
    );
    reject(
        &format!("{source}\n  fn same(a: Letter, b: Letter) -> Bool\n    a == b"),
        "cannot compare single-use callbacks",
    );
}

#[test]
fn stored_callbacks_must_accept_every_input_allowed_by_the_field() {
    let source = "program Payment
  enum Payment
    pending(finish: single-use fn(Int) -> Int)
  enum Bill
    bill(total: Int)
  fn charge(amount: Int) -> Int
    requires amount > 0
    amount
  fn save(b: Bill) -> Payment
    match b
      bill(n) => pending(fee => if n > fee then charge(n - fee) else 0)
  fn collect(payment: Payment) -> Int
    match payment
      pending(finish) => finish(2)";
    let checked = bean(&["verdict"], source, &[]);
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );
    assert!(String::from_utf8_lossy(&checked.stdout).contains("save_calls_charge_1"));
    for (call, expected) in [
        ("collect(save(bill(1)))", "0 : Int"),
        ("collect(save(bill(9)))", "7 : Int"),
    ] {
        let out = bean(&["run"], source, &[call]);
        assert!(out.status.success() && out.stdout.starts_with(expected.as_bytes()));
    }
    reject(
        &source.replace("n > fee", "n >= fee"),
        "expected 0 to be greater than 0",
    );
    for value in ["charge", "fee => charge(fee)"] {
        reject(
            &source.replace("fee => if n > fee then charge(n - fee) else 0", value),
            "pending.finish.arg1 = 0",
        );
    }
    reject(
        &format!(
            "{source}
  fn pack(f: single-use fn(Int) -> Int) -> Payment
    pending(f)
  fn schedule() -> Payment
    pack(charge)"
        ),
        "pending.finish.arg1 = 0",
    );
}

#[test]
fn callback_fields_preserve_strict_positivity() {
    reject(
        "program Invalid
  enum Bad
    wrap(run: single-use fn(Bad) -> Int)",
        "creating a recursive cycle",
    );
}
