mod common;
use common::bean;

const INVOICES: &str = include_str!("../examples/optional_payments.bean");

fn reject(source: &str, witness: &str) {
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
            error.contains("Check the call to 'charge'") && error.contains(witness),
            "{error}"
        );
    }
}

#[test]
fn nested_matches_check_the_same_callback_helper_at_two_types() {
    let checked = bean(&["verdict"], INVOICES, &[]);
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );
    let report = String::from_utf8_lossy(&checked.stdout);
    for name in [
        "pay_calls_charge_1",
        "pay_if_approved_calls_charge_1",
        "positive_amount_is_paid",
        "approval_pays_one",
        "missing_invoice_costs_nothing",
    ] {
        assert!(report.contains(name), "{report}");
    }
    for (call, result) in [
        ("pay(some(7))", "7 : Int"),
        ("pay(none)", "0 : Int"),
        ("pay(some(0))", "0 : Int"),
        ("pay(some(-1))", "0 : Int"),
        ("pay_if_approved(some(true))", "1 : Int"),
        ("pay_if_approved(some(false))", "0 : Int"),
    ] {
        let out = bean(&["run"], INVOICES, &[call]);
        assert!(
            out.status.success() && out.stdout.starts_with(result.as_bytes()),
            "{call}"
        );
    }
    reject(
        &INVOICES.replace("if amount is greater than 0", "if amount is at least 0"),
        "invoice = some(0)",
    );
    reject(
        &INVOICES.replace("charge(1)", "charge(0)"),
        "approval = some(true)",
    );
}

#[test]
fn check_the_body_of_a_generic_function_even_without_a_caller() {
    let source = "program Bills
  enum Bill<T>
    issued(customer: T, amount: Int)
  fn charge(amount: Int) -> Int
    requires amount > 0
    amount
  fn pay<T>(invoice: Bill<T>) -> Int
    match invoice
      issued(_, amount) => if amount > 0 then charge(amount) else 0";
    let out = bean(&["verdict"], source, &[]);
    assert!(out.status.success());
    assert!(String::from_utf8_lossy(&out.stdout).contains("pay_calls_charge_1<T>"));
    reject(
        &source.replace("if amount > 0", "if amount >= 0"),
        "issued.amount = 0",
    );
}

#[test]
fn counterexamples_use_the_nested_field_type() {
    let source = "program Nested
  enum Maybe<T>
    some(value: T)
    none
  enum Mail<T>
    mail(body: Maybe<T>)
  fn charge(amount: Int) -> Int
    requires amount > 0
    amount
  fn pay(order: Mail<Bool>) -> Int
    match order
      mail(some(ok)) => if ok then charge(0) else 0
      mail(none) => 0";
    reject(source, "order = mail(some(true))");
}

#[test]
fn returning_an_enum_cannot_hide_a_callback_precondition() {
    let source = "program Payments
  enum Maybe<T>
    some(value: T)
    none
  fn charge(amount: Int) -> Int
    requires amount > 0
    amount
  fn map<T, U>(payment: fn(T) -> U, bill: Maybe<T>) -> Maybe<U>
    match bill
      some(x) => some(payment(x))
      none => none
  fn pay(b: Maybe<Int>) -> Maybe<Int>
    map(x => if x > 0 then charge(x) else 0, b)";
    let out = bean(&["verdict"], source, &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(String::from_utf8_lossy(&out.stdout).contains("pay_calls_charge_1"));
    reject(
        &source.replace("x => if x > 0 then charge(x) else 0", "charge"),
        "b = some(0)",
    );
}

#[test]
fn counterexamples_respect_types_even_without_a_constructor_call() {
    let source = "program Mail
  enum Maybe<T>
    some(value: T)
    none
  enum Mail<T>
    mail(body: Maybe<T>)
  law broken
    for any order: Mail<Bool>
    then order != order";
    let out = bean(&["verdict"], source, &[]);
    let error = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success());
    assert!(error.contains("order = mail(some(false))"), "{error}");
}

#[test]
fn nested_callbacks_use_the_concrete_type_in_proof_exports() {
    let source = include_str!("reference/Bindings.bean");
    for (backend, binding) in [("lean", "_x_a : Int"), ("rocq", "x_a : Z")] {
        let out = bean(&["emit", backend], source, &[]);
        assert!(out.status.success(), "{out:?}");
        let proof = String::from_utf8_lossy(&out.stdout);
        let (_, obligation) = proof.split_once("law_pay_calls_charge_1").unwrap();
        assert!(obligation.contains(binding), "{obligation}");
    }
    reject(
        &source.replace("requires n > 0\n    visit", "requires n >= 0\n    visit"),
        "n = 0",
    );
}

#[test]
fn an_inner_result_determines_the_outer_error_type() {
    let source = "program Nested
  enum Result<A, E>
    ok(value: A)
    err(error: E)

  fn quote(price: Int) -> Result<Int, Bool>
    if price > 0 then ok(price) else err(false)

  fn flatten<A, E>(nested: Result<Result<A, E>, E>) -> Result<A, E>
    match nested
      ok(value) => value
      err(error) => err(error)

  fn total(price: Int) -> Result<Int, Bool>
    flatten(ok(quote(price)))
";
    for (input, expected) in [("total(4)", "ok(4)"), ("total(0)", "err(false)")] {
        let out = bean(&["run"], source, &[input]);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(String::from_utf8_lossy(&out.stdout)
            .starts_with(&format!("{expected} : Result<Int, Bool>")));
    }
    for target in ["rust", "go", "typescript"] {
        let out = bean(&["emit", target], source, &[]);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let bad = source.replace(
            "total(price: Int) -> Result<Int, Bool>",
            "total(price: Int) -> Result<Int, Int>",
        );
        let rejected = bean(&["emit", target], &bad, &[]);
        assert!(!rejected.status.success() && rejected.stdout.is_empty());
    }
}
