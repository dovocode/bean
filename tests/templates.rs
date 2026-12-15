mod common;
use common::bean;

const FEES: &str = include_str!("../examples/template_fees.bean");
const ALTERNATING: &str = include_str!("../examples/alternating_payments.bean");
const THIRDS: &str = include_str!("../examples/every_third.bean");
const BATCHES: &str = include_str!("../examples/payment_batches.bean");

fn reject(source: &str, detail: &str) {
    for command in [
        &["verdict"][..],
        &["emit", "rust"],
        &["emit", "go"],
        &["emit", "typescript"],
        &["emit", "wgsl"],
        &["emit", "lean"],
        &["emit", "rocq"],
    ] {
        let out = bean(command, source, &[]);
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success() && out.stdout.is_empty() && error.contains(detail),
            "{command:?} expected {detail}, got {out:?}"
        );
    }
}

fn run(source: &str, call: &str, expected: &str) {
    let out = bean(&["run"], source, &[call, "--verify-parallel"]);
    assert!(
        out.status.success() && out.stdout.starts_with(expected.as_bytes()),
        "{call} {out:?}"
    );
}

#[test]
fn template_arguments_are_fixed_before_execution() {
    let out = bean(&["verdict"], FEES, &[]);
    assert!(out.status.success(), "{out:?}");
    run(FEES, "add_two(40)", "42 : Int");
    run(FEES, "quadruple(3)", "12 : Int");
    run(FEES, "twice(x => x - 1, 10)", "8 : Int");
    reject(&FEES.replace("amount + 2", "amount + 3"), "counterexample");
}

#[test]
fn captures_need_a_runtime_parameter() {
    reject(&FEES.replace("value + 1", "value + amount"), "captures 'amount'");
    let ordinary = FEES
        .replace("template ", "")
        .replace("value + 1", "value + amount")
        .replace("amount + 2", "amount * 3");
    run(&ordinary, "add_two(4)", "12 : Int");
}

#[test]
fn template_folds_still_check_every_payment() {
    let source = BATCHES.replace("takes payment:", "takes template payment:");
    run(&source, "pay_batch(both(one(0), one(7)))", "7 : Int");
    reject(
        &source.replace(
            "amount => if amount is greater than 0 then charge(amount) else 0",
            "charge",
        ),
        "Check the call to 'charge'",
    );
}

#[test]
fn nested_calls_reuse_a_private_copy_for_each_callback() {
    run(FEES, "sixteen_times(3)", "48 : Int");
    for (target, signature, runtime) in [
        ("rust", "fn bean_template_twice_", "dyn Fn"),
        ("go", "func bean_template_twice_", "func(int64)"),
        ("typescript", "function bean_template_twice_", "=> number"),
        ("wgsl", "fn bean_template_twice_", "map_bean_"),
    ] {
        let out = bean(&["emit", target], FEES, &[]);
        assert!(out.status.success(), "{out:?}");
        let code = String::from_utf8_lossy(&out.stdout);
        assert_eq!(code.matches(signature).count(), 2, "{code}");
        assert!(!code.contains(runtime), "{code}");
        assert!(
            !code.contains("pub fn bean_") && !code.contains("export function bean_"),
            "{code}"
        );
        if target == "wgsl" {
            assert!(
                code.contains("fn map_add_two(") && code.contains("fn map_sixteen_times("),
                "{code}"
            );
        }
    }
}

#[test]
fn only_closed_reusable_inputs_can_be_templates() {
    reject(
        &FEES.replace("template change: fn", "template change: single-use fn"),
        "reusable fn type",
    );
    reject(
        &FEES.replace(
            "takes template change: fn(Int) -> Int\n    takes amount: Int",
            "takes amount: Int\n    takes template change: fn(Int) -> Int",
        ),
        "before runtime inputs",
    );
    let source = format!(
        "{FEES}
  fn forward(change: fn(Int) -> Int, n: Int) -> Int
    twice(change, n)"
    );
    reject(&source, "without captures");
    let io = format!(
        "{FEES}
  io fn log(x: Int) -> Int
    print x
    x
  io fn print_twice(x: Int) -> Int
    twice(y => log(y), x)"
    );
    reject(&io, "cannot use IO");
    run(
        &FEES.replace("value => value + 1", "amount => amount + 1"),
        "add_two(5)",
        "7 : Int",
    );
}

#[test]
fn two_templates_and_recursion_keep_the_correct_arguments() {
    let source = format!(
        "{FEES}
  fn combine(template first: fn(Int) -> Int, template second: fn(Int) -> Int, n: Int) -> Int
    second(first(n))
  fn sum(template step: fn(Int) -> Int, n: Int) -> Int
    decreases n
    if n <= 0 then 0 else step(n) + sum(step, n - 1)
  parallel fn add_all(template change: fn(Int) -> Int, n: Int) -> Int
    if n <= 0 then 0 else change(n) + add_all(change, n - 1)"
    );
    run(&source, "combine(x => x + 1, double, 3)", "8 : Int");
    run(&source, "combine(double, x => x + 1, 3)", "7 : Int");
    run(&source, "sum(x => x + 1, 3)", "9 : Int");
    run(&source, "add_all(x => x + 1, 3)", "9 : Int");
}

#[test]
fn template_parameters_cannot_be_replaced_by_a_local_callback() {
    let source = format!(
        "{FEES}
  fn forward(template change: fn(Int) -> Int, other: fn(Int) -> Int, n: Int) -> Int
    let change = other
    twice(change, n)"
    );
    reject(&source, "hides a template input");
}

#[test]
fn mutual_calls_keep_callback_requirements_in_either_order() {
    let (header, block) = ALTERNATING.split_once("    function skip_one").unwrap();
    let (skip, block) = block.split_once("    function pay_one").unwrap();
    let (pay, rest) = block.split_once("  function pay_every_second").unwrap();
    let reversed = format!("{header}    function pay_one{pay}    function skip_one{skip}  function pay_every_second{rest}");
    for program in [ALTERNATING, &reversed] {
        for source in [program.replace("template ", ""), program.to_owned()] {
            let unsafe_call = source.replace("if amount is greater than", "if amount is at least");
            reject(&unsafe_call, "bill.amount = 0");
            let zero = "pay_every_second(bill(3, bill(0, done)))";
            let blocked = bean(&["run"], &unsafe_call, &[zero]);
            assert!(!blocked.status.success() && blocked.stdout.is_empty());
            assert!(String::from_utf8_lossy(&blocked.stderr).contains("bill.amount = 0"));
            let out = bean(&["verdict"], &source, &[]);
            assert!(out.status.success(), "{out:?}");
            let report = String::from_utf8_lossy(&out.stdout);
            assert_eq!(report.matches("pay_every_second_calls_charge_").count(), 1);
            run(&source, zero, "0 : Int");
            run(
                &source,
                "pay_every_second(bill(3, bill(7, bill(9, bill(2, done)))))",
                "9 : Int",
            );
        }
    }
}

#[test]
fn three_generic_steps_reuse_reordered_callbacks() {
    let input = "pay_thirds(row(3, true, row(5, false, row(7, true, empty))))";
    let reused_names = THIRDS.replace("Value", "Label").replace("Flag", "Item");
    for source in [
        THIRDS.to_owned(),
        THIRDS.replace("template ", ""),
        THIRDS.replace("third<Flag, Value>", "third<Value, Flag>"),
        reused_names,
    ] {
        let out = bean(&["verdict"], &source, &[]);
        assert!(out.status.success(), "{out:?}");
        run(&source, input, "7 : Int");
        run(&source, "pay_thirds(six_bills(true))", "18 : Int");
        run(&source, "pay_thirds(six_bills(false))", "11 : Int");
        run(&source, &input.replace("7, true", "7, false"), "0 : Int");
        reject(
            &source.replace("if amount is greater than", "if amount is at least"),
            "row.item = 0, row.label = true",
        );
    }
    let out = bean(&["emit", "rust"], THIRDS, &[]);
    assert!(out.status.success(), "{out:?}");
    let code = String::from_utf8_lossy(&out.stdout);
    for name in ["first", "second", "third"] {
        assert_eq!(
            code.matches(&format!("fn bean_template_{name}_")).count(),
            1,
            "{code}"
        );
    }
}

#[test]
fn mutual_calls_cannot_change_a_generic_input_during_recursion() {
    let source = "program Keep the same inputs
  enum Rows
    empty
    row(tail: Rows)
  mutual
    fn first<T, U>(template visit: fn(Int) -> Int, rows: Rows, x: T, y: U) -> Int
      match rows
        empty => 0
        row(tail) => second(visit, tail, y, x)
    fn second<A, B>(template visit: fn(Int) -> Int, rows: Rows, a: A, b: B) -> Int
      match rows
        empty => visit(1)
        row(tail) => first(visit, tail, b, a)";
    run(source, "first(x => x, row(empty), 7, false)", "1 : Int");
    for changed in ["true, x", "x, x"] {
        reject(
            &source.replace("tail, y, x", &format!("tail, {changed}")),
            "same type arguments",
        );
    }
    reject(
        &source.replace("tail, b, a", "tail, a, b"),
        "inconsistent type arguments",
    );
}

#[test]
fn mutual_calls_can_select_a_named_rule_but_must_still_decrease() {
    for source in [ALTERNATING.replace("template ", ""), ALTERNATING.to_owned()] {
        let named = source.replace("pay_one(payment, rest)", "pay_one(charge, rest)");
        run(
            &named,
            "skip_one(x => 0, bill(3, bill(7, done)))",
            "7 : Int",
        );
        reject(
            &named.replace("if amount is greater than", "if amount is at least"),
            "bill.amount = 0",
        );
        let inline = source.replace("pay_one(payment, rest)", "pay_one(x => charge(x), rest)");
        run(&inline, "skip_one(x => 0, bill(3, bill(7, done)))", "7 : Int");
        reject(
            &inline.replace("if amount is greater than", "if amount is at least"),
            "bill.amount = 0",
        );
        reject(
            &source.replace("pay_one(payment, rest)", "pay_one(x => payment(x), rest)"),
            "captures 'payment'",
        );
        reject(
            &source.replace("skip_one(collect, rest)", "skip_one(collect, bills)"),
            "strictly smaller",
        );
        reject(
            &source.replace(
                "      match bills",
                "      requires pay_one(charge, bills) > 0\n      match bills",
            ),
            "'requires' cannot call a member",
        );
    }
}

#[test]
fn mutual_calls_keep_charge_and_refund_distinct_when_names_or_positions_change() {
    let source = r#"program Fees and refunds
  enum Rows
    empty
    row(item: Int, tail: Rows)

  fn charge(n: Int) -> Int
    requires n > 0
    n

  fn refund(n: Int) -> Int
    requires n < 0
    0 - n

  mutual
    fn skip(template a: fn(Int) -> Int, template b: fn(Int) -> Int, rows: Rows) -> Int
      match rows
        empty => 0
        row(_, tail) => pay(a, b, tail)
    fn pay(template b: fn(Int) -> Int, template a: fn(Int) -> Int, rows: Rows) -> Int
      match rows
        empty => 0
        row(n, tail) =>
          let value = if n > 0 then b(n) else if n < 0 then a(n) else 0
          value + skip(b, a, tail)

  fn total(rows: Rows) -> Int
    skip(charge, refund, rows)
"#;
    let out = bean(&["verdict"], source, &[]);
    assert!(out.status.success(), "{out:?}");
    run(
        source,
        "total(row(3, row(5, row(11, row(-7, empty)))))",
        "12 : Int",
    );
    reject(
        &source.replace("charge, refund", "refund, charge"),
        "Check the call to 'refund'",
    );
    let crossed = source.replace("pay(a, b, tail)", "pay(b, a, tail)");
    reject(&crossed, "Check the call to 'refund'");
    reject(
        &source.replace("pay(a, b, tail)", "pay(a, a, tail)"),
        "Check the call to 'charge'",
    );
    let reordered = crossed.replace(
        "fn pay(template b: fn(Int) -> Int, template a:",
        "fn pay(template a: fn(Int) -> Int, template b:",
    );
    let out = bean(&["verdict"], &reordered, &[]);
    assert!(out.status.success(), "{out:?}");
    run(
        &reordered,
        "total(row(3, row(5, row(11, row(-7, empty)))))",
        "12 : Int",
    );
    reject(
        &reordered.replace("charge, refund", "refund, charge"),
        "Check the call to 'refund'",
    );
}

#[test]
fn the_callback_first_used_after_recursion_still_needs_a_proof() {
    let source = include_str!("../examples/first_invoice_free.bean");
    let input = "invoice(5, invoice(7, invoice(2, finished)))";
    for program in [source.to_owned(), source.replace("template ", "")] {
        let out = bean(&["verdict"], &program, &[]);
        assert!(out.status.success(), "{out:?}");
        let report = String::from_utf8_lossy(&out.stdout);
        assert!(report.contains("total_due_calls_collect"), "{report}");
        run(&program, &format!("first_invoice_free({input})"), "9 : Int");
        run(
            &program,
            &format!("total_due(x => x + 1, {input})"),
            "15 : Int",
        );
        let (unused, _) = program.split_once("  function first_invoice_free").unwrap();
        reject(
            &unused.replace("if amount is greater than", "if amount is at least"),
            "invoice.amount = 0",
        );
    }
}

#[test]
fn later_invoices_can_reuse_or_swap_the_callers_rules() {
    let source = include_str!("../examples/first_invoice_free.bean")
        .replace(
            "    takes template current: fn(Int) -> Int",
            "    takes template current: fn(Int) -> Int\n    takes template later: fn(Int) -> Int",
        )
        .replace("total_due(collect, rest)", "total_due(later, later, rest)")
        .replace(
            "total_due(waive, invoices)",
            "total_due(waive, collect, invoices)",
        );
    let input = "invoice(5, invoice(7, invoice(2, finished)))";
    for forwarded in [source.replace("template ", ""), source] {
        run(
            &forwarded,
            &format!("total_due(x => 0, x => x + 1, {input})"),
            "11 : Int",
        );
        reject(
            &forwarded.replace("if amount is greater than", "if amount is at least"),
            "invoice.amount = 0",
        );
        let alternating = forwarded
            .replace("later, later, rest", "later, current, rest")
            .replace("is 9", "is 7");
        run(
            &alternating,
            &format!("first_invoice_free({input})"),
            "7 : Int",
        );
    }
}

#[test]
fn named_guards_control_both_fixed_and_forwarded_payments() {
    let source = include_str!("reference/PaymentRules.bean");
    let reversed = source
        .replace("    n > 0", "    n <= 0")
        .replace("then rule(n) else 0", "then 0 else rule(n)")
        .replace("x => false", "x => true");
    for program in [
        source.to_owned(),
        source.replace("positive, rule", "positive, charge"),
        reversed,
    ] {
        run(
            &program,
            "total(row(8, true, row(5, false, empty)))",
            "5 : Int",
        );
        let unsafe_rule = program
            .replace("    n > 0", "    n >= 0")
            .replace("    n <= 0", "    n < 0");
        reject(&unsafe_rule, "row.amount = 0");
    }
}

#[test]
fn a_recursive_callback_cannot_introduce_io_into_a_guard() {
    let source = "program Receipts
  io fn log(x: Int) -> Int
    print x
    x
  io fn repeat(rule: fn(Int) -> Int, n: Int) -> Int
    decreases n
    if n <= 0 then rule(1) else repeat(log, n - 1)";
    reject(source, "must use a pure function");
    reject(
        &source.replace("repeat(log,", "repeat(x => log(x),"),
        "cannot use IO",
    );
}

#[test]
fn recursive_calls_can_move_single_use_callbacks_but_cannot_copy_them() {
    let source = "program Last turn
  enum Turns
    last
    next(rest: Turns)
  fn play(a: single-use fn(Int) -> Int, b: single-use fn(Int) -> Int, turns: Turns) -> Int
    match turns
      last => a(1)
      next(rest) => play(b, a, rest)";
    run(
        source,
        "play(x => x + 1, x => x + 2, next(last))",
        "3 : Int",
    );
    reject(
        &source.replace("play(b, a,", "play(b, b,"),
        "single-use value 'b'",
    );
}

#[test]
fn revisiting_a_mutual_function_checks_both_uses_of_a_shared_callback() {
    let source = "program Repeated payment
  enum Days
    today
    tomorrow(remaining: Days)

  fn charge(n: Int) -> Int
    requires n > 0
    n

  fn waive(n: Int) -> Int
    0

  mutual
    fn pair(template first: fn(Int) -> Int, template second: fn(Int) -> Int, days: Days) -> Int
      match days
        today => first(1) + second(2)
        tomorrow(rest) => repeat_payment(first, rest)
    fn repeat_payment(template payment: fn(Int) -> Int, days: Days) -> Int
      match days
        today => 0
        tomorrow(rest) => pair(payment, payment, rest)

  fn fees(days: Days) -> Int
    pair(charge, waive, days)";
    for program in [source.to_owned(), source.replace("template ", "")] {
        run(&program, "fees(today)", "1 : Int");
        run(&program, "fees(tomorrow(tomorrow(today)))", "3 : Int");
        // On the first visit, only waive sees the zero. On the next, charge does.
        reject(
            &program.replace("second(2)", "second(0)"),
            "Check the call to 'charge'",
        );
    }
}

#[test]
fn callbacks_that_receive_another_callback_check_its_inputs() {
    let source = "program Nested payments
  fn charge(amount: Int) -> Int
    requires amount > 0
    amount
  fn apply_payment(payment: fn(Int) -> Int) -> Int
    payment(1)
  fn visit(handler: fn(fn(Int) -> Int) -> Int, n: Int) -> Int
    decreases n
    if n <= 0 then handler(charge) else visit(apply_payment, n - 1)
  law value
    then visit(apply_payment, 2) is 1";
    let forwarded = source.replace("visit(apply_payment, n", "visit(handler, n");
    let inline = forwarded.replace("visit(apply_payment, 2)", "visit(payment => payment(1), 2)");
    let passed = source
        .replace("fn visit(handler", "fn visit(rule: fn(Int) -> Int, handler")
        .replace("handler(charge)", "handler(rule)")
        .replace("visit(apply_payment, n", "visit(rule, apply_payment, n")
        .replace("visit(apply_payment, 2)", "visit(charge, payment => 1, 2)");
    let alias = source
        .replace("    if n <= 0", "    let collect = charge\n    if n <= 0")
        .replace("handler(charge)", "handler(collect)");
    let parallel = alias.replace("let collect = charge", "let collect, limit = parallel(charge, 0)")
        .replace("if n <= 0", "if n <= limit");
    run(source, "visit(apply_payment, 2)", "1 : Int");
    let out = bean(
        &["run"],
        &source.replace("payment(1)", "payment(0)"),
        &["visit(apply_payment, 2)"],
    );
    assert!(!out.status.success() && out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("Check the call to 'charge'"));
    for program in [source, &forwarded, &inline, &passed, &alias, &parallel] {
        let out = bean(&["verdict"], program, &[]);
        assert!(out.status.success(), "{out:?}");
        let invalid = program.replace("payment(1)", "payment(0)").replace("is 1", "is 0");
        reject(&invalid, "Check the call to 'charge'");
    }
}

#[test]
fn later_invoices_can_use_an_inline_rule_without_capturing_the_first_price() {
    let source = include_str!("../examples/first_invoice_free.bean")
        .replace(
            "total_due(collect, rest)",
            "total_due(price => collect(price) + 1, rest)",
        )
        .replace("is 9", "is 11");
    let input = "first_invoice_free(invoice(5, invoice(7, invoice(2, finished))))";
    for program in [source.replace("template ", ""), source] {
        let out = bean(&["verdict"], &program, &[]);
        assert!(out.status.success(), "{out:?}");
        run(&program, input, "11 : Int");
        run(&program.replace("price", "amount"), input, "11 : Int");
        let (unused, _) = program.split_once("  function first_invoice_free").unwrap();
        reject(
            &unused.replace("collect(price)", "collect(price - 1)"),
            "invoice.amount = 1",
        );
        let captured = program.replace("price) + 1", "price) + amount").replace("is 11", "is 21");
        if program.contains("template current") {
            reject(&captured, "captures 'amount'");
        } else {
            run(&captured, input, "21 : Int");
        }
    }
}

#[test]
fn reusing_an_inline_rule_stops_creating_new_template_copies() {
    let source = "program Next payment
  fn total(template current: fn(Int) -> Int, template later: fn(Int) -> Int, n: Int) -> Int
    decreases n
    if n <= 0 then 0 else current(n) + total(later, x => x + 1, n - 1)
  fn fees(n: Int) -> Int
    total(x => 0, x => x, n)";
    let out = bean(&["emit", "rust"], source, &[]);
    assert!(out.status.success(), "{out:?}");
    let code = String::from_utf8_lossy(&out.stdout);
    assert_eq!(code.matches("fn bean_template_total_").count(), 3, "{code}");
    assert_eq!(code.matches("fn bean_callback_total_").count(), 3, "{code}");
    run(source, "fees(4)", "8 : Int");
}

#[test]
fn an_inline_guard_can_move_through_a_generic_cycle() {
    let all = THIRDS
        .replace(
            "third(approved, pay, tail)",
            "third(flag => true, pay, tail)",
        )
        .replace("is 11", "is 18");
    for program in [all.replace("template ", ""), all] {
        let out = bean(&["verdict"], &program, &[]);
        assert!(out.status.success(), "{out:?}");
        run(&program, "pay_thirds(six_bills(false))", "18 : Int");
        let lean = bean(&["emit", "lean"], &program, &[]);
        let code = String::from_utf8_lossy(&lean.stdout);
        let guard = code
            .lines()
            .find(|line| line.starts_with("theorem law_pay_thirds_calls_"))
            .unwrap();
        assert!(guard.contains("(_x_flag : Bool) => true"), "{guard}");
        reject(
            &program.replace("if amount is greater than", "if amount is at least"),
            "row.item = 0",
        );
    }
}

#[test]
fn renewal_rules_check_the_amount_and_the_number_of_months() {
    let source = include_str!("../examples/renewals.bean");
    for program in [source.replace("template ", ""), source.to_owned()] {
        run(&program, "three_months(7)", "16 : Int");
        run(&program, "subscription(price => 0, 7, 0)", "0 : Int");
        reject(
            &program.replace("charge_rate(price)", "charge_rate(price - 1)"),
            "rate = 1",
        );
        reject(&program.replace("months - 1", "months"), "decreases");
        reject(&program.replace("2 * (rate", "3 * (rate"), "counterexample");
        reject(
            &program.replace("charge_rate(price)", "subscription(x => x, price, 0)"),
            "recursive group",
        );
    }
}

#[test]
fn an_immediate_template_can_still_call_the_base_case() {
    let source = "program Local call
  fn apply(template f: fn(Int) -> Int, n: Int) -> Int
    f(n)
  fn step(n: Int) -> Int
    decreases n
    if n <= 0 then 4 else apply(x => step(0), n)
  law value
    then step(2) is 4";
    run(source, "step(2)", "4 : Int");
}

#[test]
fn the_previous_bill_and_the_current_bill_have_separate_guards() {
    let source = include_str!("../examples/previous_bill.bean");
    let out = bean(&["verdict"], source, &[]);
    assert!(out.status.success(), "{out:?}");
    run(source, "adjacent_pairs(statement(5, statement(7, statement(2, end_of_year))))", "21 : Int");
    run(source, "adjacent_pairs(statement(5, statement(-3, statement(2, end_of_year))))", "7 : Int");

    // Reusing the current amount for both inputs would prove this false rule.
    let (unused, _) = source.split_once("  function adjacent_pairs").unwrap();
    let bad = unused.replace("amount + next", "amount - next + 1");
    reject(&bad, "previous.price.amount = 1");
    let out = bean(&["verdict"], &bad, &[]);
    let error = String::from_utf8_lossy(&out.stderr);
    assert!(error.contains("bills = statement(2, end_of_year)") && error.contains("expected 0 to be greater than 0"), "{error}");
    reject(&unused.replace("is greater than 0\n          price", "is at least 0\n          price"), "previous.price.amount = 0");
}

#[test]
fn captured_parameters_keep_their_own_contracts_and_shadowing() {
    let source = "program Changing rates
  fn charge(amount: Int) -> Int
    requires amount > 0
    amount
  fn total(price: fn(Int) -> Int, rate: Int, n: Int) -> Int
    requires rate > 0
    decreases n
    if n <= 0 then 0 else price(rate) + total(x => charge(rate), rate + 1, n - 1)
  law value
    then total(x => 0, 3, 3) is 7";
    run(source, "total(x => 0, 3, 3)", "7 : Int");
    let shadowed = source.replace("    if n <=", "    let rate = 0\n    if n <=");
    reject(&shadowed, "previous.price.rate = 0");
}

#[test]
fn captured_locals_keep_the_values_used_to_create_them() {
    let source = include_str!("../examples/previous_bill.bean");
    let with_local = source
        .replace("          price(amount)", "          let last = amount + 10\n          price(amount)")
        .replace("charge_pair(amount + next)", "charge_pair(last + next - 10)");
    let named_guard = with_local
        .replace("  function pair_total", "  fn positive(n: Int) -> Bool\n    n > 0\n\n  function pair_total")
        .replace("if amount is greater than 0", "if positive(amount)");
    let parallel = with_local
        .replace("let last = amount + 10", "let last, amount = parallel(amount + 10, 0)")
        .replace("price(amount)", "price(last - 10)");
    for program in [&with_local, &parallel, &named_guard] {
        let out = bean(&["verdict"], program, &[]);
        assert!(out.status.success(), "{out:?}");
        run(program, "adjacent_pairs(statement(5, statement(7, statement(2, end_of_year))))", "21 : Int");
        let bad = program.replace("last + next - 10", "last - next - 9");
        reject(&bad, "previous.price.last = 11");
    }
}

#[test]
fn the_next_month_can_use_a_reusable_quote() {
    let source = include_str!("../examples/saved_quote.bean");
    let out = bean(&["verdict"], source, &[]);
    assert!(out.status.success(), "{out:?}");
    run(source, "trial(quoted(7))", "16 : Int");
    run(source, "trial(quoted(0))", "0 : Int");
    reject(
        &source.replace("if quoted_amount(offer) is greater than", "if quoted_amount(offer) is at least"),
        "previous.price.offer = quoted(0)",
    );
    reject(&source.replace("takes price:", "takes template price:"), "captures 'offer'");
    let single_use = source
        .replace("enum Quote", "single-use enum Quote")
        .replace("    requires quoted_amount(offer) is greater than 0\n", "");
    reject(&single_use, "captures 'offer'");
}
