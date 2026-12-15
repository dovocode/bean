mod common;
use common::bean;

const PRICES: &str = include_str!("../examples/same_prices.bean");

fn verify(source: &str) -> String {
    let out = bean(&["verdict", "--emit-proof-terms"], source, &[]);
    assert!(out.status.success(), "{out:?}");
    String::from_utf8(out.stdout).unwrap()
}

fn reject(source: &str, details: &[&str]) {
    for command in [
        &["verdict"][..],
        &["emit", "rust"],
        &["emit", "go"],
        &["emit", "typescript"],
        &["emit", "lean"],
        &["emit", "rocq"],
    ] {
        let out = bean(command, source, &[]);
        let message = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success() && out.stdout.is_empty(),
            "{command:?} accepted {source}"
        );
        for detail in details {
            assert!(
                message.contains(detail),
                "{command:?} expected {detail} in {message}"
            );
        }
    }
}

#[test]
fn same_inputs_for_named_functions_and_inline_rules() {
    let report = verify(PRICES);
    assert!(
        report.contains("input.1") && report.contains("input.2"),
        "{report}"
    );
    reject(
        &PRICES.replace("price + 1 + 1", "price * 2"),
        &["input.1 = 0", "expected 2 to equal 0"],
    );
    reject(
        &PRICES.replace("fee + price", "price + price"),
        &["input.1 = 0", "input.2 = 1", "expected 1 to equal 0"],
    );
}

#[test]
fn callback_inputs_are_independent_of_existing_names() {
    let source = "program Pricing
  fn price(input: Int) -> Int
    input + 2
  law listed
    for any input: Int
    when input is 2
    then price is cost => cost + input";
    verify(source);
    reject(
        &source.replace("cost + input", "input + input"),
        &["input = 2", "input.1 = 0", "expected 2 to equal 4"],
    );
}

#[test]
fn equality_checks_every_call_requirement() {
    let guarded = PRICES.replace(
        "    price + 1 + 1",
        "    requires price > 0\n    price + 1 + 1",
    );
    reject(
        &guarded,
        &["Check the call to 'add_fee_twice'", "input.1 = 0"],
    );
    let safe = guarded.replace(
        "then add_fee is add_fee_twice",
        "for any price: Int\n    when price > 0\n    then add_fee(price) is add_fee_twice(price)",
    );
    verify(&safe);
}

#[test]
fn different_functions_can_agree_on_some_inputs() {
    let source = "program Difference
  fn first(a: Int, b: Int) -> Int
    a
  fn second(a: Int, b: Int) -> Int
    b
  law different
    then first is not second";
    let report = verify(source);
    assert!(
        report.contains("input.1 = 0") && report.contains("input.2 = 1"),
        "{report}"
    );
    let same = source.replace("is not second", "is not first");
    let out = bean(&["verdict"], &same, &[]);
    let error = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success());
    assert!(
        error.contains("could not find") && !error.contains("counterexample"),
        "{error}"
    );
    reject(&format!("{source}\n    todo"), &["marked 'todo'"]);
}

#[test]
fn changing_a_calculation_cannot_hide_a_bad_function_or_a_wrong_type() {
    let steps = "  proof same_prices
    calc
      add_fee
      price => 2 + price
      add_fee_twice";
    let source = format!("{PRICES}\n{steps}");
    verify(&source);
    reject(&source.replace("2 + price", "3 + price"), &["step"]);
    reject(
        &source.replace("price => 2 + price", "7"),
        &["expected a step of type"],
    );
}

#[test]
fn the_counterexample_names_both_the_callback_and_its_inputs() {
    let source = "program Comparisons
  law ignore_order
    for any choose: fn(Int, Int) -> Int
    then choose is (a, b) => choose(b, a)";
    reject(
        source,
        &["choose = (arg1, arg2) => arg1", "input.1 = 0, input.2 = 1"],
    );
    verify(&source.replace("choose(b, a)", "choose(a, b)"));
}

#[test]
fn output_contracts_compare_functions_too() {
    let source = "program Preview
  fn price(a: Int) -> Int
    a + 1
  fn preview(a: Int) -> Int
    ensures price is x => x + 1
    price(a)";
    verify(source);
    reject(
        &source.replace("x + 1", "x + 2"),
        &["preview_ensures", "input.1 = 0"],
    );
}

#[test]
fn enum_witnesses_are_visible_in_the_proof() {
    let report = verify(include_str!("reference/FunctionInputs.bean"));
    assert!(report.contains("input.1 = express"), "{report}");
    assert!(report.contains("input.1 = nothing"), "{report}");
}

#[test]
fn agreement_on_samples_is_never_a_proof_of_equality() {
    let source = "program Threshold
  fn original(price: Int) -> Int
    price
  fn revised(price: Int) -> Int
    if price > 100 then price + 1 else price
  law prices
    then original is revised";
    reject(source, &["input.1 = 101", "expected 101 to equal 102"]);
    let different = source.replace("is revised", "is not revised");
    let report = verify(&different);
    assert!(report.contains("input.1 = 101"), "{report}");
    let negative = different.replace("price > 100", "-100 > price");
    let report = verify(&negative);
    assert!(report.contains("input.1 = -101"), "{report}");

    // The branch is unreachable on the sampled inputs. Neither outcome
    // can be concluded from their agreement alone.
    let missed = source.replace("price > 100", "price * price == 121");
    for claim in [
        missed.clone(),
        missed.replace("is revised", "is not revised"),
    ] {
        let out = bean(&["verdict"], &claim, &[]);
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success() && !error.contains("counterexample"),
            "{out:?}"
        );
    }
}

#[test]
fn the_input_can_depend_on_the_customer_limit() {
    let report = verify(PRICES);
    assert!(report.contains("for any limit: Int"), "{report}");
    assert!(report.contains("input.1 = limit + 1"), "{report}");
    let unguarded = PRICES.replace("    when extra is greater than 0\n", "");
    reject(&unguarded, &["a_positive_surcharge", "could not find"]);
    let out = bean(&["verdict"], &unguarded, &[]);
    let error = String::from_utf8_lossy(&out.stderr);
    assert!(!error.contains("counterexample"), "{error}");
    reject(&format!("{PRICES}    todo"), &["marked 'todo'"]);
}

#[test]
fn only_the_function_inputs_become_witnesses() {
    let source = "program Discounts
  fn regular(price: Int, code: Int) -> Int
    price
  law promotion
    for any input: Int
    for any coupon: Int
    then regular is not (p, c) => if p == input and c == coupon then p - 1 else p";
    let report = verify(source);
    assert!(report.contains("input.1 = input\n"), "{report}");
    assert!(report.contains("input.2 = coupon\n"), "{report}");
    let guarded = source.replace("    price\n", "    requires price > 0\n    price\n");
    reject(&guarded, &["Check the call to 'regular'", "input.1 = 0"]);
}

#[test]
fn the_distinguishing_input_can_be_the_opposite_setting() {
    let source = "program Setting
  fn same(flag: Bool) -> Bool
    flag
  law different
    for any enabled: Bool
    then same is not flag => enabled";
    let report = verify(source);
    assert!(report.contains("input.1 = not enabled"), "{report}");
    reject(
        &source.replace("=> enabled", "=> flag"),
        &["could not find"],
    );
}

#[test]
fn a_generic_input_needs_a_value_of_its_declared_type() {
    let source = "program Generic
  law different<T>
    for any original: fn(T) -> Int
    for any item: T
    then original is not x => original(x) + 1";
    let report = verify(source);
    assert!(report.contains("input.1 = item"), "{report}");
    // T can be empty, even when a function from T to Int exists.
    reject(
        &source.replace("    for any item: T\n", ""),
        &["could not find"],
    );
}

#[test]
fn a_local_name_cannot_stand_in_for_an_outer_parameter() {
    let source = "program Shadow
  fn regular(price: Int) -> Int
    price
  law different
    for any price: Int
    then regular is not price => if price > price then price + 1 else price";
    reject(source, &["could not find"]);
}

#[test]
fn a_custom_input_can_be_given_explicitly() {
    let source = "program Discount
  fn regular(price: Int) -> Int
    price
  fn revised(price: Int, limit: Int) -> Int
    if price == limit + 100 then price - 1 else price
  law different
    for any limit: Int
    there is price: Int where regular(price) is not revised(price, limit)
    witness limit + 100";
    let report = verify(source);
    assert!(report.contains("price = limit + 100"), "{report}");
    reject(
        &source.replace("witness limit + 100", "witness limit"),
        &["counterexample"],
    );
}

#[test]
fn a_callback_cannot_capture_an_explicit_witness() {
    let source = "program Capture
  fn evaluate(f: fn(Int) -> Int) -> Int
    f(0)
  law double
    for any amount: Int
    there is choice: Int where evaluate(amount => choice) + choice is amount
    witness amount";
    // At amount = 1 there is no integer choice with choice + choice = 1.
    reject(source, &["counterexample", "amount = 1"]);
    verify(&source.replace("is amount", "is amount + amount"));
    let chained = source.replace(
        "there is choice: Int where evaluate(amount => choice) + choice is amount\n    witness amount",
        "there is choice: Int
    there is f: fn(Int) -> Int where evaluate(f) + choice is amount
    witness choice = amount
    witness f = amount => choice",
    );
    reject(&chained, &["counterexample", "amount = 1"]);
    verify(&chained.replace("is amount", "is amount + amount"));
}

#[test]
fn a_callback_cannot_capture_a_witness_type_parameter() {
    let source = "program Capture
  fn evaluate(f: fn(Int) -> Int) -> Int
    f(0)
  type Amount(n: Int) = Int where it == evaluate(amount => n)
  law example
    for any amount: Int
    there is choice: Amount(amount) where choice == 0
    witness 0";
    reject(source, &["witness", "amount = 1"]);
    verify(&source.replace(
        "choice == 0\n    witness 0",
        "choice == amount\n    witness amount",
    ));
}

#[test]
fn the_offer_conditions_determine_all_three_inputs_together() {
    let source = include_str!("../examples/special_offers.bean");
    let report = verify(source);
    for value in [
        "input.1 = cost + margin + 1",
        "input.2 = pack",
        "input.3 = coupon",
    ] {
        assert!(report.contains(value), "{report}");
    }

    let same = source.replace(
        "    then regular_price is not",
        "    when cost == 70\n    when margin == 20\n    when pack == 12\n    when coupon == 42\n    then regular_price is",
    );
    reject(
        &same,
        &[
            "input.1 = 91, input.2 = 12, input.3 = 42",
            "expected 91 to equal 90",
        ],
    );
    // The branch can fire, but with a zero margin its outputs agree.
    reject(
        &source.replace("price - 1", "price - margin"),
        &["could not find"],
    );
}

#[test]
fn guard_inputs_are_resolved_in_the_callers_scope() {
    let source = "program Pairs
  fn regular(a: Int, b: Int) -> Int
    a
  fn special(left: Int, right: Int, fee: Int, total: Int) -> Int
    if left == right + 10 and right == total - (fee + 1) then left - 1 else left
  law different
    for any total: Int
    for any fee: Int
    then regular is not (x, y) => special(x, y, total, fee)";
    let report = verify(source);
    assert!(
        report.contains("input.1 = fee - (total + 1) + 10"),
        "{report}"
    );
    assert!(report.contains("input.2 = fee - (total + 1)"), "{report}");
}

#[test]
fn the_false_branch_cannot_negate_an_unrelated_true_comparison() {
    let source = "program Discounts
  fn discount(price: Int) -> Int
    if price == price and price < 100 then 5 else 0
  law always_discounted
    for any price: Int
    then discount(price) is 5";
    reject(source, &["price = 100", "expected 0 to equal 5"]);
    // No sample reaches the failing branch here. Proof search must still
    // consider it, even though price == price is already known to be true.
    let nonlinear = source.replace("price < 100", "price * price < 100");
    reject(&nonlinear, &["could not be proved"]);
    for cmd in [&["check"][..], &["prove"], &["emit", "wgsl"]] {
        let out = bean(cmd, &nonlinear, &[]);
        assert!(!out.status.success() && out.stdout.is_empty(), "{out:?}");
    }
    let out = bean(&["run"], &nonlinear, &["discount(10)"]);
    assert!(!out.status.success() && out.stdout.is_empty(), "{out:?}");
    verify(&source.replace(
        "    then discount",
        "    when price < 100\n    then discount",
    ));
}

#[test]
fn equivalent_offer_conditions_keep_their_meaning() {
    let source = include_str!("../examples/special_offers.bean");
    for condition in ["price - margin > cost", "cost + margin < price"] {
        verify(&source.replace("price > cost + margin", condition));
    }
    let local = source.replace(
        "if price > cost + margin",
        "let minimum = cost + margin\n    if price > minimum",
    );
    verify(&local);
    let inverted = source.replace("code == coupon", "not (code == coupon)");
    let report = verify(&inverted);
    assert!(report.contains("input.3 = coupon + 1"), "{report}");
    reject(
        &inverted.replace("price - 1", "price - margin"),
        &["could not find"],
    );
}

#[test]
fn a_later_argument_gets_a_turn_even_with_many_earlier_choices() {
    let source = "program Fees
  fn last(a: Int, b: Int, c: Int) -> Int
    c
  law different
    for any fee: Int
    for any tax: Int
    then last is not (a, b, c) => fee";
    let report = verify(source);
    assert!(report.contains("input.3 = fee + 1"), "{report}");
}

#[test]
fn the_second_bundle_needs_three_new_inputs_at_once() {
    let source = include_str!("../examples/bundle_prices.bean");
    let report = verify(source);
    for value in ["input.1 = base + 100", "input.2 = 12", "input.3 = 42"] {
        assert!(report.contains(value), "{report}");
    }

    let fixed = source
        .replace("    for any base: Int\n", "")
        .replace("c, base)", "c, 70)");
    let report = verify(&fixed);
    assert!(report.contains("input.1 = 170"), "{report}");
    reject(
        &source.replace(
            "    then regular is not",
            "    when base == 70\n    then regular is",
        ),
        &[
            "input.1 = 170, input.2 = 12, input.3 = 42",
            "expected 170 to equal 169",
        ],
    );
    let above_limit = source.replace(
        "    then regular is not",
        "    when base > 1000\n    then regular is",
    );
    reject(
        &above_limit,
        &[
            "base = 1001, input.1 = 1101, input.2 = 12, input.3 = 42",
            "expected 1101 to equal 1100",
        ],
    );
    verify(&above_limit.replace("base > 1000", "base > 1000 and base < 500"));
    reject(&source.replace("price - 1", "price"), &["could not find"]);
}

#[test]
fn nested_offers_resolve_the_price_from_the_same_pack() {
    let source = "program Packs
  fn regular(price: Int, items: Int, code: Int) -> Int
    price
  fn offer(price: Int, items: Int, code: Int, pack: Int, coupon: Int) -> Int
    if price == items + 10 and items == pack and code == coupon
      price
    else
      if price == items + 10 and items == pack + 100 and code == coupon + 20
        price - 1
      else
        price
  law different
    for any pack: Int
    for any coupon: Int
    then regular is not (p, n, c) => offer(p, n, c, pack, coupon)";
    let report = verify(source);
    for value in [
        "input.1 = pack + 100 + 10",
        "input.2 = pack + 100",
        "input.3 = coupon + 20",
    ] {
        assert!(report.contains(value), "{report}");
    }
    reject(
        &source.replace(
            "    then regular is not",
            "    when pack == 50\n    when coupon == 22\n    then regular is",
        ),
        &[
            "input.1 = 160, input.2 = 150, input.3 = 42",
            "expected 160 to equal 159",
        ],
    );
}

#[test]
fn reaching_else_can_require_every_comparison_to_be_false() {
    let source = "program Codes
  fn old(a: Int, b: Int, c: Int, d: Int, e: Int) -> Int
    0
  fn new(a: Int, b: Int, c: Int, d: Int, e: Int, base: Int) -> Int
    if a != base + 10 or b != base + 20 or c != base + 30 or d != base + 40 or e != base + 50
      0
    else
      1
  law different
    for any base: Int
    then old is not (a, b, c, d, e) => new(a, b, c, d, e, base)";
    let report = verify(source);
    for i in 1..=5 {
        assert!(
            report.contains(&format!("input.{i} = base + {i}0")),
            "{report}"
        );
    }
    let impossible = source.replace("b != base + 20", "a == base + 10");
    reject(&impossible, &["could not find"]);
}

#[test]
fn the_total_and_difference_determine_both_fares() {
    let source = include_str!("../examples/family_fares.bean");
    let report = verify(source);
    assert!(report.contains("input.1 = 2 * base + 60"), "{report}");
    assert!(report.contains("input.2 = base + 30"), "{report}");

    verify(&source.replace("3 * base", "base * 3"));
    verify(
        &source
            .replace("3 * base", "-base * 3")
            .replace("base + 30", "-base + 30"),
    );
    verify(&source.replace("adult - child ==", "adult - child >"));
    let fixed = source
        .replace("    for any base: Int\n", "")
        .replace("c, base)", "c, 1000)");
    let report = verify(&fixed);
    assert!(
        report.contains("input.1 = 2060") && report.contains("input.2 = 1030"),
        "{report}"
    );

    let same = source.replace(
        "    then regular is not",
        "    when base > 1000\n    then regular is",
    );
    reject(
        &same,
        &[
            "base = 1001, input.1 = 2062, input.2 = 1031",
            "expected 3093 to equal 3088",
        ],
    );

    // An integer pair always has a sum and difference of the same parity.
    reject(
        &source.replace("base + 90", "base + 91"),
        &["could not find"],
    );
    reject(&source.replace("child - 5", "child"), &["could not find"]);
}

#[test]
fn one_even_base_disproves_equality_but_cannot_prove_a_discount_for_every_base() {
    let source = include_str!("../examples/family_fares.bean")
        .replace("3 * base", "2 * base")
        .replace(
            "    then regular is not",
            "    when base > 100 and base < 103\n    then regular is",
        );
    verify(&source.replace("base > 100 and base < 103", "base == 101"));
    // The total and difference have opposite parity at 101. Only 102 works.
    reject(
        &source,
        &[
            "base = 102, input.1 = 213, input.2 = 81",
            "expected 294 to equal 289",
        ],
    );
    let direct = source
        .replace(
            "    when base",
            "    for any adult: Int\n    for any child: Int\n    when base",
        )
        .replace(
            "regular is (a, c) => family(a, c, base)",
            "regular(adult, child) is family(adult, child, base)",
        );
    reject(
        &direct,
        &[
            "base = 102, adult = 213, child = 81",
            "expected 294 to equal 289",
        ],
    );
    reject(
        &source.replace("regular is ", "regular is not "),
        &["could not find"],
    );
}

#[test]
fn packing_limits_have_one_distinguishing_order() {
    let source = include_str!("../examples/packing_orders.bean");
    let report = verify(source);
    assert!(report.contains("input.1 = 1251"), "{report}");
    reject(
        &source.replacen("at most 15000", "less than 15000", 1),
        &[
            "small = 500, large = 1000",
            "expected 15000 to be less than 15000",
        ],
    );
    reject(
        &source.replace("fits_today is not", "fits_today is"),
        &["input.1 = 1251", "expected false to equal true"],
    );
    reject(&source.replace("15012", "15000"), &["could not find"]);
}

#[test]
fn shipping_prices_can_cross_inside_a_branch() {
    let source = include_str!("../examples/shipping_prices.bean");
    let report = verify(source);
    assert!(report.contains("input.1 = 102"), "{report}");
    reject(
        &source.replacen("at most 990", "at most 991", 1),
        &["packs = 991", "expected 11492 to be at most 11491"],
    );
    reject(
        &source.replace("shipping is not", "shipping is"),
        &["input.1 = 102", "expected 824 to equal 822"],
    );
    reject(&source.replace("802 + 10", "800 + 12"), &["could not find"]);
}

#[test]
fn symbolic_shipping_prices_follow_the_included_quantity() {
    let source = "program Shipping prices
  fn flat_price(packs: Int) -> Int
    800
  law prices_differ
    for any included: Int
    then flat_price is not packs => if packs <= included then 800 else 798 + 2 * (packs - included)";
    let report = verify(source);
    assert!(report.contains("input.1 = included + 2"), "{report}");
}

#[test]
fn a_saved_charge_can_determine_a_symbolic_input() {
    let source = include_str!("../examples/storage_plan.bean");
    let report = verify(source);
    assert!(report.contains("input.1 = included + 46"), "{report}");
    reject(
        &source.replace("2 * extra", "0 * extra"),
        &["could not find inputs"],
    );
}

#[test]
fn the_exact_cutoff_rejects_both_off_by_one_errors() {
    let source = include_str!("../examples/shipping_prices.bean");
    let cutoff = "packs => packs is at most 990";
    reject(
        &source.replace(cutoff, "packs => packs is at most 989"),
        &["input.1 = 990", "expected true to equal false"],
    );
    reject(
        &source.replace(cutoff, "packs => packs is at most 991"),
        &["input.1 = 991", "expected false to equal true"],
    );
}

#[test]
fn a_comparison_result_can_be_proved_on_either_side_of_a_limit() {
    let source = "program Pricing
  fn affordable(cost: Int, budget: Int) -> Bool
    cost <= budget
  law small_order
    for any price: Int
    when price is at most 5
    then affordable(price, 5) is true
  law large_order
    for any price: Int
    when price is at least 6
    then affordable(price, 5) is false";
    verify(source);
    reject(
        &source.replace("at least 6", "at least 5"),
        &["price = 5", "expected true to equal false"],
    );
}

#[test]
fn scaling_both_sides_preserves_exactly_the_same_comparison() {
    let operators = ["==", "!=", "<", "<=", ">", ">="];
    for left in operators {
        for right in operators {
            let rule = format!(
                "program Compare bounds
  fn first(x: Int) -> Bool
    let amount = 2 * x + 3
    amount {left} 2003
  fn second(x: Int) -> Bool
    x {right} 1000
  law agree
    then first is second"
            );
            let out = bean(&["verdict"], &rule, &[]);
            if left == right {
                assert!(out.status.success(), "{rule}\n{out:?}");
            } else {
                let error = String::from_utf8_lossy(&out.stderr);
                assert!(
                    !out.status.success() && error.contains("counterexample:"),
                    "{rule}\n{out:?}"
                );
            }
        }
    }
}

#[test]
fn the_piece_count_and_pack_limits_agree_at_both_ends() {
    let source = include_str!("../examples/order_sizes.bean");
    verify(source);
    for (limit, wrong, input, result) in [
        (
            "at least 10 and",
            "at least 9 and",
            9,
            "false to equal true",
        ),
        (
            "at least 10 and",
            "at least 11 and",
            10,
            "true to equal false",
        ),
        ("at most 1000", "at most 999", 1000, "true to equal false"),
        ("at most 1000", "at most 1001", 1001, "false to equal true"),
    ] {
        reject(
            &source.replace(limit, wrong),
            &[&format!("input.1 = {input}\n"), result],
        );
    }
}

#[test]
fn the_smallest_order_must_contain_whole_packs() {
    let source = "program Rounding
  fn accepted(packs: Int) -> Bool
    let items = 12 * packs
    items >= 125 and items <= 12005
  law round_bounds
    then accepted is packs => packs >= 11 and packs <= 1000";
    verify(source);
    reject(
        &source.replace("packs >= 11", "packs >= 10"),
        &["input.1 = 10", "expected false to equal true"],
    );
}

#[test]
fn neither_side_of_an_or_can_be_assumed_alone() {
    let source = include_str!("../examples/order_sizes.bean");
    for (claim, counterexample) in [
        ("packs is at most 9", "packs = 1001\n"),
        ("packs is at least 1001", "packs = 9\n"),
    ] {
        reject(
            &source.replace("accepted(packs) is false", claim),
            &["outside_the_range", counterexample],
        );
    }
}

#[test]
fn two_pickup_windows_share_one_conditional() {
    let source = "program Pickup windows
  fn pickup(hour: Int) -> Int
    if (hour >= 8 and hour < 12) or (hour >= 14 and hour < 18) then 5 else 0
  law afternoon
    for any hour: Int
    when hour >= 14 and hour < 18
    then pickup(hour) is 5
  law closed
    for any hour: Int
    when hour < 8 or (hour >= 12 and hour < 14) or hour >= 18
    then pickup(hour) is 0";
    verify(source);
    reject(
        &source.replace("hour < 18) then", "hour <= 18) then"),
        &["hour = 18", "expected 5 to equal 0"],
    );
}

#[test]
fn approval_must_be_for_the_same_order() {
    let source = include_str!("../examples/order_approval.bean");
    let proof = verify(source);
    assert!(!proof.contains("if_split:"), "{proof}");
    reject(
        &source.replace("or not approved(packs)", "or not approved(packs + 1)"),
        &["approved = arg1 => arg1 is 37, packs = 36"],
    );
    reject(
        &source.replace(" and approved(packs)", ""),
        &["approved = arg1 => false, packs = 36"],
    );
}

#[test]
fn approval_checks_both_customer_and_quantity() {
    let source = include_str!("../examples/customer_orders.bean");
    verify(source);
    for (arguments, predicate) in [
        ("customer + 1, packs", "arg1 is 0"),
        ("customer, packs + 1", "arg2 is 36"),
        ("packs, customer", "arg1 is 0"),
    ] {
        let changed = source.replace(
            "or not approved(customer, packs)",
            &format!("or not approved({arguments})"),
        );
        reject(
            &changed,
            &[&format!(
                "approved = (arg1, arg2) => {predicate}, customer = 0, packs = 36"
            )],
        );
    }
}

#[test]
fn callback_samples_reach_both_cutoffs() {
    let source = "program Discounts
  fn accepted(packs: Int, tier: Int, approve: fn(Int, Int) -> Bool) -> Bool
    packs >= 36 and tier >= 10 and approve(packs, tier)
  law valid
    for any approve: fn(Int, Int) -> Bool
    for any packs: Int
    for any tier: Int
    then accepted(packs, tier, approve) is not (packs < 36 or tier < 10 or not approve(packs, tier))";
    verify(source);
    reject(
        &source.replace("not approve(packs, tier)", "not approve(packs, tier + 1)"),
        &["approve = (arg1, arg2) => arg2 is 10, packs = 36, tier = 10"],
    );
}

#[test]
fn two_approved_orders_do_not_approve_either_swap() {
    let orders = include_str!("../examples/customer_orders.bean");
    let claim = "
  law swap
    for any approved: fn(Int, Int) -> Bool
    when accepted(42, 36, approved)
    when accepted(75, 48, approved)
    then (accepted(42, 48, approved) or accepted(75, 36, approved)) is true";
    let rule = "(arg1, arg2) => (arg1 is 42 and arg2 is 36) or (arg1 is 75 and arg2 is 48)";
    reject(
        &format!("{orders}{claim}"),
        &[rule, "expected false to equal true"],
    );
    let policies = include_str!("../examples/order_policies.bean");
    let proof = verify(policies);
    assert!(proof.contains(&format!("input.1 = {rule}")), "{proof}");
    reject(
        &policies.replace("is not approve_swapped", "is approve_swapped"),
        &[rule, "expected true to equal false"],
    );
    reject(
        &policies.replace("is not approve_swapped", "is not approve_both"),
        &["could not find inputs"],
    );
    for (customer, packs, expected) in [
        (42, 36, true),
        (75, 48, true),
        (42, 48, false),
        (75, 36, false),
    ] {
        let call = format!("accepted({customer}, {packs}, {rule})");
        let result = bean(&["run"], orders, &[&call]);
        assert!(result.status.success(), "{result:?}");
        assert!(String::from_utf8_lossy(&result.stdout).starts_with(&format!("{expected} : Bool")));
    }
}

#[test]
fn callback_tables_keep_mixed_inputs_and_distinct_functions_separate() {
    let source = "program Shipping
  fn sent(ask: fn(Bool, Int) -> Bool) -> Bool
    ask(true, 36) and ask(false, 48)
  fn swapped(ask: fn(Bool, Int) -> Bool) -> Bool
    ask(true, 48) and ask(false, 36)
  law different
    then sent is not swapped";
    let proof = verify(source);
    assert!(
        proof.contains("(arg1 is true and arg2 is 36) or (arg1 is false and arg2 is 48)"),
        "{proof}"
    );
    let source = "program Two decisions
  law agree
    for any allowed: fn(Int, Int) -> Bool
    for any paid: fn(Int, Int) -> Bool
    when allowed(42, 36)
    when allowed(75, 48)
    when not allowed(75, 36)
    when paid(75, 36)
    when paid(42, 48)
    then paid(42, 36) is true";
    reject(
        source,
        &[
            "allowed = (arg1, arg2) => (arg1 is 42 and arg2 is 36) or (arg1 is 75 and arg2 is 48)",
            "paid = (arg1, arg2) => (arg1 is 75 and arg2 is 36) or (arg1 is 42 and arg2 is 48)",
        ],
    );
    verify(&source.replace("then paid(42, 36)", "then paid(75, 36)"));
}

#[test]
fn one_rejected_order_can_distinguish_long_lists() {
    let orders = (0..64)
        .map(|n| format!("accept({}, {})", 21 + n, 45 + n))
        .collect::<Vec<_>>()
        .join(" and ");
    let source = format!(
        "program Checks
  fn placed(accept: fn(Int, Int) -> Bool) -> Bool
    {orders}
  fn extra(accept: fn(Int, Int) -> Bool) -> Bool
    placed(accept) and accept(21, 46)
  law different
    then placed is not extra"
    );
    let proof = verify(&source);
    assert!(
        proof.contains("input.1 = (arg1, arg2) => not (arg1 is 21 and arg2 is 46)"),
        "{proof}"
    );
}

#[test]
fn long_chains_compare_the_whole_predicate() {
    for (join, length, cutoff) in [
        ("and", 36, 36),
        ("or", 36, 1),
        ("and", 256, 256),
        ("or", 256, 1),
    ] {
        let terms = (1..=length)
            .map(|n| format!("x >= {n}"))
            .collect::<Vec<_>>()
            .join(&format!(" {join} "));
        let source = format!(
            "program Bounds
  fn matches(x: Int) -> Bool
    {terms}
  law equivalent
    then matches is x => x >= {cutoff}
  law inside
    for any x: Int
    when matches(x)
    then x >= {cutoff}
  law outside
    for any x: Int
    when not matches(x)
    then x < {cutoff}
  law opposite
    for any x: Int
    then matches(x) != (x < {cutoff})"
        );
        let report = verify(&source);
        assert!(!report.contains("if_split:"), "{report}");
        for wrong in [cutoff - 1, cutoff + 1] {
            let mutant = source.replace(&format!("=> x >= {cutoff}"), &format!("=> x >= {wrong}"));
            reject(&mutant, &[&format!("input.1 = {}\n", cutoff.min(wrong))]);
        }
    }
}
