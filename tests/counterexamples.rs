mod common;
use common::bean;

#[test]
fn equations_supply_inputs_outside_the_sample_pool_in_dependency_order() {
    let source = "program Discount
  law matching_rates
    for any rate: Int
    for any fee: Int
    for any total: Int
    when total is fee + 10
    when fee is rate + 50
    when rate is greater than 0
    then total is less than 60";
    let reversed = source
        .replace("total is fee + 10", "fee + 10 is total")
        .replace("fee is rate + 50", "rate + 50 is fee");
    for program in [source, &reversed] {
        let out = bean(&["verdict"], program, &[]);
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success());
        assert!(error.contains("rate = 1, fee = 51, total = 61"), "{error}");
    }

    let valid = source.replace("less than", "greater than");
    let out = bean(&["verdict"], &valid, &[]);
    assert!(out.status.success(), "{out:?}");
}

#[test]
fn cyclic_equations_are_rechecked_before_reporting_a_failure() {
    let source = "program Pair
  law same_bill
    for any left: Int
    for any right: Int
    for any total: Int
    when left is right + 10
    when right is left - 10
    when total is left + 100
    then total is right";
    let out = bean(&["verdict"], source, &[]);
    assert!(!out.status.success());
    let error = String::from_utf8_lossy(&out.stderr);
    assert!(
        error.contains("left = 0, right = -10, total = 100"),
        "{error}"
    );

    let impossible = source.replace("left - 10", "left - 9");
    let out = bean(&["verdict"], &impossible, &[]);
    assert!(out.status.success(), "{out:?}");
}

#[test]
fn expensive_sample_does_not_prevent_a_direct_proof() {
    let source = "program Deep
  fn count(n: Int) -> Int
    decreases n
    if n <= 0 then 0 else 1 + count(n - 1)
  law obvious
    for any n: Int
    when n is 1000000
    then count(n) is count(n)";
    let out = bean(&["verdict"], source, &[]);
    assert!(out.status.success(), "{out:?}");
}

#[test]
fn an_inline_callback_can_disprove_a_law_without_a_named_function() {
    let source = "program Checks
  law ignore_second
    for any choose: fn(Int, Int) -> Int
    then choose(7, 3) is choose(7, 4)";
    let out = bean(&["verdict"], source, &[]);
    let error = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success());
    assert!(error.contains("choose = (arg1, arg2) => arg2"), "{error}");
    assert!(error.contains("expected 3 to equal 4"), "{error}");

    let same = source.replace("choose(7, 3) is choose(7, 4)", "choose is choose");
    let out = bean(&["verdict"], &same, &[]);
    assert!(out.status.success(), "{out:?}");
}

#[test]
fn the_same_fares_break_the_limit_in_when_clauses_and_in_a_branch() {
    let conditions = "program Ticket sales
  law adult_limit
    for any adult: Int
    for any child: Int
    when adult + child is 3000
    when adult - child is 1000
    then adult is less than 2000";
    let branch = "program Ticket sales
  fn sale(adult: Int, child: Int) -> Int
    if adult + child == 3000 and adult - child == 1000 then adult else 0
  law adult_limit
    for any adult: Int
    for any child: Int
    then sale(adult, child) is less than 2000";
    for source in [conditions, branch] {
        let out = bean(&["verdict"], source, &[]);
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success());
        assert!(error.contains("adult = 2000, child = 1000"), "{error}");
        assert!(
            error.contains("expected 2000 to be less than 2000"),
            "{error}"
        );
        let fixed = source.replace("less than", "at most");
        let out = bean(&["verdict"], &fixed, &[]);
        assert!(out.status.success(), "{out:?}");
    }
}

#[test]
fn the_limit_guides_the_search_even_without_an_if() {
    let source = "program Orders
  fn pieces(count: Int) -> Int
    12 * count
  law maximum
    for any packs: Int
    when packs is at least 0
    then pieces(packs) is at most 12000";
    for law in [
        source.to_owned(),
        source.replace("pieces(packs)", "12 * packs"),
        source.replace("    when packs is at least 0\n", ""),
    ] {
        let out = bean(&["verdict"], &law, &[]);
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success());
        assert!(error.contains("packs = 1001"), "{error}");
        assert!(
            error.contains("expected 12012 to be at most 12000"),
            "{error}"
        );
    }
    let capped = source.replace("12 * count", "if count > 1000 then 12000 else 12 * count");
    let out = bean(&["verdict"], &capped, &[]);
    assert!(out.status.success(), "{out:?}");
}

#[test]
fn the_solver_leaves_room_to_try_flags_that_it_does_not_model() {
    let source = "program Ticket sales
  law child_limit
    for any adult: Int
    for any child: Int
    for any extra_a: Int
    for any extra_b: Int
    for any active: Bool
    for any invited: Bool
    when active or invited
    when adult + child is 3000
    when adult - child is at least 998
    then child is at most 1000";
    // The ordinary sample grid exceeds 512 assignments. After finding the
    // only possible prices, replay still needs to try a second pair of flags.
    let out = bean(&["verdict"], source, &[]);
    let error = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success());
    assert!(error.contains("adult = 1999, child = 1001"), "{error}");
    assert!(error.contains("active = false, invited = true"), "{error}");
    let out = bean(&["verdict"], &source.replace("998", "1000"), &[]);
    assert!(out.status.success(), "{out:?}");
}

#[test]
fn a_predicate_claim_searches_for_the_opposite_result() {
    let source = "program Orders
  fn permitted(count: Int) -> Bool
    12 * count <= 12000
  law maximum
    for any packs: Int
    when packs is at least 0
    then permitted(packs) is true";
    for claim in [
        "permitted(packs) is true",
        "true is permitted(packs)",
        "permitted(packs) is not false",
    ] {
        let law = source.replace("permitted(packs) is true", claim);
        let out = bean(&["verdict"], &law, &[]);
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success());
        assert!(error.contains("packs = 1001"), "{error}");
    }
    // The solver cannot encode the square. Replay must reject the suggested 1001.
    let guarded = source.replace(
        "    then",
        "    when packs * packs is less than 10\n    then",
    );
    let out = bean(&["verdict"], &guarded, &[]);
    let error = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success() || error.contains("could not be proved"),
        "{out:?}"
    );
    assert!(!error.contains("counterexample"), "{error}");
}

#[test]
fn try_small_orders_before_solving_the_large_order_price() {
    let source = "program Pricing
  fn fee(packs: Int) -> Int
    if packs <= 100 then 800 + packs else 12 * (packs - 100)
  law capped
    for any packs: Int
    when packs is at least 0
    then fee(packs) is at most 800";
    for (small, expected) in [
        ("800 + packs", "packs = 1\n  expected 801 to be at most 800"),
        ("800", "packs = 167\n  expected 804 to be at most 800"),
    ] {
        let law = source.replace("800 + packs", small);
        let out = bean(&["verdict"], &law, &[]);
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && error.contains(expected), "{out:?}");
    }
    // The price exceeds 800 at 67 packs, where the guard rules it out.
    let guarded = source.replace(
        "if packs <= 100 then 800 + packs else 12 * (packs - 100)",
        "if packs * packs <= 100 then 12 * packs else 0",
    );
    let out = bean(&["verdict"], &guarded, &[]);
    let error = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success() || error.contains("could not be proved"),
        "{out:?}"
    );
    assert!(!error.contains("counterexample"), "{error}");
}

#[test]
fn a_predicate_can_compare_the_last_of_three_price_tiers() {
    for body in [
        "rate(packs) <= allowance(packs)",
        "within_budget(rate(packs), allowance(packs))",
        "let cost = rate(packs)\n    let budget = allowance(packs)\n    within_budget(cost, budget)",
        "let cost, budget = parallel(rate(packs), allowance(packs))\n    within_budget(cost, budget)",
        "let allowed = within_budget(rate(packs), allowance(packs))\n    allowed",
    ] {
        let law = format!("program Shipping prices
  fn rate(packs: Int) -> Int
    if packs <= 10 then 0 else if packs <= 100 then 800 else 800 + 12 * (packs - 100)
  fn allowance(packs: Int) -> Int
    if packs <= 100 then 800 else if packs <= 500 then 11000 else 10500 + packs
  fn within_budget(cost: Int, budget: Int) -> Bool
    cost <= budget
  fn fits(packs: Int) -> Bool
    {body}
  law fits_budget
    for any packs: Int
    when packs is at least 0
    then fits(packs) is true");
        let out = bean(&["verdict"], &law, &[]);
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success());
        assert!(error.contains("packs = 991"), "{error}");
        assert!(error.contains("expected false to equal true"), "{error}");
        let bounded = law.replace(
            "    then fits",
            "    when packs is at most 990\n    then fits",
        );
        let out = bean(&["verdict"], &bounded, &[]);
        assert!(out.status.success(), "{out:?}");
    }
}
