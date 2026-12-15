use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

static NEXT_TEMP: AtomicUsize = AtomicUsize::new(0);

fn repo_path(rel: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join(rel)
}

fn run_bean_file(command: &[&str], file: &Path, extra: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_bean"))
        .env("PATH", "")
        .args(command)
        .arg(file)
        .args(extra)
        .output()
        .unwrap()
}

fn with_temp_bean(label: &str, content: &str, check: impl FnOnce(&Path)) {
    let dir = std::env::temp_dir().join(format!(
        "bean-result-helpers-{label}-{}-{}",
        std::process::id(),
        NEXT_TEMP.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir_all(&dir).unwrap();
    let file = dir.join("case.bean");
    fs::write(&file, content).unwrap();
    check(&file);
    let _ = fs::remove_dir_all(&dir);
}

fn assert_run_starts_with(file: &Path, expr: &str, expected_prefix: &str) {
    let out = run_bean_file(&["run"], file, &[expr]);
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "run `{expr}` failed:\nstdout: {stdout}\nstderr: {stderr}"
    );
    assert!(
        stdout.starts_with(expected_prefix),
        "run `{expr}` expected `{expected_prefix}`, got `{stdout}`"
    );
}

#[test]
fn stdlib_modules_and_base_verify_independently() {
    let modules = [
        ("lib/core.bean", "Core Helpers — 20 laws"),
        ("lib/pair.bean", "Pair Helpers — 8 laws"),
        ("lib/maybe.bean", "Maybe Helpers — 23 laws"),
        ("lib/either.bean", "Either Helpers — 12 laws"),
        ("lib/result.bean", "Result Helpers — 52 laws"),
        ("lib/state_result.bean", "StateResult Helpers — 62 laws"),
        ("lib/base.bean", "Base Standard Library — 82 laws"),
    ];

    for (rel, expected_summary) in modules {
        let path = repo_path(rel);
        let out = run_bean_file(&["verdict"], &path, &[]);
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success(),
            "verdict failed on {rel}:\nstdout: {stdout}\nstderr: {stderr}"
        );
        assert!(
            stdout.contains(expected_summary),
            "unexpected summary for {rel}:\n{stdout}"
        );
    }
}

#[test]
fn stdlib_constructors_helpers_and_short_circuit_paths_evaluate() {
    let base = repo_path("lib/base.bean");
    let cases = [
        // Unit, Bool, Int, Cmp, Poll (B18)
        ("unit_value", "unit_value : Unit"),
        ("bool_not(true)", "false : Bool"),
        ("bool_and(true, false)", "false : Bool"),
        ("bool_or(false, true)", "true : Bool"),
        ("bool_xor(true, true)", "false : Bool"),
        ("bool_implies(true, false)", "false : Bool"),
        ("bool_eq(true, true)", "true : Bool"),
        ("int_eq(7, 7)", "true : Bool"),
        ("int_min(9, 4)", "4 : Int"),
        ("int_max(9, 4)", "9 : Int"),
        ("cmp_ints(1, 2)", "less : Cmp"),
        ("cmp_ints(2, 2)", "equal : Cmp"),
        ("cmp_ints(5, 2)", "greater : Cmp"),
        ("cmp_flip(less)", "greater : Cmp"),
        ("cmp_then(greater, equal)", "greater : Cmp"),
        ("cmp_then(greater, less)", "less : Cmp"),
        ("poll_is_ready(ready(5))", "true : Bool"),
        ("poll_is_pending(pending)", "true : Bool"),
        ("poll_map(x => x + 1, ready(4))", "ready(5) : Poll<Int>"),
        ("poll_map(bool_not, pending)", "pending : Poll<Bool>"),
        ("poll_unwrap_or(99, pending)", "99 : Int"),
        ("poll_or(ready(9), pending)", "ready(9) : Poll<Int>"),
        // Pair (B18)
        ("pair_first(pair_of(10, true))", "10 : Int"),
        ("pair_second(pair_of(10, true))", "true : Bool"),
        ("pair_swap(pair_of(10, true))", "pair_of(true, 10) : Pair<Bool, Int>"),
        ("pair_duplicate(7)", "pair_of(7, 7) : Pair<Int, Int>"),
        ("pair_map_first(x => x * 2, pair_of(3, false))", "pair_of(6, false) : Pair<Int, Bool>"),
        ("pair_map_second(b => not b, pair_of(3, false))", "pair_of(3, true) : Pair<Int, Bool>"),
        ("pair_bimap(x => x + 1, b => not b, pair_of(3, false))", "pair_of(4, true) : Pair<Int, Bool>"),
        ("pair_apply((a, b) => a + b, pair_of(4, 5))", "9 : Int"),
        // Maybe (B18, B17, L40)
        ("maybe_is_some(some(3))", "true : Bool"),
        ("maybe_is_none(none)", "true : Bool"),
        ("maybe_unwrap_or(0, some(8))", "8 : Int"),
        ("maybe_unwrap_or(0, none)", "0 : Int"),
        ("maybe_map(x => x * 3, some(4))", "some(12) : Maybe<Int>"),
        ("maybe_map(bool_not, none)", "none : Maybe<Bool>"),
        ("some(4) |> maybe_then(x => if x > 0 then some(x + 1) else none)", "some(5) : Maybe<Int>"),
        ("some(0) |> maybe_then(x => if x > 0 then some(x + 1) else none)", "none : Maybe<Int>"),
        ("maybe_flatten(some(some(6)))", "some(6) : Maybe<Int>"),
        ("maybe_flatten(some(maybe_filter(x => x > 5, some(2))))", "none : Maybe<Int>"),
        ("maybe_filter(x => x > 5, some(8))", "some(8) : Maybe<Int>"),
        ("maybe_filter(x => x > 5, some(2))", "none : Maybe<Int>"),
        ("maybe_or(some(99), none)", "some(99) : Maybe<Int>"),
        ("maybe_or(some(99), some(7))", "some(7) : Maybe<Int>"),
        ("maybe_zip(some(true), some(3))", "some(pair_of(3, true)) : Maybe<Pair<Int, Bool>>"),
        ("maybe_zip(maybe_filter(x => x > 5, some(2)), some(3))", "none : Maybe<Pair<Int, Int>>"),
        ("maybe_map2((a, b) => a + b, some(5), some(6))", "some(11) : Maybe<Int>"),
        ("maybe_match(x => x + 10, -1, some(4))", "14 : Int"),
        ("maybe_match(bool_not, false, none)", "false : Bool"),
        // Either (B18)
        ("either_is_left(left(1))", "true : Bool"),
        ("either_is_right(right(2))", "true : Bool"),
        ("either_swap(left(1))", "right(1) : Either<"),
        ("either_map_left(l => l + 1, left(4))", "left(5) : Either<Int, "),
        ("either_map_right(r => r * 2, right(4))", "right(8) : Either<"),
        ("either_bimap(l => l + 1, r => r * 2, result_to_either(result_from_maybe(9, some(4))))", "right(8) : Either<Int, Int>"),
        ("either_bimap(l => l + 1, r => r * 2, result_to_either(result_from_maybe(9, maybe_filter(x => x > 5, some(2)))))", "left(10) : Either<Int, Int>"),
        ("either_fold(l => l - 1, r => r + 1, result_to_either(result_from_maybe(10, maybe_filter(x => x > 5, some(2)))))", "9 : Int"),
        ("either_fold(l => l - 1, r => r + 1, result_to_either(result_from_maybe(10, some(10))))", "11 : Int"),
        ("either_left_or(0, right(5))", "0 : Int"),
        ("either_right_or(0, left(5))", "0 : Int"),
        // Result (B18, B17, L40)
        ("result_is_ok(ok(1))", "true : Bool"),
        ("result_is_err(err(2))", "true : Bool"),
        ("result_unwrap_or(0, err(9))", "0 : Int"),
        ("result_unwrap_or_else(e => e * 10, result_from_maybe(3, maybe_filter(x => x > 5, some(2))))", "30 : Int"),
        ("result_map(x => x + 2, ok(5))", "ok(7) : Result<Int, "),
        ("result_map(bool_not, err(9))", "err(9) : Result<Bool, Int>"),
        ("result_map_err(e => e + 1, err(9))", "err(10) : Result<"),
        ("result_bimap(x => x + 1, e => e - 1, result_from_maybe(9, some(5)))", "ok(6) : Result<Int, Int>"),
        ("result_bimap(x => x + 1, e => e - 1, result_from_maybe(9, maybe_filter(x => x > 5, some(2))))", "err(8) : Result<Int, Int>"),
        ("result_flatten(ok(result_from_maybe(0, some(4))))", "ok(4) : Result<Int, Int>"),
        ("result_flatten(result_from_maybe(0, some(result_from_maybe(7, maybe_filter(x => x > 5, some(2))))))", "err(7) : Result<Int, Int>"),
        ("result_or(result_from_maybe(0, some(99)), result_from_maybe(1, maybe_filter(x => x > 5, some(2))))", "ok(99) : Result<Int, Int>"),
        ("result_ensure(x => x > 0, -1, result_from_maybe(0, some(5)))", "ok(5) : Result<Int, Int>"),
        ("result_ensure(x => x > 0, -1, result_from_maybe(0, some(0)))", "err(-1) : Result<Int, Int>"),
        ("result_ensure(bool_not, -1, err(-9))", "err(-9) : Result<Bool, Int>"),
        ("result_zip(result_from_maybe(2, maybe_filter(x => x > 5, some(2))), result_from_maybe(1, maybe_filter(x => x > 5, some(2))))", "err(1) : Result<Pair<Int, Int>, Int>"),
        ("result_map2((a, b) => a + b, result_from_maybe(0, some(3)), result_from_maybe(0, some(4)))", "ok(7) : Result<Int, Int>"),
        ("result_from_maybe(404, maybe_filter(x => x > 5, some(2)))", "err(404) : Result<Int, Int>"),
        ("result_from_maybe(404, some(200))", "ok(200) : Result<Int, Int>"),
        ("result_to_maybe(ok(5))", "some(5) : Maybe<Int>"),
        ("result_to_maybe(err(5))", "none : Maybe<"),
        ("result_to_either(err(5))", "left(5) : Either<Int, "),
        ("either_to_result(right(5))", "ok(5) : Result<Int, "),
        // StateResult (B17, L40)
        ("state_is_ok(step_ok(1, 10))", "true : Bool"),
        ("state_is_ok(step_err(2, 10))", "false : Bool"),
        ("state_get_state(step_err(2, 7))", "7 : Int"),
        ("state_modify(s => s + 5, step_ok(1, 10))", "step_ok(1, 15) : StateResult<Int, Int, "),
        ("state_modify(s => s + 5, step_err(9, 10))", "step_err(9, 10) : StateResult<Int, "),
        ("state_to_result(step_ok(2, 8))", "ok(pair_of(2, 8)) : Result<Pair<Int, Int>, Pair<"),
        ("state_to_result(step_err(3, 8))", "err(pair_of(3, 8)) : Result<Pair<"),
    ];

    for (expr, expected) in cases {
        assert_run_starts_with(&base, expr, expected);
    }
}

#[test]
fn example_result_helpers_verifies_and_runs_all_workflows() {
    let example = repo_path("examples/result_helpers.bean");
    let verdict = run_bean_file(&["verdict"], &example, &[]);
    let stdout = String::from_utf8_lossy(&verdict.stdout);
    let stderr = String::from_utf8_lossy(&verdict.stderr);
    assert!(
        verdict.status.success(),
        "example verdict failed:\nstdout: {stdout}\nstderr: {stderr}"
    );
    for theorem in [
        "split_equally_calls_checked_divide_1",
        "missing_price_short_circuits",
        "non_positive_price_short_circuits",
        "valid_quote_within_limit",
        "over_limit_recovers_to_cap",
        "split_quote_rejects_zero_parts",
        "combine_quotes_keeps_first_error",
        "workflow_stops_on_first_failure_and_keeps_initial_budget",
        "workflow_stops_on_second_failure_and_preserves_first_debit",
        "workflow_recovery_preserves_remaining_budget",
        "workflow_reports_total_spent_and_balance",
        "invalid_second_charge_cannot_increase_the_balance",
        "process_batch_preserves_prior_failure",
    ] {
        assert!(stdout.contains(theorem), "missing theorem {theorem}:\n{stdout}");
    }

    let runs = [
        ("quote_order(some(25), 3, 100)", "ok(75) : Result<Int, OrderError>"),
        ("quote_order(none, 3, 100)", "err(missing_price) : Result<Int, OrderError>"),
        ("quote_order(some(0), 3, 100)", "err(non_positive_amount) : Result<Int, OrderError>"),
        ("quote_order(some(25), 0, 100)", "err(non_positive_amount) : Result<Int, OrderError>"),
        ("quote_order(some(40), 3, 100)", "err(over_limit) : Result<Int, OrderError>"),
        ("quote_with_cap(some(40), 3, 100)", "ok(100) : Result<Int, OrderError>"),
        ("quote_with_cap(none, 3, 100)", "err(missing_price) : Result<Int, OrderError>"),
        ("split_quote(some(30), 2, 100, 3)", "ok(20) : Result<Int, OrderError>"),
        ("split_quote(some(30), 2, 100, 0)", "err(division_by_zero) : Result<Int, OrderError>"),
        ("split_quote(none, 2, 100, 0)", "err(missing_price) : Result<Int, OrderError>"),
        ("combine_quotes(ok(10), ok(20))", "ok(pair_of(10, 20)) : Result<Pair<Int, Int>, OrderError>"),
        ("combine_quotes(err(missing_price), err(over_limit))", "err(missing_price) : Result<Pair<Int, Int>, OrderError>"),
        ("total_two_quotes(ok(10), ok(20))", "ok(30) : Result<Int, OrderError>"),
        ("total_two_quotes(ok(10), err(over_limit))", "err(over_limit) : Result<Int, OrderError>"),
        ("route_choice(right(15))", "ok(30) : Result<Int, OrderError>"),
        ("route_choice(left(over_limit))", "err(over_limit) : Result<Int, OrderError>"),
        ("run_two_charges(10, 4, -8)", "step_err(non_positive_amount, 6) : StateResult<Int, Int, OrderError>"),
        ("run_two_charges(10, 4, 5)", "step_ok(9, 1) : StateResult<Int, Int, OrderError>"),
        ("run_two_charges(10, 0, 5)", "step_err(non_positive_amount, 10) : StateResult<Int, Int, OrderError>"),
        ("run_two_charges(10, 12, 5)", "step_err(insufficient_budget, 10) : StateResult<Int, Int, OrderError>"),
        ("run_two_charges(10, 4, 8)", "step_err(insufficient_budget, 6) : StateResult<Int, Int, OrderError>"),
        ("run_two_charges_or_keep_budget(10, 4, 8)", "step_ok(0, 6) : StateResult<Int, Int, OrderError>"),
        ("run_two_charges_or_keep_budget(10, 0, 8)", "step_err(non_positive_amount, 10) : StateResult<Int, Int, OrderError>"),
        (
            "process_batch(next_item(3, next_item(4, empty_batch)), step_ok(0, 10))",
            "step_ok(7, 3) : StateResult<Int, Int, OrderError>",
        ),
        (
            "process_batch(next_item(4, next_item(8, next_item(1, empty_batch))), step_ok(0, 10))",
            "step_err(insufficient_budget, 6) : StateResult<Int, Int, OrderError>",
        ),
        (
            "process_batch(next_item(4, next_item(0, next_item(20, empty_batch))), step_ok(0, 10))",
            "step_err(non_positive_amount, 6) : StateResult<Int, Int, OrderError>",
        ),
        ("poll_price_status(ready(5), 10)", "ready(less) : Poll<Cmp>"),
        ("poll_price_status(ready(10), 10)", "ready(equal) : Poll<Cmp>"),
        ("poll_price_status(pending, 10)", "pending : Poll<Cmp>"),
    ];

    for (expr, expected) in runs {
        assert_run_starts_with(&example, expr, expected);
    }
}

#[test]
fn broken_preconditions_and_laws_are_rejected() {
    let base_abs = repo_path("lib/base.bean");
    let example_src = fs::read_to_string(repo_path("examples/result_helpers.bean"))
        .unwrap()
        .replace("../lib/base.bean", &base_abs.display().to_string());

    // 1. Weakening the guard before `checked_divide` must fail verdict and every emitter.
    let broken_guard = example_src.replace(
        "if parts is greater than 0 then ok(checked_divide(total, parts))",
        "if parts is at least 0 then ok(checked_divide(total, parts))",
    );
    assert_ne!(broken_guard, example_src);
    with_temp_bean("broken-guard", &broken_guard, |path| {
        for command in [
            &["verdict"][..],
            &["emit", "rust"],
            &["emit", "go"],
            &["emit", "typescript"],
            &["emit", "lean"],
            &["emit", "rocq"],
        ] {
            let out = run_bean_file(command, path, &[]);
            let err = String::from_utf8_lossy(&out.stderr);
            assert!(
                !out.status.success() && out.stdout.is_empty(),
                "{command:?} unexpectedly accepted broken guard"
            );
            assert!(
                err.contains("Check the call to 'checked_divide'") && err.contains("parts = 0"),
                "{command:?} diagnostic did not name checked_divide and parts = 0:\n{err}"
            );
        }
    });

    // 2. Claiming the second error wins in `combine_quotes` must fail with a counterexample.
    let broken_error_order = example_src.replace(
        "then combine_quotes(err(first_error), err(second_error)) is err(first_error)",
        "then combine_quotes(err(first_error), err(second_error)) is err(second_error)",
    );
    assert_ne!(broken_error_order, example_src);
    with_temp_bean("broken-error-order", &broken_error_order, |path| {
        let out = run_bean_file(&["verdict"], path, &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && out.stdout.is_empty());
        assert!(
            err.contains("combine_quotes_keeps_first_error"),
            "unexpected diagnostic:\n{err}"
        );
    });

    // 3. Forgetting the preserved first debit in the stateful monad must fail.
    let broken_state = example_src.replace(
        "then run_two_charges(budget, first_charge, second_charge) is step_err(insufficient_budget, budget - first_charge)",
        "then run_two_charges(budget, first_charge, second_charge) is step_err(insufficient_budget, budget)",
    );
    assert_ne!(broken_state, example_src);
    with_temp_bean("broken-state", &broken_state, |path| {
        let out = run_bean_file(&["verdict"], path, &[]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && out.stdout.is_empty());
        assert!(
            err.contains("workflow_stops_on_second_failure_and_preserves_first_debit"),
            "unexpected diagnostic:\n{err}"
        );
    });
}

#[test]
fn external_consumer_can_import_base_and_emit_all_targets() {
    let base_abs = repo_path("lib/base.bean");
    let consumer = format!(
        "\
program Consumer Reuse
  import \"{}\"

  function safe_discount
    takes price: Maybe<Int>
    takes discount: Int
    returns Result<Int, Int>
    price |> result_from_maybe(404) |> result_ensure(p => p is greater than discount, 422) |> result_map(p => p - discount)

  law missing_price_returns_404
    for any discount: Int
    then safe_discount(none, discount) is err(404)

  law valid_discount_applies
    for any price: Int
    for any discount: Int
    when price is greater than discount
    then safe_discount(some(price), discount) is ok(price - discount)
",
        base_abs.display()
    );

    with_temp_bean("consumer", &consumer, |path| {
        let verdict = run_bean_file(&["verdict"], path, &[]);
        assert!(
            verdict.status.success(),
            "consumer verdict failed:\n{}",
            String::from_utf8_lossy(&verdict.stderr)
        );
        assert_run_starts_with(path, "safe_discount(some(50), 10)", "ok(40) : Result<Int, Int>");
        assert_run_starts_with(path, "safe_discount(some(5), 10)", "err(422) : Result<Int, Int>");
        assert_run_starts_with(path, "safe_discount(none, 10)", "err(404) : Result<Int, Int>");

        for target in ["rust", "go", "typescript", "lean", "rocq"] {
            let emitted = run_bean_file(&["emit", target], path, &[]);
            assert!(
                emitted.status.success() && !emitted.stdout.is_empty(),
                "emit {target} failed:\n{}",
                String::from_utf8_lossy(&emitted.stderr)
            );
        }
    });
}
