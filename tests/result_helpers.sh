#!/usr/bin/env bash
# Compiled-target client tests for lib/base.bean and examples/result_helpers.bean
# across Rust, Go, and TypeScript.
set -euo pipefail

repo_root=$(cd "$(dirname "$0")/.." && pwd)
target_dir="${CARGO_TARGET_DIR:-$repo_root/target}"
bean_bin="${BEAN:-$target_dir/debug/bean}"

if [ -z "${BEAN:-}" ]; then
  (cd "$repo_root" && CARGO_TARGET_DIR="$target_dir" cargo build --locked --offline --quiet)
fi

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

"$bean_bin" emit rust "$repo_root/examples/result_helpers.bean" > "$work/result_helpers.rs"
"$bean_bin" emit go "$repo_root/examples/result_helpers.bean" > "$work/result_helpers.go"
"$bean_bin" emit typescript "$repo_root/examples/result_helpers.bean" > "$work/result_helpers.ts"

# 1. Rust client test
cat > "$work/main.rs" <<'RS'
mod result_helpers;
use result_helpers as rh;
use std::sync::atomic::{AtomicUsize, Ordering};

fn main() {
    // Core B18 constructors & helpers
    assert_eq!(rh::bool_not(true), false);
    assert_eq!(rh::cmp_ints(1, 2), rh::less());
    assert_eq!(rh::cmp_flip(rh::less()), rh::greater());
    assert_eq!(rh::cmp_then(rh::greater(), rh::equal()), rh::greater());
    assert_eq!(rh::cmp_then(rh::greater(), rh::less()), rh::less());
    assert_eq!(rh::poll_map(&|x: i64| x + 1, rh::ready(4)), rh::ready(5));
    assert_eq!(rh::poll_unwrap_or(99, rh::pending::<i64>()), 99);

    // Pair helpers
    let p = rh::pair_of(10_i64, true);
    assert_eq!(rh::pair_first(p.clone()), 10);
    assert_eq!(rh::pair_second(p.clone()), true);
    assert_eq!(rh::pair_swap(p.clone()), rh::pair_of(true, 10_i64));
    assert_eq!(
        rh::pair_bimap(&|x: i64| x + 1, &|b: bool| !b, p),
        rh::pair_of(11_i64, false)
    );

    // Real runtime short-circuit check: callback must not run on none / err / left / step_err
    let calls = AtomicUsize::new(0);
    let bump = |x: i64| {
        calls.fetch_add(1, Ordering::SeqCst);
        x + 1
    };
    assert_eq!(rh::maybe_map(&bump, rh::none::<i64>()), rh::none::<i64>());
    assert_eq!(
        rh::result_map(&bump, rh::err::<i64, i64>(404)),
        rh::err::<i64, i64>(404)
    );
    assert_eq!(
        rh::either_map_right(&bump, rh::left::<i64, i64>(7)),
        rh::left::<i64, i64>(7)
    );
    assert_eq!(
        rh::state_map(&bump, rh::step_err::<i64, i64, i64>(9, 5)),
        rh::step_err::<i64, i64, i64>(9, 5)
    );
    assert_eq!(calls.load(Ordering::SeqCst), 0, "short-circuit invoked callback");

    // Precondition wrapper on checked_divide
    assert_eq!(rh::try_checked_divide(20, 4), Some(5));
    assert_eq!(rh::try_checked_divide(20, 0), None);

    // Order quote pipeline (Result + Maybe + recovery)
    assert_eq!(rh::quote_order(rh::some(25), 3, 100), rh::ok(75));
    assert_eq!(rh::quote_order(rh::none(), 3, 100), rh::err(rh::missing_price()));
    assert_eq!(rh::quote_order(rh::some(0), 3, 100), rh::err(rh::non_positive_amount()));
    assert_eq!(rh::quote_order(rh::some(40), 3, 100), rh::err(rh::over_limit()));
    assert_eq!(rh::quote_with_cap(rh::some(40), 3, 100), rh::ok(100));
    assert_eq!(rh::split_quote(rh::some(30), 2, 100, 3), rh::ok(20));
    assert_eq!(rh::split_quote(rh::some(30), 2, 100, 0), rh::err(rh::division_by_zero()));
    assert_eq!(rh::split_quote(rh::none(), 2, 100, 0), rh::err(rh::missing_price()));
    assert_eq!(
        rh::combine_quotes(rh::err(rh::missing_price()), rh::err(rh::over_limit())),
        rh::err(rh::missing_price())
    );
    assert_eq!(rh::route_choice(rh::right(15)), rh::ok(30));
    assert_eq!(rh::route_choice(rh::left(rh::over_limit())), rh::err(rh::over_limit()));

    // B17 / L40 stateful short-circuiting monad & batch loop
    assert_eq!(rh::run_two_charges(10, 4, 5), rh::step_ok(9, 1));
    assert_eq!(rh::run_two_charges(10, 0, 5), rh::step_err(rh::non_positive_amount(), 10));
    assert_eq!(rh::run_two_charges(10, 4, -8), rh::step_err(rh::non_positive_amount(), 6));
    assert_eq!(rh::run_two_charges(10, 4, 8), rh::step_err(rh::insufficient_budget(), 6));
    assert_eq!(rh::run_two_charges_or_keep_budget(10, 4, 8), rh::step_ok(0, 6));

    let batch_over = rh::next_item(4, rh::next_item(8, rh::next_item(1, rh::empty_batch())));
    assert_eq!(
        rh::process_batch(batch_over, rh::step_ok(0, 10)),
        rh::step_err(rh::insufficient_budget(), 6)
    );
    let batch_order = rh::next_item(4, rh::next_item(0, rh::next_item(20, rh::empty_batch())));
    assert_eq!(
        rh::process_batch(batch_order, rh::step_ok(0, 10)),
        rh::step_err(rh::non_positive_amount(), 6)
    );
    assert_eq!(rh::poll_price_status(rh::ready(5), 10), rh::ready(rh::less()));
    assert_eq!(rh::poll_price_status(rh::pending(), 10), rh::pending());
}
RS
rustc --edition 2021 "$work/main.rs" -o "$work/rust_client"
"$work/rust_client"
echo "Rust client tests passed."

# 2. Go client test
cat > "$work/go.mod" <<'MOD'
module resulthelpers
go 1.21
MOD

cat > "$work/result_helpers_test.go" <<'GO'
package bean

import "testing"

func TestResultHelpers(t *testing.T) {
	if CmpInts(1, 2) != (Less{}) {
		t.Fatal("cmp_ints(1, 2) should be Less")
	}
	if CmpThen(Greater{}, Less{}) != (Less{}) {
		t.Fatal("cmp_then should short-circuit on non-equal")
	}
	if PollUnwrapOr[int64](99, Pending[int64]{}) != 99 {
		t.Fatal("poll_unwrap_or on pending")
	}

	p := PairOf[int64, bool]{First: 10, Second: true}
	if PairFirst[int64, bool](p) != 10 || !PairSecond[int64, bool](p) {
		t.Fatal("pair projections")
	}
	if PairSwap[int64, bool](p) != (PairOf[bool, int64]{First: true, Second: 10}) {
		t.Fatal("pair swap")
	}

	// Real runtime short-circuit check
	calls := 0
	bump := func(x int64) int64 {
		calls++
		return x + 1
	}
	if MaybeMap[int64, int64](bump, None[int64]{}) != (None[int64]{}) {
		t.Fatal("maybe_map on none")
	}
	if ResultMap[int64, int64, int64](bump, Err[int64, int64]{Error: 404}) != (Err[int64, int64]{Error: 404}) {
		t.Fatal("result_map on err")
	}
	if EitherMapRight[int64, int64, int64](bump, Left[int64, int64]{Value: 7}) != (Left[int64, int64]{Value: 7}) {
		t.Fatal("either_map_right on left")
	}
	if StateMap[int64, int64, int64, int64](bump, StepErr[int64, int64, int64]{Error: 9, State: 5}) != (StepErr[int64, int64, int64]{Error: 9, State: 5}) {
		t.Fatal("state_map on step_err")
	}
	if calls != 0 {
		t.Fatalf("short-circuit invoked callback %d times", calls)
	}

	// Precondition wrapper on checked_divide
	if q, ok := TryCheckedDivide(20, 4); !ok || q != 5 {
		t.Fatal("TryCheckedDivide(20, 4)")
	}
	if _, ok := TryCheckedDivide(20, 0); ok {
		t.Fatal("TryCheckedDivide(20, 0) must reject zero divisor")
	}

	// Order quote pipeline
	if QuoteOrder(Some[int64]{Value: 25}, 3, 100) != (Ok[int64, OrderError]{Value: 75}) {
		t.Fatal("quote_order valid")
	}
	if QuoteOrder(None[int64]{}, 3, 100) != (Err[int64, OrderError]{Error: MissingPrice{}}) {
		t.Fatal("quote_order none")
	}
	if QuoteWithCap(Some[int64]{Value: 40}, 3, 100) != (Ok[int64, OrderError]{Value: 100}) {
		t.Fatal("quote_with_cap")
	}
	if SplitQuote(Some[int64]{Value: 30}, 2, 100, 0) != (Err[int64, OrderError]{Error: DivisionByZero{}}) {
		t.Fatal("split_quote zero")
	}
	if CombineQuotes(Err[int64, OrderError]{Error: MissingPrice{}}, Err[int64, OrderError]{Error: OverLimit{}}) != (Err[Pair[int64, int64], OrderError]{Error: MissingPrice{}}) {
		t.Fatal("combine_quotes first error wins")
	}

	// B17 / L40 stateful monad & batch loop
	if RunTwoCharges(10, 4, 5) != (StepOk[int64, int64, OrderError]{Value: 9, State: 1}) {
		t.Fatal("run_two_charges success")
	}
	if RunTwoCharges(10, 4, -8) != (StepErr[int64, int64, OrderError]{Error: NonPositiveAmount{}, State: 6}) {
        t.Fatal("second payment must be positive")
    }
    if RunTwoCharges(10, 4, 8) != (StepErr[int64, int64, OrderError]{Error: InsufficientBudget{}, State: 6}) {
		t.Fatal("run_two_charges preserves first debit on second failure")
	}
	if RunTwoChargesOrKeepBudget(10, 4, 8) != (StepOk[int64, int64, OrderError]{Value: 0, State: 6}) {
		t.Fatal("run_two_charges_or_keep_budget recovery")
	}

	batch := NextItem{Amount: 4, Rest: NextItem{Amount: 0, Rest: NextItem{Amount: 20, Rest: EmptyBatch{}}}}
	got := ProcessBatch(batch, StepOk[int64, int64, OrderError]{Value: 0, State: 10})
	want := StepErr[int64, int64, OrderError]{Error: NonPositiveAmount{}, State: 6}
	if got != want {
		t.Fatalf("process_batch got %#v want %#v", got, want)
	}
}
GO
(cd "$work" && go test -v ./result_helpers.go ./result_helpers_test.go)
echo "Go client tests passed."

# 3. TypeScript / Node client test (strict tsc mandatory, no @types/node)
cat > "$work/client.ts" <<'TS'
import * as rh from "./result_helpers";

function checkEq(actual: unknown, expected: unknown, label: string): void {
  const a = JSON.stringify(actual);
  const b = JSON.stringify(expected);
  if (a !== b) {
    throw new Error(`${label}: got ${a}, want ${b}`);
  }
}

// Core B18 constructors & helpers
checkEq(rh.cmp_ints(1, 2), rh.less(), "cmp_ints");
checkEq(rh.cmp_flip(rh.less()), rh.greater(), "cmp_flip");
checkEq(rh.cmp_then(rh.greater(), rh.less()), rh.less(), "cmp_then");
checkEq(rh.poll_map((x: number) => x + 1, rh.ready(4)), rh.ready(5), "poll_map");
checkEq(rh.poll_unwrap_or(99, rh.pending<number>()), 99, "poll_unwrap_or");

// Pair helpers
const p = rh.pair_of(10, true);
checkEq(rh.pair_first(p), 10, "pair_first");
checkEq(rh.pair_second(p), true, "pair_second");
checkEq(rh.pair_swap(p), rh.pair_of(true, 10), "pair_swap");

// Real runtime short-circuit check
let calls = 0;
const bump = (x: number): number => {
  calls += 1;
  return x + 1;
};
checkEq(rh.maybe_map(bump, rh.none<number>()), rh.none(), "maybe_map none");
checkEq(rh.result_map(bump, rh.err<number, number>(404)), rh.err(404), "result_map err");
checkEq(rh.either_map_right(bump, rh.left<number, number>(7)), rh.left(7), "either_map_right left");
checkEq(rh.state_map(bump, rh.step_err<number, number, number>(9, 5)), rh.step_err(9, 5), "state_map step_err");
checkEq(calls, 0, "short-circuit must not invoke callback");

// Precondition wrapper on checked_divide
checkEq(rh.try_checked_divide(20, 4), 5, "try_checked_divide valid");
checkEq(rh.try_checked_divide(20, 0), undefined, "try_checked_divide zero");

// Order quote pipeline
checkEq(rh.quote_order(rh.some(25), 3, 100), rh.ok(75), "quote_order valid");
checkEq(rh.quote_order(rh.none(), 3, 100), rh.err(rh.missing_price()), "quote_order none");
checkEq(rh.quote_with_cap(rh.some(40), 3, 100), rh.ok(100), "quote_with_cap");
checkEq(rh.split_quote(rh.some(30), 2, 100, 0), rh.err(rh.division_by_zero()), "split_quote zero");
checkEq(
  rh.combine_quotes(rh.err(rh.missing_price()), rh.err(rh.over_limit())),
  rh.err(rh.missing_price()),
  "combine_quotes first error wins",
);
checkEq(rh.route_choice(rh.right(15)), rh.ok(30), "route_choice right");
checkEq(rh.route_choice(rh.left(rh.over_limit())), rh.err(rh.over_limit()), "route_choice left");

// B17 / L40 stateful monad & batch loop
checkEq(rh.run_two_charges(10, 4, 5), rh.step_ok(9, 1), "run_two_charges ok");
checkEq(rh.run_two_charges(10, 4, -8), rh.step_err(rh.non_positive_amount(), 6), "negative second charge");
checkEq(rh.run_two_charges(10, 4, 8), rh.step_err(rh.insufficient_budget(), 6), "run_two_charges fail2");
checkEq(rh.run_two_charges_or_keep_budget(10, 4, 8), rh.step_ok(0, 6), "run_two_charges recover");

const batch = rh.next_item(4, rh.next_item(0, rh.next_item(20, rh.empty_batch())));
checkEq(
  rh.process_batch(batch, rh.step_ok(0, 10)),
  rh.step_err(rh.non_positive_amount(), 6),
  "process_batch preserves state and error order",
);
checkEq(rh.poll_price_status(rh.ready(5), 10), rh.ready(rh.less()), "poll_price_status ready");
checkEq(rh.poll_price_status(rh.pending(), 10), rh.pending(), "poll_price_status pending");
TS

tsc --strict --noUncheckedIndexedAccess --exactOptionalPropertyTypes \
  --target es2022 --module commonjs --outDir "$work/js" "$work/client.ts"
node "$work/js/client.js"
echo "TypeScript strict tsc + Node client tests passed."
