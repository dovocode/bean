#!/usr/bin/env bash
# G03, G05. An invalid input must fail before an effect, even on a direct call.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cargo build --quiet --locked --offline
bean="${CARGO_TARGET_DIR:-target}/debug/bean"
cp examples/signed_division.bean "$work/numbers.bean"
cat >> "$work/numbers.bean" <<'BEAN'

  type Positive = Int where it > 0
  io fn report(amount: Positive) -> Int
    print "charged"
    amount
  fn add(a: Int, b: Int) -> Int
    a + b
  fn subtract(a: Int, b: Int) -> Int
    a - b
  fn multiply(a: Int, b: Int) -> Int
    a * b
  fn negate(a: Int) -> Int
    -a
  fn intermediate(a: Int) -> Int
    (a + 1) - 1
BEAN
for expr in 'report(0)' 'intermediate(9223372036854775807)' 'multiply(4611686018427387904, 2)'; do
  if "$bean" run "$work/numbers.bean" "$expr" >"$work/out" 2>"$work/error"; then exit 1; fi
  test ! -s "$work/out"
  grep -Eq 'must satisfy Positive|integer overflow' "$work/error"
done
"$bean" emit rust "$work/numbers.bean" > "$work/app.rs"
"$bean" emit go "$work/numbers.bean" > "$work/app.go"
"$bean" emit typescript "$work/numbers.bean" > "$work/app.ts"
cd "$work"
cat > main.rs <<'RS'
mod app;
use app::*;
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    assert_eq!(try_report(0), None);
    assert_eq!(try_quotient(1, 0), None);
    assert_eq!(quotient(-7, 3), -2);
    assert_eq!(remainder(-7, 3), -1);
    assert_eq!(multiply(1<<32, 1<<21), 1<<53);
    assert_eq!(subtract(i64::MAX, 1), i64::MAX-1);
    let invalid: [fn() -> i64; 9] = [
        || report(0), || add(i64::MAX, 1), || subtract(i64::MIN, 1),
        || multiply(-1, i64::MIN), || multiply(i64::MIN, -1), || negate(i64::MIN),
        || quotient(i64::MIN, -1), || remainder(i64::MIN, -1), || intermediate(i64::MAX)
    ];
    for f in invalid { assert!(std::panic::catch_unwind(f).is_err()); }
}
RS
for opt in 0 3; do
  rustc --edition 2021 -Copt-level=$opt main.rs
  ./main >out
  test ! -s out
done
cat > app_test.go <<'GO'
package bean
import ("math"; "testing")
func TestNumbers(t *testing.T) {
    if _, ok := TryReport(0); ok { t.Fatal("accepted zero") }
    if _, ok := TryQuotient(1, 0); ok { t.Fatal("accepted division by zero") }
    if Quotient(-7, 3) != -2 || Remainder(-7, 3) != -1 { t.Fatal("wrong rounding") }
    if Multiply(1<<32, 1<<21) != 1<<53 || Subtract(math.MaxInt64,1) != math.MaxInt64-1 { t.Fatal("wrong result") }
    for i, f := range []func() int64{
        func() int64 { return Report(0) },
        func() int64 { return Add(math.MaxInt64, 1) },
        func() int64 { return Subtract(math.MinInt64, 1) },
        func() int64 { return Multiply(-1, math.MinInt64) },
        func() int64 { return Multiply(math.MinInt64, -1) },
        func() int64 { return Negate(math.MinInt64) },
        func() int64 { return Quotient(math.MinInt64,-1) },
        func() int64 { return Remainder(math.MinInt64,-1) },
        func() int64 { return Intermediate(math.MaxInt64) },
    } {
        func() {
            defer func(){ if recover() == nil { t.Fatalf("accepted invalid operation %d", i) } }()
            f()
        }()
    }
}
GO
go test -v app.go app_test.go >out || { cat out; exit 1; }
if grep -q charged out; then exit 1; fi
tsc --strict --module commonjs --target es2022 app.ts
node >out <<'JS'
const a = require("./app.js");
const assert = require("node:assert/strict");
assert.equal(a.try_report(0), undefined);
assert.equal(a.try_quotient(1,0), undefined);
assert.equal(a.quotient(-7,3), -2);
assert.equal(a.remainder(-7,3), -1);
assert.equal(a.remainder(-6,3), 0);
assert.equal(a.multiply(2**31,2**20), 2**51);
assert.equal(a.subtract(2**53-1,1), 2**53-2);
for (const n of [1.5, 2**53, -(2**53), 2**63, 2**80, Infinity, NaN, "1"]) {
  assert.equal(a.check_positive(n), undefined);
  assert.throws(() => a.multiply(n,0), RangeError);
}
assert.throws(() => a.report(0), RangeError);
assert.throws(() => a.intermediate(Number.MAX_SAFE_INTEGER), RangeError);
assert.throws(() => a.multiply(2**32, 2**21), RangeError);
JS
test ! -s out
echo 'Signed arithmetic, overflow, and input contracts passed on all three targets.'
