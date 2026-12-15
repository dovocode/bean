#!/usr/bin/env bash
# Check the same edits on a three-element array, then through a nested array.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cargo build --quiet --locked --offline
bean="${CARGO_TARGET_DIR:-target}/debug/bean"
source_file=examples/array_prices.bean
"$bean" verdict "$source_file" | grep -F 'mapping_keeps_length'
for pair in 'adjust(-1)=10' 'adjust(0)=10' 'adjust(2)=14' 'adjust(3)=10' \
   'array_length(array_at_depth(2, 0))=4' 'array_length(array_fill(3, 0))=3' \
   'array_get(array_put(prices(), 3, 77), 3)=5' 'array_get(array_swap(prices(), 0, 3), 0)=7' \
   'price_at(5)=11' 'price_at(6)=12' 'price_at(9)=11' 'price_at(4294967295)=13' \
   'price_at(-4)=10' 'array_get_wrapped(array_fill(0,42),123)=42' \
   'pair_second(exchange_price(4))=5' 'array_get_wrapped(pair_first(exchange_price(4)),8)=17' \
   'change_one_price(1, 0)=17' 'change_one_price(0, 0)=7' 'change_one_price(1, 1)=5'; do
  result=$("$bean" run "$source_file" "${pair%=*}")
  [[ $result == "${pair#*=} : Int "* ]] || { echo "$pair got $result"; exit 1; }
done
sed 's/else index % size/else index/' lib/array.bean > "$work/array.bean"
cp lib/pair.bean "$work"
sed 's|../lib/array.bean|array.bean|' "$source_file" > "$work/prices.bean"
if "$bean" verdict "$work/prices.bean" >"$work/out" 2>&1; then
  echo "Missing index wrap went undetected" >&2
  exit 1
fi
grep -q 'fifth_price' "$work/out"
"$bean" emit rust "$source_file" > "$work/app.rs"
"$bean" emit go "$source_file" > "$work/app.go"
"$bean" emit typescript "$source_file" > "$work/app.ts"
cd "$work"
cat > main.rs <<'RUST'
mod app;
use app::*;
fn main() {
    assert_eq!([-1,0,1,2,3].map(adjust), [10,10,10,14,10]);
    assert_eq!(array_length(array_at_depth(2,0)), 4);
    assert_eq!([5,6,9,4294967295].map(price_at), [11,12,11,13]);
    let result = exchange_price(4);
    assert_eq!(pair_second(result.clone()),5);
    assert_eq!(array_get_wrapped(pair_first(result),8),17);
    let old = prices();
    let new = array_put(old.clone(),0,11);
    assert_eq!((array_get(old,0),array_get(new,0)),(7,11));
    assert_eq!((change_one_price(1,0),change_one_price(0,0),change_one_price(1,1)),(17,7,5));
}
RUST
rustc --edition 2021 main.rs
./main
cat > app_test.go <<'GO'
package bean
import "testing"
func TestPrices(t *testing.T) {
    for index, price := range []int64{10,10,10,14,10} {
        if Adjust(int64(index-1)) != price { t.Fatal(index-1) }
    }
    if ArrayLength(ArrayAtDepth(2,int64(0))) != 4 { t.Fatal("depth") }
    if PriceAt(5)!=11 || PriceAt(6)!=12 || PriceAt(9)!=11 || PriceAt(4294967295)!=13 { t.Fatal("wrap") }
    result := ExchangePrice(4)
    if PairSecond(result)!=5 || ArrayGetWrapped(PairFirst(result),8)!=17 { t.Fatal("exchange") }
    old := Prices()
    updated := ArrayPut(old,0,11)
    if ArrayGet(old,0)!=7 || ArrayGet(updated,0)!=11 { t.Fatal("sharing") }
    if ChangeOnePrice(1,0)!=17 || ChangeOnePrice(0,0)!=7 || ChangeOnePrice(1,1)!=5 { t.Fatal("nested update") }
}
GO
go test app.go app_test.go
tsc --strict --module commonjs --target es2022 app.ts
node <<'JS'
const a = require("./app.js");
const assert = require("node:assert/strict");
assert.deepEqual([-1,0,1,2,3].map(a.adjust), [10,10,10,14,10]);
assert.equal(a.array_length(a.array_at_depth(2,0)),4);
assert.deepEqual([5,6,9,4294967295].map(a.price_at), [11,12,11,13]);
const result = a.exchange_price(4);
assert.equal(a.pair_second(result),5);
assert.equal(a.array_get_wrapped(a.pair_first(result),8),17);
const old = a.prices();
const updated = a.array_put(old,0,11);
assert.deepEqual([a.array_get(old,0),a.array_get(updated,0)], [7,11]);
assert.deepEqual([a.change_one_price(1,0),a.change_one_price(0,0),a.change_one_price(1,1)], [17,7,5]);
JS
echo "Array defaults, updates and sharing agreed in Bean, Rust, Go and TypeScript."
