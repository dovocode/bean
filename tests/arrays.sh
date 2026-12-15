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
   'change_one_price(1, 0)=17' 'change_one_price(0, 0)=7' 'change_one_price(1, 1)=5'; do
  result=$("$bean" run "$source_file" "${pair%=*}")
  [[ $result == "${pair#*=} : Int "* ]] || { echo "$pair got $result"; exit 1; }
done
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
const old = a.prices();
const updated = a.array_put(old,0,11);
assert.deepEqual([a.array_get(old,0),a.array_get(updated,0)], [7,11]);
assert.deepEqual([a.change_one_price(1,0),a.change_one_price(0,0),a.change_one_price(1,1)], [17,7,5]);
JS
echo "Array defaults, updates and sharing agreed in Bean, Rust, Go and TypeScript."
