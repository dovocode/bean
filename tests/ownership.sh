#!/usr/bin/env bash
# G06, G08–G10. Test moves from outside the generated module.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cargo build --quiet --locked --offline
bean="${CARGO_TARGET_DIR:-target}/debug/bean"
mkdir "$work/tickets"
"$bean" emit go examples/tickets.bean > "$work/tickets/app.go"
"$bean" emit rust examples/tickets.bean > "$work/app.rs"
"$bean" emit typescript examples/tickets.bean > "$work/app.ts"
cd "$work"
cat > main.rs <<'RS'
use tickets::{fresh, sealed, use_once};
fn main() {
    let order = sealed(fresh(7));
    assert_eq!(use_once(order), 7);
}
RS
sed '/assert_eq!/p' main.rs > twice.rs
for mode in 0 3; do
    rustc --edition 2021 --crate-name tickets --crate-type lib -Copt-level=$mode app.rs
    rustc --edition 2021 --extern tickets=libtickets.rlib -Copt-level=$mode main.rs
    ./main
    if rustc --edition 2021 --extern tickets=libtickets.rlib twice.rs 2>log; then exit 1; fi
    grep -q 'use of moved value' log
done

cat > go.mod <<'GO'
module example.org/orders
go 1.21
GO
cat > orders_test.go <<'GO'
package orders_test
import (
    "testing"
    app "example.org/orders/tickets"
)
func consume(order app.Envelope) (out any) {
    defer func(){ if e := recover(); e != nil { out = e } }()
    return app.UseOnce(order)
}
func TestCopiedEnvelope(t *testing.T) {
    order := app.NewSealed(app.NewFresh(7))
    copy := order.(app.Sealed)
    start := make(chan struct{})
    results := make(chan any, 2)
    for _, alias := range []app.Envelope{order, copy} {
        go func(item app.Envelope){ <-start; results <- consume(item) }(alias)
    }
    close(start)
    a, b := <-results, <-results
    if a != int64(7) { a, b = b, a }
    if a != int64(7) || b != "single-use value already consumed" { t.Fatalf("got %v and %v", a, b) }
    if consume(app.Sealed{Ticket: app.NewFresh(7)}) == int64(7) { t.Fatal("accepted a forged envelope") }
    if consume(nil) == int64(7) { t.Fatal("accepted a nil envelope") }
}
func TestMoveIntoContainer(t *testing.T) {
    ticket := app.NewFresh(12)
    order := app.NewSealed(ticket)
    if consume(order) != int64(12) { t.Fatal("first redemption failed") }
    defer func(){ if recover() != "single-use value already consumed" { t.Fatal("reused ticket") } }()
    app.NewSealed(ticket)
}
GO
go test -race -count=8 ./...

cat > client.ts <<'TS'
import { fresh, sealed, use_once } from "./app";
const ticket = fresh(7);
const order = sealed(ticket);
if (use_once(order) !== 7) throw new Error("first redemption failed");
TS
tsc --strict --module commonjs --target es2022 --declaration client.ts
node client.js
node <<'JS'
const assert = require("node:assert/strict");
const { fresh, sealed, use_once } = require("./app.js");
const ticket = fresh(42);
const envelope = sealed(ticket);
assert.throws(() => sealed(ticket), /single-use/);
assert.throws(() => use_once({...envelope}), /single-use/);
assert.throws(() => use_once({tag:"sealed", ticket:fresh(42)}), /single-use/);
assert.throws(() => use_once(fresh(42)), /single-use/);
assert.equal(use_once(envelope), 42);
assert.throws(() => use_once(envelope), /single-use/);
JS
