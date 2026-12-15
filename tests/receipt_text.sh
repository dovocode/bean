#!/usr/bin/env bash
# Keep the accent as two code points and compare the newline after the empty message.
set -euo pipefail
cargo build --offline --locked --quiet
bean="${CARGO_TARGET_DIR:-target}/debug/bean"
source=examples/receipt_text.bean
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cat > "$work/expected" <<'TEXT'
Order #7 🫘
Café "to go" \ %s: 42

TEXT
"$bean" run "$source" 'receipt(42)' | sed '$d' > "$work/native"
"$bean" emit rust "$source" > "$work/receipt.rs"
"$bean" emit go "$source" | sed 's/^package bean$/package main/' > "$work/receipt.go"
"$bean" emit typescript "$source" > "$work/receipt.ts"
cd "$work"
echo 'fn main() { receipt(42); }' >> receipt.rs
echo 'func main() { Receipt(42) }' >> receipt.go
echo 'receipt(42)' >> receipt.ts
rustc --edition 2021 receipt.rs
./receipt > rust-output
go run receipt.go > go-output
tsc --strict --target es2022 --module commonjs receipt.ts
node receipt.js > ts-output
for output in native rust-output go-output ts-output; do
  cmp expected "$output"
done
