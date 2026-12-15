#!/usr/bin/env bash
# Optional integration test. Run from the checkout with Z3 and cvc5 on PATH.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cargo build --quiet --offline
bean="${CARGO_TARGET_DIR:-target}/debug/bean"
garden=examples/plugins/garden_layout.bean
sed 's/391/392/g' "$garden" >"$work/impossible.bean"
players=examples/plugins/tournament.bean
env PATH="" "$bean" emit bean "$players" --offline >"$work/native.bean"
grep -Fq 'choose 42' "$work/native.bean"

for solver in z3 cvc5; do
  path=$(command -v "$solver")
  options=(--plugin "layout=$path" --plugin-protocol "layout=$solver")
  env PATH="" "$bean" emit bean "$garden" "${options[@]}" >"$work/$solver.bean"
  grep -Fq 'choose 17' "$work/$solver.bean"
  grep -Fq 'choose 23' "$work/$solver.bean"
  env PATH="" "$bean" replay "$garden" "$work/$solver.bean"
  if env PATH="" "$bean" emit bean "$work/impossible.bean" "${options[@]}" >"$work/out" 2>"$work/error"; then
    echo "$solver accepted the impossible area" >&2
    exit 1
  fi
  test ! -s "$work/out"
  grep -q 'no natural number' "$work/error"

  env PATH="" "$bean" emit bean "$players" "${options[@]}" >"$work/players-proof.bean"
  grep -Fq 'choose 42' "$work/players-proof.bean"
  env PATH="" "$bean" replay "$players" "$work/players-proof.bean"
  env PATH="" "$bean" emit helper "$players" "${options[@]}" >"$work/helper.bean"
  env PATH="" "$bean" verdict "$players" --offline --plugin "layout=$work/helper.bean"
  echo "$solver supplied checked witnesses and the saved proofs passed offline."
done
cmp "$work/z3.bean" "$work/cvc5.bean"
