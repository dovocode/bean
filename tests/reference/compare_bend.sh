#!/usr/bin/env bash
# Optional B06, B12, B15, B23, B37, B44 comparison against the pinned Bend 2 distribution.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
kernel=${BENDTT_LEAN:-$(dirname "$(realpath "$(command -v bend)")")/../bend2/bendtt.lean}
cp "$kernel" "$work/BendTT.lean"
# Match the kernel in the reviewed Bend inventory before running its code.
if [[ $(git hash-object "$work/BendTT.lean") != 0d09917090253086151ccfc849864ec35ddc37ad ]]; then
  echo 'Set BENDTT_LEAN to bend2/bendtt.lean from Bend 2.0.40.' >&2
  exit 1
fi
cargo build --offline --locked --quiet
bean=$(realpath "${CARGO_TARGET_DIR:-target}/debug/bean")
cp tests/reference/{AddZero,Tickets,Depth}.bend examples/{typed_proofs,tickets}.bean "$work"
prices=$(realpath examples/array_prices.bean)
cd "$work"
reject() {
  local error=$1
  shift
  if "$@" >log 2>&1; then
    echo "Expected rejection from $*" >&2
    exit 1
  fi
  grep -Fq "$error" log || { cat log >&2; exit 1; }
}

# Build the original kernel including its proofs, then reuse it for each case.
lean -o BendTT.olean BendTT.lean
echo 'import BendTT' > Check.lean
kernel_check() {
  LEAN_PATH=. lean --run Check.lean "$1"
}
bend AddZero.bend --verdict | grep -Fx 'ALL PROOFS CHECK'
bend AddZero.bend -o valid.bendtt
kernel_check valid.bendtt | grep -Fx 'ALL PROOFS CHECK'
mutate() {
  sed "$1" valid.bendtt > changed.bendtt
  reject "$2" kernel_check changed.bendtt
  grep -Fxq "In $3:" log
}
# Change only the rewrite argument, then only the existential witness.
mutate 's/%(add__zero x0)/%(add__zero (.Zero, ()))/' 'observed:' add__zero
mutate '/^same__total :/{n;s/(x0, ((add__zero/((.Zero, ()), ((add__zero/;}' 'observed:' same__total
# A value used twice cannot become single-use or erased.
for quantity in '' '-'; do
  mutate "/^same__total :/,+1s/+x0/${quantity}x0/g" 'affine live code' same__total
done
echo 'absurd : ∀x0 : <> -> <> = λx0 => x0' > empty.bendtt
kernel_check empty.bendtt | grep -Fx 'ALL PROOFS CHECK'
echo 'absurd : ∀-x0 : <> -> <> = λ-x0 => x0' > erased.bendtt
reject 'affine live code' kernel_check erased.bendtt
sed 's/^def add_zero/@unsafe def add_zero/' AddZero.bend >Unsafe.bend
reject 'defs that depend on @unsafe: add_zero, same_total, split' bend Unsafe.bend --verdict

# Bean replays its own saved steps against the original claims.
"$bean" emit bean typed_proofs.bean --offline > saved.bean
"$bean" replay typed_proofs.bean saved.bean --offline
sed 's/rewrite backwards same/rewrite same/' saved.bean > changed.bean
reject 'no matching term to rewrite' "$bean" replay typed_proofs.bean changed.bean --offline
sed 's/use Paired.two 2/use Paired.two 3/' saved.bean > changed.bean
reject 'type mismatch' "$bean" replay typed_proofs.bean changed.bean --offline

# Compare the same ticket in the interpreter and compiled targets.
"$bean" run tickets.bean 'use_once(sealed(fresh(7)))' | grep -E '^7 : Int( |$)'
"$bean" emit typescript tickets.bean > app.ts
tsc --strict --module es2022 --target es2022 app.ts
mv app.js app.mjs
for target in native app.c tickets.js tickets.mjs; do
  bend Tickets.bend -o "$target"
done
"${CC:-clang}" -O2 app.c -pthread -lm -o compiled
test "$(./native)" = 7
test "$(./compiled)" = 7
test "$(node tickets.js)" = 7
node --input-type=module <<'JS'
import assert from "node:assert/strict";
import bend from "./tickets.mjs";
import { fresh, sealed, use_once } from "./app.mjs";
assert.equal(bend.main(), 7);
for (const id of [0, 7, 42]) {
  const result = bend.use_once({$: "Sealed", ticket: {$: "Fresh", id}});
  assert.equal(result, id);
  assert.equal(use_once(sealed(fresh(id))), result);
}
JS
echo "BendTT rejection checks and compiled ticket comparisons passed."

# In a depth-two array, writing index 4 and reading index 8 both select
# cell zero. Encode the returned old and new prices in one number.
expression='100 * pair_second(exchange_price(4)) + array_get_wrapped(pair_first(exchange_price(4)), 8)'
result=$("$bean" run "$prices" "$expression")
test "${result%% *}" = 517
bend Depth.bend --verdict | grep -Fx 'ALL PROOFS CHECK'
test "$(bend Depth.bend)" = "${result%% *}"
bend Depth.bend -o depth
bend Depth.bend -o depth.js
test "$(./depth)" = "${result%% *}"
test "$(node depth.js)" = "${result%% *}"
echo "Bend and Bean agreed on wrapped exchange and read."
