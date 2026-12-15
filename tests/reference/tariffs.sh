#!/usr/bin/env bash
# Requires the reference Lean, Rocq and OCaml tools, plus a built Bean CLI.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
bean=$(realpath "${CARGO_TARGET_DIR:-target}/debug/bean")
cp tests/reference/tariffs/* examples/tariffs.bean "$work"
cd "$work"
reject() {
  local error=$1
  shift
  if "$@" >log 2>&1; then echo "Unexpected acceptance by $*" >&2; exit 1; fi
  grep -Fiq "$error" log || { cat log >&2; exit 1; }
}
test "$("$bean" run tariffs.bean 'with_fee(group(single(5),single(7)),2)' | cut -d' ' -f1)" = 14
test "$("$bean" run tariffs.bean 'with_fee(group(single(5),single(7)),3)' | cut -d' ' -f1)" = 15
"$bean" verdict tariffs.bean

lean Lint.lean >warnings
grep -q "Lint.lean:2:27: warning:" warnings
grep -q "Lint.lean:7:25: warning:" warnings
test "$(grep -c '^Lint.lean:.*: warning:' warnings)" = 2
lake build client
test "$(.lake/build/bin/client)" = 14
lean -o Tariffs.olean -c Tariffs.c Tariffs.lean
LEAN_PATH=. lean -c Main.c Main.lean
leanc Main.c Tariffs.c -o commandline
test "$(./commandline)" = 14
sed 's/(h : ∀ a, f a = a + 2)//' Tariffs.lean >Wrong.lean
reject 'grind` failed' lean Wrong.lean
sed 's/lookup tail i/if (lookup tail i).isSome then none else some 0/' Tariffs.lean >Wrong.lean
reject 'monotone' lean Wrong.lean
echo 'inductive Bad where | f (x : Nat → Nat) deriving Lean.ToJson' >>Tariffs.lean
reject 'ToJson' lean Tariffs.lean

coqdep Tariffs.v Import.v >deps
grep -Eq '^Import.vo .*Tariffs.vo' deps
rocq compile -time Tariffs.v >profile
grep -qi 'reflexivity' profile
rocq compile Import.v | grep -F 'Closed under the global context'
coqdoc --html --no-index Tariffs.v
grep -Fq 'two local fee schedules' Tariffs.html
sed '/Hypothesis price_only/d' Tariffs.v >Wrong.v
reject 'price_only was not found' rocq compile Wrong.v
grep -Fxq 'val same : __' quotes.mli
ocamlc -c quotes.mli
ocamlc -c quotes.ml
ocamlc -o client.byte quotes.cmo Consumer.ml
test "$(ocamlrun ./client.byte)" = 14

# Compile the extracted quote into a separate witness helper. Drop the
# runtime for replay. A stale answer must fail on a new goal.
ocamlc -o helper.byte quotes.cmo Helper.ml
runtime=$(realpath "$(command -v ocamlrun)")
for price in 7 28; do
  cat >claim.bean <<BEAN
theory Shipment
  law charge
    then there is amount: Nat, amount is $price + 2
    ask quote
BEAN
  if [[ -e saved.bean ]]; then
    reject "does not match" "$bean" replay claim.bean saved.bean
  fi
  env PATH="" "$bean" emit bean claim.bean --plugin "quote=$work/helper.byte" --plugin-host "quote=$runtime" >saved.bean
  grep -Fq "choose $((price+2))" saved.bean
  env PATH="" "$bean" replay claim.bean saved.bean
done
echo 'Checked the parcel prices in Bean, Lean (Lake and leanc), and Rocq extraction (OCaml).'

# A Lean macro runs when building this library. The exported scalar function
# can then answer new Bean requests without launching the Lean compiler.
lean -c Quote.c Quote.lean
echo "{ global: bean_quote; local: *; };" >exports.map
leanc -shared -DLEAN_EXPORTING -fPIC -ffunction-sections -fdata-sections -Wl,--version-script=exports.map,--gc-sections Quote.c -o quote.so
for cost in 5 17; do
  cat >fee.bean <<BEAN
theory Delivery
  function charge
    takes cost: Nat
    returns Nat
    cost + 2
  law receipt
    then there is amount: Nat, amount is charge $cost
    ask delivery
BEAN
  env PATH="" "$bean" emit bean fee.bean --plugin "delivery=$work/quote.so" \
    --plugin-entry 'delivery=bean_quote(u32):u32' >quote.bean
  grep -Fq "choose $((cost+2))" quote.bean
  env PATH="" "$bean" replay fee.bean quote.bean
done

# Interrupt the first build after its dependency exists and before the
# consumer can be compiled. No timing assumption about the scheduler.
rocq makefile Tariffs.v Import.v Actions.v -o Makefile
make clean
cat >stop <<'STOP'
if [[ $1 == compile && ${!#} == Import.v ]]; then
  test -s Tariffs.vo || exit 1
  echo 'interrupted before Import.v' >&2
  kill -INT "$$"
  exit 130
fi
exec rocq "$@"
STOP
reject 'interrupted before Import.v' make -j2 'ROCQ=bash stop'
test ! -e Import.vo
make -j2
test -s Import.vo
test -s Actions.vo
make -j2 >incremental
if grep -q '^ROCQ compile' incremental; then exit 1; fi
make clean
make -j2 >rebuilt
grep -q 'ROCQ compile Import.v' rebuilt
grep -q 'Closed under the global context' rebuilt
