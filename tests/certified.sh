#!/usr/bin/env bash
# Run from the checkout with Lean 4 on PATH.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cargo build --quiet
bean="${CARGO_TARGET_DIR:-target}/debug/bean"

reject() {
  local expected=$1
  shift
  if "$@" > "$work/log" 2>&1; then
    echo "Expected failure: $*" >&2
    exit 1
  fi
  grep -Fq "$expected" "$work/log" || { cat "$work/log" >&2; exit 1; }
}

# Bean emits source. The optional cross-check audits every exported law.
check_lean() {
  lean -DwarningAsError=true "$1" > "$work/raw" || { cat "$work/raw" >&2; exit 1; }
  # Lean wraps long axiom lists at commas. Keep every axiom in the audit.
  awk '/,$/ {printf "%s", $0; next} {print}' "$work/raw" > "$work/report"
  local expected
  expected=$(grep -c '^#print axioms ' "$1")
  test "$expected" -eq "$(grep -Ec "does not depend on any axioms$|depends on axioms: \[(Classical.choice|propext|Quot.sound)(, (Classical.choice|propext|Quot.sound))*\]$" "$work/report")"
}

"$bean" emit lean examples/plugins/receipt.bean --plugin matching_fact=examples/plugins/matching_fact > "$work/Receipt.lean"
grep -Fq 'exact receipt' "$work/Receipt.lean"
check_lean "$work/Receipt.lean"
"$bean" emit helper examples/plugins/receipt.bean --plugin matching_fact=examples/plugins/MatchingFact.lean \
  --plugin-host matching_fact=lean --host-arg matching_fact=--run > "$work/offline.bean"
env PATH="" "$bean" emit lean examples/plugins/shipping.bean --plugin matching_fact="$work/offline.bean" > "$work/Shipping.lean"
check_lean "$work/Shipping.lean"
env PATH="" "$bean" emit lean examples/plugins/acceptance.bean > "$work/Acceptance.lean"
check_lean "$work/Acceptance.lean"
"$bean" emit bean examples/plugins/receipt.bean --plugin matching_fact=examples/plugins/matching_fact > "$work/receipt.bean"
grep -Fq 'use receipt' "$work/receipt.bean"
env PATH="" "$bean" replay examples/plugins/receipt.bean "$work/receipt.bean"
env PATH="" "$bean" verdict "$work/receipt.bean"
env PATH="" "$bean" emit lean examples/plugins/receipt.bean --plugin matching_fact=examples/plugins/matching_fact.bean > "$work/Native.lean"
check_lean "$work/Native.lean"

"$bean" emit lean examples/solved/cubic_identities.bean > "$work/CubicIdentities.lean"
check_lean "$work/CubicIdentities.lean"
"$bean" emit lean examples/solved/whole_numbers.bean --offline > "$work/WholeNumbers.lean"
check_lean "$work/WholeNumbers.lean"
"$bean" emit lean lib/base.bean > "$work/BeanBase.lean"
test "$(grep -c '^#print axioms ' "$work/BeanBase.lean")" = 82
check_lean "$work/BeanBase.lean"
"$bean" emit lean examples/result_helpers.bean > "$work/ResultHelpers.lean"
test "$(grep -c '^#print axioms ' "$work/ResultHelpers.lean")" = 99
check_lean "$work/ResultHelpers.lean"
"$bean" emit lean examples/signed_division.bean > "$work/SignedDivision.lean"
test "$(grep -c '^#print axioms ' "$work/SignedDivision.lean")" = 10
check_lean "$work/SignedDivision.lean"
"$bean" emit lean examples/array_prices.bean > "$work/ArrayPrices.lean"
check_lean "$work/ArrayPrices.lean"
sed 's/(f_price_at (5 : Int)) = (11 : Int)/(f_price_at (5 : Int)) = (12 : Int)/' "$work/ArrayPrices.lean" > "$work/WrongPrice.lean"
reject '`grind` failed' lean "$work/WrongPrice.lean"
sed 's/Int.tdiv /Int.ediv /' "$work/SignedDivision.lean" > "$work/WrongDivision.lean"
reject '`grind` failed' lean "$work/WrongDivision.lean"
# Include new examples automatically. Replay the saved proofs with no helper on PATH.
theories=0
laws=0
for source in examples/*.bean examples/plugins/*.bean; do
  if ! grep -q '^theory ' "$source"; then continue; fi
  name=$(basename "$source" .bean)
  env PATH="" "$bean" emit bean "$source" --offline > "$work/saved.bean"
  env PATH="" "$bean" replay "$source" "$work/saved.bean" --offline > "$work/replay"
  env PATH="" "$bean" emit lean "$source" --offline > "$work/$name.lean"
  count=$(grep -c '^#print axioms ' "$work/$name.lean")
  grep -q "replayed $count law" "$work/replay" || { cat "$work/replay"; exit 1; }
  check_lean "$work/$name.lean"
  theories=$((theories + 1))
  laws=$((laws + count))
done
echo "Replayed $laws laws from $theories theories offline and checked their Lean exports."
sed 's/second = third/second = first/' "$work/parcel_tracking.lean" > "$work/BrokenParcel.lean"
reject '`grind` failed' lean "$work/BrokenParcel.lean"

theory=examples/typed_proofs.bean
"$bean" verdict "$theory" --show-proof > "$work/proof"
grep -Fq "Bean verified 4 laws" "$work/proof"
grep -Fq '⊢ Paired n' "$work/proof"
for mutation in 's/returns Pack T 1/returns Pack T 2/' 's/then Paired 4/then Paired 3/' 's/n is at least start/n is at most start/'; do
  sed "$mutation" "$theory" > "$work/broken.bean"
  case "$mutation" in
    *start*) reason='arithmetic could not prove' ;;
    *) reason='type mismatch' ;;
  esac
  reject "$reason" "$bean" verdict "$work/broken.bean"
done
sed '/    rewrite backwards same/,$d' "$theory" > "$work/partial.bean"
reject 'unsolved goals' "$bean" verdict "$work/partial.bean"
reject 'proof unfinished' "$bean" interact "$work/partial.bean" < /dev/null
printf '%s\n' 'rewrite backwards same' undo 'use missing' 'rewrite backwards same' 'use proof' |
  "$bean" interact "$work/partial.bean" > "$work/steps"
grep -Fq 'Unknown identifier' "$work/steps"
grep -Fq 'ALL PROOFS CHECK' "$work/steps"
tail -2 "$work/steps" >> "$work/partial.bean"
"$bean" verdict "$work/partial.bean"

pack=examples/first_item.bean
"$bean" verdict "$pack" --show-proof > "$work/pack.log"
grep -Fq 'previous : count T size rest = size' "$work/pack.log"
test "$("$bean" run "$pack" 'first Nat 0 (Pack.add 0 42 Pack.empty)')" = 42
test "$("$bean" run "$pack" 'count Nat 2 (Pack.add 1 8 (Pack.add 0 42 Pack.empty))')" = 2
reject 'type mismatch' "$bean" run "$pack" 'first Nat 0 Pack.empty'
sed '/^    case empty/,$d' "$pack" > "$work/cases.bean"
printf '%s\n' 'case empty' 'by definition' 'case add size item rest previous' 'simplify using count previous' |
  "$bean" interact "$work/cases.bean" > "$work/cases.log"
tail -4 "$work/cases.log" >> "$work/cases.bean"
cmp "$work/cases.bean" "$pack"
sed '/Pack.empty => 0/d' "$pack" > "$work/missing.bean"
reject 'Missing cases' "$bean" verdict "$work/missing.bean"
sed 's/then count T n items is n/then count T n items is n + 1/' "$pack" > "$work/broken.bean"
reject 'could not prove' "$bean" run "$work/broken.bean" 'first Nat 0 (Pack.add 0 42 Pack.empty)'

sed '/^    using pick_side/,$d' examples/tactics.bean > "$work/Choice.bean"
printf 'using pick_side\n' | env PATH="" "$bean" interact "$work/Choice.bean" > "$work/steps"
tail -1 "$work/steps" >> "$work/Choice.bean"
cmp "$work/Choice.bean" examples/tactics.bean

sed '/^    using follow_facts/,$d' examples/proof_search.bean > "$work/Search.bean"
printf '%s\n' search assumption both 'apply any fact' | env PATH="" "$bean" interact "$work/Search.bean" > "$work/steps"
tail -4 "$work/steps" >> "$work/Search.bean"
"$bean" emit lean "$work/Search.bean" > "$work/Search.lean"
check_lean "$work/Search.lean"

sed '/^    suffices enough/,$d' examples/proof_steps.bean > "$work/Goals.bean"
printf '%s\n' 'suffices enough: count + 1 is at most limit' 'clear room' '  both' '  all goals' 'arithmetic' 'arithmetic' |
  "$bean" interact "$work/Goals.bean" > "$work/steps"
tail -6 "$work/steps" >> "$work/Goals.bean"
cmp "$work/Goals.bean" examples/proof_steps.bean

orders=examples/dependent_orders.bean
lookup='remember Nat (fun k: Nat => Fin (k + 1)) (fun k: Nat => Fin.last k) 4'
"$bean" type "$orders" remember | grep -F "(k : Key) × Value k"
"$bean" type "$orders" "fun n: Nat => Fin.last n" | grep -F "(n : Nat) → Fin (n + 1)"
"$bean" type "$orders" "$lookup" | grep -F ' : (k : Nat) × Fin (k + 1)'
"$bean" run "$orders" "$lookup" | grep -F '⟨4, Fin.last 4⟩'
reject 'type mismatch' "$bean" type "$pack" 'first Nat 0 Pack.empty'
sed 's/pack key with lookup key/pack key with key/' "$orders" > "$work/WrongPair.bean"
reject 'Value key' "$bean" verdict "$work/WrongPair.bean"
sed '/^    have positive/,$d' "$orders" > "$work/Partial.bean"
printf '%s\n' 'have positive: limit is at least 1' arithmetic 'choose limit' both 'use room' 'use positive' |
  "$bean" interact "$work/Partial.bean" > "$work/steps"
tail -6 "$work/steps" >> "$work/Partial.bean"
"$bean" verdict "$work/Partial.bean"

stream=examples/infinite_progress.bean
sed 's/is greater than count/is at least count/' "$stream" > "$work/Flat.bean"
reject 'arithmetic could not prove' "$bean" verdict "$work/Flat.bean"
sed 's/choose start + target/choose start/' "$stream" > "$work/Early.bean"
reject 'arithmetic could not prove' "$bean" verdict "$work/Early.bean"

"$bean" prove examples/token_handoff.bean
"$bean" emit lean examples/token_handoff.bean > "$work/Handoff.lean"
check_lean "$work/Handoff.lean"
# Bypass the Rust precheck and give the Lean checker a rule that duplicates the token.
sed 's/\[0, 1\]/[1, 1]/' "$work/Handoff.lean" > "$work/Broken.lean"
reject 'decide' lean "$work/Broken.lean"

jobs=examples/drain_jobs.bean
"$bean" prove "$jobs" --show-proof > "$work/jobs.log"
grep -Fq 'waiting = 2, running = 1, done = 0' "$work/jobs.log"
"$bean" emit lean "$jobs" > "$work/Jobs.lean"
check_lean "$work/Jobs.lean"
cat "$jobs" > "$work/observe.bean"
cat >> "$work/observe.bean" <<'EOF'
  rule heartbeat
    must run eventually
    running becomes running
  rule check a pair
    waiting and running become running and waiting
EOF
"$bean" emit lean "$work/observe.bean" > "$work/Observe.lean"
check_lean "$work/Observe.lean"
# A fair heartbeat alone cannot force a job to finish.
sed 's/^def fair .*/def fair : Population.Rules := [([0], [1]), ([1], [1])] /' "$work/Observe.lean" > "$work/NoExit.lean"
reject 'error:' lean "$work/NoExit.lean"
for mutation in 's/^def weight .*/def weight (_ : Nat) : Nat := 0/' 's/^def fair .*/def fair : Population.Rules := [([0], [1])] /'; do
  sed "$mutation" "$work/Jobs.lean" > "$work/Invalid.lean"
  reject 'error:' lean "$work/Invalid.lean"
done
sed '/^  rule finish$/,$d' "$jobs" > "$work/mixed.bean"
printf '%s\n' '  always at most 0 in done' '  eventually everyone stays running' >> "$work/mixed.bean"
"$bean" verdict "$work/mixed.bean"

for example in booking split_bill batch checkout lists peano stack_compiler expr_optimizer boolean_algebra; do
  "$bean" emit lean "examples/$example.bean" > "$work/Program.lean"
  check_lean "$work/Program.lean"
done
"$bean" emit lean examples/recursion.bean > "$work/Counting.lean"
sed 's/(f_odd _x_previous)/(f_odd _x_n)/' "$work/Counting.lean" > "$work/Mutual.lean"
reject 'failed to infer structural recursion' lean "$work/Mutual.lean"
sed 's/(f_total (_x_n - (1 : Int)))/(f_total _x_n)/' "$work/Counting.lean" > "$work/Measure.lean"
reject 'well-founded recursion' lean "$work/Measure.lean"
"$bean" emit lean tests/reference/Measured.bean > "$work/Measured.lean"
"$bean" emit lean tests/reference/Forward.bean > "$work/Forward.lean"
"$bean" emit lean tests/reference/AddZero.bean > "$work/AddZero.lean"
"$bean" emit lean examples/orders.bean > "$work/Orders.lean"
sed 's/= (f_count _x_orders) := by/= (f_count _x_orders) + 1 := by/' "$work/Orders.lean" > "$work/WrongCount.lean"
reject 'failed' lean "$work/WrongCount.lean"
sed 's/(f_update _x_change _x_rest)/(f_update _x_change _x_orders)/' "$work/Orders.lean" > "$work/Loop.lean"
reject 'fail to show termination' lean "$work/Loop.lean"
"$bean" emit lean tests/reference/Bindings.bean > "$work/Bindings.lean"
"$bean" emit lean examples/callbacks.bean > "$work/Callbacks.lean"
"$bean" emit lean examples/template_fees.bean > "$work/TemplateFees.lean"
sed '/^theorem law_two_fees/{n;s/+ (2 : Int)/+ (3 : Int)/;}' "$work/TemplateFees.lean" > "$work/BadTemplate.lean"
reject 'failed' lean "$work/BadTemplate.lean"
"$bean" emit lean examples/alternating_payments.bean > "$work/Alternating.lean"
sed '/^theorem law_pay_every_second_calls_charge_1/{n;s/> (0 : Int)/> (1 : Int)/;}' "$work/Alternating.lean" > "$work/BadAlternating.lean"
reject 'failed' lean "$work/BadAlternating.lean"
"$bean" emit lean examples/every_third.bean > "$work/Thirds.lean"
sed '/^theorem law_pay_the_third_and_sixth/{n;s/= (18 : Int)/= (19 : Int)/;}' "$work/Thirds.lean" > "$work/BadThirds.lean"
reject 'failed' lean "$work/BadThirds.lean"
sed '/^theorem law_pay_thirds_calls_charge_invoice_1/{n;s/> (0 : Int)/> (1 : Int)/;}' "$work/Thirds.lean" > "$work/BadThirdsGuard.lean"
reject 'failed' lean "$work/BadThirdsGuard.lean"
"$bean" emit lean tests/reference/PaymentRules.bean > "$work/PaymentRules.lean"
sed '/^def f_positive /s/ > / >= /' "$work/PaymentRules.lean" > "$work/BadGuard.lean"
reject 'failed' lean "$work/BadGuard.lean"
"$bean" emit lean tests/reference/FunctionInputs.bean > "$work/FunctionInputs.lean"
check_lean "$work/FunctionInputs.lean"
"$bean" emit lean examples/special_offers.bean > "$work/Offers.lean"
check_lean "$work/Offers.lean"
"$bean" emit lean examples/bundle_prices.bean > "$work/Bundle.lean"
check_lean "$work/Bundle.lean"
sed 's/(12 : Int), (42 : Int)/(12 : Int), (20 : Int)/' "$work/Bundle.lean" > "$work/BadBundle.lean"
reject 'failed' lean "$work/BadBundle.lean"
sed 's/⟨((_x_cost + _x_margin) + (1 : Int)),/⟨(_x_cost + _x_margin),/' "$work/Offers.lean" > "$work/BadOffer.lean"
reject 'failed' lean "$work/BadOffer.lean"
"$bean" emit lean examples/packing_orders.bean > "$work/PackingOrders.lean"
check_lean "$work/PackingOrders.lean"
sed '/refine ⟨/s/1251/1250/' "$work/PackingOrders.lean" > "$work/BadPackingOrders.lean"
reject 'failed' lean "$work/BadPackingOrders.lean"
"$bean" emit lean examples/order_sizes.bean > "$work/OrderSizes.lean"
check_lean "$work/OrderSizes.lean"
sed '/^theorem law_outside_the_range/s/> (1000/≥ (1000/' "$work/OrderSizes.lean" > "$work/BadOrderSizes.lean"
reject 'failed' lean "$work/BadOrderSizes.lean"
"$bean" emit lean examples/order_approval.bean > "$work/Approval.lean"
check_lean "$work/Approval.lean"
sed '/^theorem law_reasons_to_decline/{n;s/_x_approved _x_packs/_x_approved (_x_packs + 1)/;}' "$work/Approval.lean" > "$work/BadApproval.lean"
reject 'failed' lean "$work/BadApproval.lean"
"$bean" emit lean examples/customer_orders.bean > "$work/CustomerOrders.lean"
check_lean "$work/CustomerOrders.lean"
sed '/^theorem law_reasons_to_decline/{n;s/_x_approved _x_customer _x_packs/_x_approved _x_packs _x_customer/;}' "$work/CustomerOrders.lean" > "$work/Swapped.lean"
reject 'failed' lean "$work/Swapped.lean"
"$bean" emit lean examples/order_policies.bean > "$work/OrderPolicies.lean"
check_lean "$work/OrderPolicies.lean"
sed '/refine ⟨/s/(42 : Int)/(43 : Int)/' "$work/OrderPolicies.lean" > "$work/BadPolicy.lean"
reject 'failed' lean "$work/BadPolicy.lean"
"$bean" emit lean examples/shipping_prices.bean > "$work/ShippingPrices.lean"
check_lean "$work/ShippingPrices.lean"
sed '/refine ⟨/s/102/101/' "$work/ShippingPrices.lean" > "$work/BadShippingPrices.lean"
reject 'failed' lean "$work/BadShippingPrices.lean"
sed '/^theorem law_exact_cutoff/{n;s/990/991/;}' "$work/ShippingPrices.lean" > "$work/BadCutoff.lean"
reject 'failed' lean "$work/BadCutoff.lean"
"$bean" emit lean examples/storage_plan.bean > "$work/StoragePlan.lean"
check_lean "$work/StoragePlan.lean"
sed '/refine ⟨/s/46/45/' "$work/StoragePlan.lean" > "$work/BadStoragePlan.lean"
reject 'failed' lean "$work/BadStoragePlan.lean"
"$bean" emit lean examples/family_fares.bean > "$work/Family.lean"
check_lean "$work/Family.lean"
sed '/refine ⟨/s/(2 : Int)/(3 : Int)/' "$work/Family.lean" > "$work/BadFamily.lean"
reject 'failed' lean "$work/BadFamily.lean"
"$bean" emit lean examples/same_prices.bean > "$work/Prices.lean"
sed 's/⟨(0 : Int), (1 : Int)/⟨(0 : Int), (0 : Int)/' "$work/Prices.lean" > "$work/BadPrices.lean"
reject 'failed' lean "$work/BadPrices.lean"
sed 's/⟨(_x_limit + (1 : Int)),/⟨_x_limit,/' "$work/Prices.lean" > "$work/BadLimit.lean"
reject 'failed' lean "$work/BadLimit.lean"
"$bean" emit lean examples/saved_quote.bean > "$work/Quote.lean"
sed '/^theorem law_renew_calls_charge_quote_1/{n;s/> (0 : Int)/> (1 : Int)/;}' "$work/Quote.lean" > "$work/BadQuote.lean"
reject 'failed' lean "$work/BadQuote.lean"
"$bean" emit lean examples/previous_bill.bean > "$work/PreviousBill.lean"
sed '/^theorem law_pair_total_calls_charge_pair_1/{n;s/> (0 : Int)/> (2 : Int)/;}' "$work/PreviousBill.lean" > "$work/BadPair.lean"
reject 'failed' lean "$work/BadPair.lean"
"$bean" emit lean examples/renewals.bean > "$work/Renewals.lean"
sed '/^theorem law_two_paid_months/{n;s/(2 : Int)/(3 : Int)/;}' "$work/Renewals.lean" > "$work/BadRenewals.lean"
reject 'failed' lean "$work/BadRenewals.lean"
"$bean" emit lean examples/first_invoice_free.bean > "$work/FirstFree.lean"
sed '/^theorem law_total_due_calls_collect_1/{n;s/> (0 : Int)/> (1 : Int)/;}' "$work/FirstFree.lean" > "$work/BadFirstFree.lean"
reject 'failed' lean "$work/BadFirstFree.lean"
"$bean" emit lean examples/payment_batches.bean > "$work/PaymentBatches.lean"
sed '/^theorem law_pay_batch_calls_charge_1/{n;s/> (0 : Int)/> (1 : Int)/;}' "$work/PaymentBatches.lean" > "$work/BadBatch.lean"
reject 'failed' lean "$work/BadBatch.lean"
"$bean" emit lean examples/optional_payments.bean > "$work/Optional.lean"
sed '/^theorem law_pay_calls_charge_1/{n;s/> (0 : Int)/> (1 : Int)/;}' "$work/Optional.lean" > "$work/BadMinimum.lean"
reject 'failed' lean "$work/BadMinimum.lean"
sed '/^theorem law_one_fee/{n;s/(1 : Int)/(2 : Int)/;}' "$work/Callbacks.lean" > "$work/BadFee.lean"
reject 'failed' lean "$work/BadFee.lean"
sed '/^theorem law_pay_later_ensures/{n;s/(2 : Int)/(3 : Int)/;}' "$work/Callbacks.lean" > "$work/BadLater.lean"
reject 'failed' lean "$work/BadLater.lean"
"$bean" emit lean examples/receipt.bean > "$work/Receipt.lean"
sed '/^theorem law_one_receipt_calls_charge/s/(2 : Int)/(1 : Int)/' "$work/Receipt.lean" > "$work/BadGuard.lean"
reject 'failed' lean "$work/BadGuard.lean"
"$bean" emit lean examples/transfer.bean > "$work/Transfer.lean"
sed '/refine/s/(!_x_enabled)/_x_enabled/' "$work/Transfer.lean" > "$work/BadSwitch.lean"
reject 'failed' lean "$work/BadSwitch.lean"

"$bean" emit lean examples/split_bill.bean > "$work/Bill.lean"
sed '/refine/s/(1 : Int)/(2 : Int)/g' "$work/Bill.lean" > "$work/WrongBill.lean"
reject 'failed' lean "$work/WrongBill.lean"

for file in Counting Measured Forward AddZero Orders Bindings Callbacks Optional PaymentBatches Alternating Thirds FirstFree Renewals PreviousBill Quote Prices PaymentRules TemplateFees Receipt Transfer Bill; do
  check_lean "$work/$file.lean"
done

# A rule can create holders safely when it consumes the only pending token.
sed 's/in holding or sending/in holding/' examples/token_handoff.bean > "$work/holders.bean"
"$bean" verdict "$work/holders.bean" --show-proof > "$work/holders.log"
grep -Fq 'at least 2 in holding' "$work/holders.log"
sed 's/always at most 1 in holding/never holding and holding together/' "$work/holders.bean" > "$work/pair.bean"
"$bean" verdict "$work/pair.bean"
"$bean" emit lean examples/readers_writers.bean > "$work/Readers.lean"
check_lean "$work/Readers.lean"
# Force a non-inductive certificate even though the original rules are safe.
sed '/^def basis :/c\def basis : List Population.Need := [[(2, 2)]]' "$work/Readers.lean" > "$work/BadBasis.lean"
reject 'decide' lean "$work/BadBasis.lean"
sed '/^  always at most 1 in writing/,$d' examples/readers_writers.bean > "$work/union.bean"
echo '  always at most 2 in writing or reading' >> "$work/union.bean"
"$bean" prove "$work/union.bean"

for lang in rust go typescript; do
  case "$lang" in
    rust) ext=rs ;;
    go) ext=go ;;
    typescript) ext=ts ;;
  esac
  "$bean" emit "$lang" examples/readers_writers.bean > "$work/workers.$ext"
done
cat > "$work/main.rs" <<'RS'
mod workers;
fn main() {
    assert!(workers::State::start(0).is_none());
    let start = workers::State::start(1000).unwrap();
    let readers = start.step("begin reading").unwrap();
    assert_eq!(readers.value("reading"), Some(2));
    assert!(readers.step("begin writing").is_none());
    assert_eq!(readers.step("finish reading"), Some(start));
}
RS
rustc --edition 2021 "$work/main.rs" -o "$work/readers"
"$work/readers"
cat > "$work/workers_test.go" <<'GO'
package bean
import "testing"
func TestWorkers(t *testing.T) {
    if _, ok := Start(0); ok { t.Fatal("empty group") }
    start, ok := Start(1000)
    if !ok { t.Fatal("initial group") }
    readers, ok := start.Step("begin reading")
    if !ok { t.Fatal("begin reading") }
    if n, ok := readers.Value("reading"); !ok || n != 2 { t.Fatal("reader count") }
    if _, ok := readers.Step("begin writing"); ok { t.Fatal("writer entered") }
    if after, ok := readers.Step("finish reading"); !ok || after != start { t.Fatal("finish reading") }
}
GO
go test "$work/workers.go" "$work/workers_test.go"
cat > "$work/check.ts" <<'TS'
import { State } from "./workers";
if (State.start(0)) throw new Error("empty group");
const readers = State.start(1000)?.step("begin reading");
if (readers?.value("reading") !== 2 || readers.step("begin writing") ||
    readers.step("finish reading")?.value("idle") !== 999) throw new Error("reader safety");
TS
tsc --strict --noUncheckedIndexedAccess --target es2022 --module commonjs "$work/check.ts"
node "$work/check.js"
echo "Population proofs, tamper checks and generated Rust, Go and TypeScript passed."
