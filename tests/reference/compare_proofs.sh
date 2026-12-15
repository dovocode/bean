#!/usr/bin/env bash
# Run in the repo root. Keep compiler output and broken examples outside the checkout.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp tests/reference/AddZero.{bean,bend,lean,v} "$work/"
mkdir "$work/bad"

check_witness() {
  local file=$1 change=$2 expected=$3
  shift 3
  "$@" "$work/$file"
  sed "$change" "$work/$file" > "$work/bad/$file"
  if "$@" "$work/bad/$file" > "$work/error" 2>&1; then
    echo "$file accepted the invalid witness from $change" >&2
    exit 1
  fi
  grep -Fq "$expected" "$work/error" || { cat "$work/error" >&2; exit 1; }
  echo "$file passed and rejected the mutation $change."
}

check_witness AddZero.bean 's/witness x/witness zero/' 'counterexample:' cargo run --quiet -- verdict
check_witness AddZero.lean 's/⟨x, Nat/⟨0, Nat/' 'x + 0 = 0' lean
check_witness AddZero.v 's/exists x\./exists 0./' 'Unable to unify' rocq compile
check_witness AddZero.bend 's/(x, add_zero(x))/(0n, add_zero(x))/' 'Nat.add(x, 0n) == 0n' bend --verdict

check_witness AddZero.bean 's/witness b = zero/witness b = next(zero)/' 'counterexample:' cargo run --quiet -- verdict
check_witness AddZero.lean 's/⟨x, 0,/⟨x, 1,/' 'x + 1 = x' lean
check_witness AddZero.v 's/exists x, 0/exists x, 1/' 'Unable to unify' rocq compile
check_witness AddZero.bend 's/(x, (0n, add_zero(x)))/(x, (1n, add_zero(x)))/' 'Nat.add(x, 1n) == x' bend --verdict

# Compare the same nested single-use resource in Bend 2 and Bean.
cp tests/reference/Tickets.bend examples/tickets.bean "$work/"
test "$(bend "$work/Tickets.bend")" = 7
cargo run --quiet -- run "$work/tickets.bean" 'use_once(sealed(fresh(7)))' > "$work/value"
grep -q '^7 : Int' "$work/value"
check_witness Tickets.bend 's/^  redeem(deliver.*$/  (redeem(deliver(Envelope, envelope)) + redeem(envelope) : U32)/' \
  'consumed more than once' bend --check-only
check_witness tickets.bean 's/^    redeem(deliver.*$/    redeem(deliver(envelope)) + redeem(envelope)/' \
  'already consumed' cargo run --quiet -- check

cp tests/reference/TicketBatches.bend examples/ticket_batches.bean "$work/"
test "$(bend "$work/TicketBatches.bend")" = 9
cargo run --quiet -- run "$work/ticket_batches.bean" \
  'redeem(collect(both(one(fresh(7)), one(fresh(2)))))' --verify-parallel > "$work/value"
grep -q '^9 : Int' "$work/value"
check_witness TicketBatches.bend 's/combine(a, b)/combine(a, a)/' \
  'consumed more than once' bend --check-only
check_witness ticket_batches.bean 's/collect(right)/collect(left)/' \
  'already consumed' cargo run --quiet -- check

cp tests/reference/TemplateFees.bend examples/template_fees.bean "$work/"
test "$(bend "$work/TemplateFees.bend")" = 42
cargo run --quiet -- run "$work/template_fees.bean" 'add_two(40)' > "$work/value"
grep -q '^42 : Int' "$work/value"
check_witness TemplateFees.bend 's/value + 1/value + amount/' \
  'closed ~ arguments' bend --check-only
check_witness template_fees.bean 's/value + 1/value + amount/' \
  "captures 'amount'" cargo run --quiet -- verdict

# Only the first invoice is free. Reuse the regular price for every later invoice.
test "$(bend tests/reference/FirstInvoiceFree.bend)" = 9
cargo run --quiet -- run examples/first_invoice_free.bean \
  'first_invoice_free(invoice(5, invoice(7, invoice(2, finished))))' --verify-parallel > "$work/value"
grep -q '^9 : Int' "$work/value"

# The callback remembers the last positive bill, including across a zero.
for middle in 7 0; do
  expected=21
  if [[ $middle == 0 ]]; then expected=7; fi
  sed "s/Statement{7,/Statement{$middle,/" tests/reference/PreviousBill.bend > "$work/PreviousBill.bend"
  test "$(bend "$work/PreviousBill.bend")" = "$expected"
  cargo run --quiet -- run examples/previous_bill.bean \
    "adjacent_pairs(statement(5, statement($middle, statement(2, end_of_year))))" --verify-parallel > "$work/value"
  grep -q "^$expected : Int" "$work/value"
done

# Reuse the saved quote for both renewals, unless the offer is free.
for amount in 7 0; do
  expected=16
  if [[ $amount == 0 ]]; then expected=0; fi
  sed "s/Quoted{7}/Quoted{$amount}/" tests/reference/SavedQuote.bend > "$work/SavedQuote.bend"
  test "$(bend "$work/SavedQuote.bend")" = "$expected"
  cargo run --quiet -- run examples/saved_quote.bean "trial(quoted($amount))" --verify-parallel > "$work/value"
  grep -q "^$expected : Int" "$work/value"
done

# First month free, then two payments of 7 plus a fee of 1 each.
cp tests/reference/Renewals.bend examples/renewals.bean "$work/"
test "$(bend "$work/Renewals.bend")" = 16
cargo run --quiet -- run "$work/renewals.bean" 'three_months(7)' --verify-parallel > "$work/value"
grep -q '^16 : Int' "$work/value"
check_witness Renewals.bend 's/price + 1/price + rate/' \
  'closed ~ arguments' bend --check-only
check_witness renewals.bean 's/charge_rate(price) + 1/charge_rate(price) + rate/' \
  "captures 'rate'" cargo run --quiet -- verdict

# Bend uses one recursive function with a flag for the two turns.
test "$(bend tests/reference/AlternatingPayments.bend)" = 9
cargo run --quiet -- run examples/alternating_payments.bean \
  'pay_every_second(bill(3, bill(7, bill(9, bill(2, done)))))' --verify-parallel > "$work/value"
grep -q '^9 : Int' "$work/value"

# Bend uses a template to apply the same fee to both children.
test "$(bend tests/reference/PaymentBatches.bend)" = 9
cargo run --quiet -- run examples/payment_batches.bean \
  'total(x => x + 1, both(one(0), one(7)))' --verify-parallel > "$work/value"
grep -q '^9 : Int' "$work/value"

cp tests/reference/TicketFees.bend examples/ticket_fees.bean "$work/"
test "$(bend "$work/TicketFees.bend")" = 9
cargo run --quiet -- run "$work/ticket_fees.bean" 'pay_later(fresh(7))' > "$work/value"
grep -q '^9 : Int' "$work/value"
check_witness TicketFees.bend 's/^  finish(fee)$/  (finish(fee) + finish(1) : U32)/' \
  'finish (consumed more than once)' bend --check-only
check_witness ticket_fees.bean 's/^    finish(fee)$/    finish(fee) + finish(1)/' \
  "single-use value 'finish'" cargo run --quiet -- check

cp tests/reference/Pending.bend examples/pending.bean "$work/"
test "$(bend "$work/Pending.bend")" = 9
cargo run --quiet -- run "$work/pending.bean" 'collect(schedule(fresh(7)))' > "$work/value"
grep -q '^9 : Int' "$work/value"
check_witness Pending.bend 's/^      finish(2)$/      (finish(2) + finish(1) : U32)/' \
  'finish (consumed more than once)' bend --check-only
check_witness pending.bean 's/=> finish(2)$/=> finish(2) + finish(1)/' \
  "single-use value 'finish'" cargo run --quiet -- check

# The recursive step and the concrete count must agree in Bean and Bend.
cp tests/reference/SeatRows.bend examples/seat_rows.bean "$work/"
test "$(bend "$work/SeatRows.bend")" = 55n
test "$(cargo run --quiet -- run "$work/seat_rows.bean" 'seats 10')" = 55
check_witness SeatRows.bend 's/Nat.add(seats(p), 1n+p)/Nat.add(seats(p), p)/' \
  'Location: add_row' bend --verdict
check_witness seat_rows.bean 's/seats previous + (previous + 1)/seats previous + previous/' \
  'add_row' cargo run --quiet -- verdict

# Check the actual proofs Bean generates, including a tampered payment.
cargo run --quiet -- emit rocq tests/reference/Bindings.bean > "$work/Bindings.v"
cargo run --quiet -- emit rocq tests/reference/Measured.bean > "$work/Measured.v"
cargo run --quiet -- emit rocq tests/reference/Forward.bean > "$work/Forward.v"
cargo run --quiet -- emit rocq tests/reference/AddZero.bean > "$work/Generated.v"
# Every theory must export offline, even those written with "ask".
bean="${CARGO_TARGET_DIR:-target}/debug/bean"
"$bean" emit rocq lib/base.bean > "$work/BeanBase.v"
test "$(grep -c '^Print Assumptions ' "$work/BeanBase.v")" = 82
"$bean" emit rocq examples/result_helpers.bean > "$work/ResultHelpers.v"
test "$(grep -c '^Print Assumptions ' "$work/ResultHelpers.v")" = 99
"$bean" emit rocq examples/signed_division.bean > "$work/SignedDivision.v"
"$bean" emit rocq examples/array_prices.bean > "$work/ArrayPrices.v"
test "$(grep -c '^Print Assumptions ' "$work/SignedDivision.v")" = 10
for source in examples/*.bean examples/plugins/*.bean; do
  if ! grep -q '^theory ' "$source"; then continue; fi
  name=$(basename "$source" .bean)
  file="$work/theory_$name.v"
  options=(--offline)
  case "$name" in
    automatic|dependent_orders|higher_order)
      env PATH="" "$bean" emit rocq "$source" --offline --funext-premise > "$work/conditional_$name.v"
      ;;
    *) options+=(--no-funext) ;;
  esac
  env PATH="" "$bean" emit rocq "$source" "${options[@]}" > "$file"
  env PATH="" "$bean" verdict "$source" --offline > "$work/verdict"
  count=$(grep -c '^Print Assumptions ' "$file")
  grep -q "Bean verified $count law" "$work/verdict"
done
"$bean" emit rocq tests/reference/FunctionInputs.bean > "$work/FunctionInputs.v"
"$bean" emit rocq tests/reference/PaymentRules.bean > "$work/PaymentRules.v"
"$bean" emit rocq tests/reference/WeeklyReview.bean > "$work/WeeklyReview.v"
"$bean" emit rocq examples/customer_orders.bean > "$work/CustomerOrders.v"
"$bean" emit rocq examples/order_policies.bean > "$work/OrderPolicies.v"
"$bean" emit rocq examples/solved/cubic_identities.bean > "$work/CubicIdentities.v"
"$bean" emit rocq examples/solved/whole_numbers.bean --offline > "$work/WholeNumbers.v"
for example in booking batch split_bill checkout receipt transfer callbacks optional_payments payment_batches alternating_payments every_third first_invoice_free renewals previous_bill saved_quote same_prices special_offers bundle_prices family_fares packing_orders order_sizes order_approval shipping_prices storage_plan template_fees lists peano stack_compiler expr_optimizer boolean_algebra orders recursion; do
  cargo run --quiet -- emit rocq "examples/$example.bean" > "$work/$example.v"
done
(
  cd "$work"
  # Audit all exported assumptions independently of Bean.
  for file in ./*.v; do
    if ! grep -q '^Print Assumptions' "$file"; then continue; fi
    rocq compile -q "$file" > report
    expected=$(grep -c '^Print Assumptions' "$file")
    # Only the listed laws comparing whole functions may use extensionality.
    case "$file" in
      ./theory_dependent_orders.v|./theory_automatic.v) extensional=1 ;;
      ./theory_higher_order.v) extensional=4 ;;
      ./conditional_*.v)
        # Audit the types after section discharge as well as global axioms.
        extensional=0
        premises=1
        if [[ "$file" == ./conditional_higher_order.v ]]; then premises=4; fi
        test "$(grep -Fc 'f x = g x) -> f = g) ->' report)" -eq "$premises"
        ;;
      *) extensional=0 ;;
    esac
    if ((extensional)); then
      test "$(grep -cx 'Axioms:' report)" -eq "$extensional"
      test "$(grep -cx 'functional_extensionality_dep :' report)" -eq "$extensional"
      test "$(grep -Ec '^[[:alpha:]_].* :$' report)" -eq "$extensional"
      expected=$((expected - extensional))
    fi
    test "$expected" -eq "$(grep -cx 'Closed under the global context' report)"
  done
  rocq check -silent SignedDivision ResultHelpers BeanBase ArrayPrices
  check_witness SignedDivision.v 's/Z.quot /Z.div /' 'Cannot find witness' rocq compile -q
  check_witness theory_tickets.v 's/exists 34/exists 33/' \
    'No applicable tactic' rocq compile -q
  check_witness theory_parcel_tracking.v 's/b_second = b_third/b_second = b_first/' \
    'No applicable tactic' rocq compile -q
  check_witness theory_seat_rows.v 's/b_seats b_previous/b_seats b_rows/' \
    'Recursive definition of b_seats is ill-formed' rocq compile -q
  check_witness recursion.v 's/(f_odd x_previous)/(f_odd x_n)/' \
    'Recursive definition of f_even is ill-formed' rocq compile -q
  check_witness recursion.v 's/(f_total (x_n - (1)))/(f_total x_n)/' \
    'Cannot find witness' rocq compile -q
  check_witness orders.v 's/= (f_count x_orders)\./= (f_count x_orders) + 1./' \
    'Tactic failure' rocq compile -q
  check_witness orders.v 's/(f_update x_change x_rest)/(f_update x_change x_orders)/' \
    'Cannot guess decreasing argument' rocq compile -q
  check_witness template_fees.v '/^Theorem law_two_fees/{n;s/+ (2)/+ (3)/;}' \
    'Cannot find witness' rocq compile -q
  check_witness alternating_payments.v '/^Theorem law_pay_every_second_calls_charge_1/{n;s/> (0)/> (1)/;}' \
    'Cannot find witness' rocq compile -q
  check_witness every_third.v '/^Theorem law_pay_the_third_and_sixth/{n;s/= (18)/= (19)/;}' \
    'Cannot find witness' rocq compile -q
  check_witness every_third.v '/^Theorem law_pay_thirds_calls_charge_invoice_1/{n;s/> (0)/> (1)/;}' \
    'Cannot find witness' rocq compile -q
  check_witness PaymentRules.v '/^Definition f_positive /s/Z.gtb/Z.geb/' \
    'Cannot find witness' rocq compile -q
  check_witness FunctionInputs.v 's/((C_Shipping_express) : D_Shipping)/((C_Shipping_standard) : D_Shipping)/' \
    'Cannot find witness' rocq compile -q
  check_witness packing_orders.v '/pose (_field_input_d1/s/1251/1250/' \
    'Cannot find witness' rocq compile -q
  check_witness order_sizes.v '/^Theorem law_outside_the_range/s/Z.gtb/Z.geb/' \
    'Cannot find witness' rocq compile -q
  check_witness order_approval.v '/^Theorem law_reasons_to_decline/{n;s/x_approved x_packs/x_approved (x_packs + 1)/;}' \
    'Cannot find witness' rocq compile -q
  check_witness CustomerOrders.v '/^Theorem law_reasons_to_decline/{n;s/x_approved x_customer x_packs/x_approved x_packs x_customer/;}' \
    'Cannot find witness' rocq compile -q
  check_witness OrderPolicies.v '/pose (_field_input_d1/s/(42)/(43)/' \
    'Cannot find witness' rocq compile -q
  check_witness shipping_prices.v '/pose (_field_input_d1/s/102/101/' \
    'Cannot find witness' rocq compile -q
  check_witness shipping_prices.v '/^Theorem law_exact_cutoff/{n;s/990/991/;}' \
    'Cannot find witness' rocq compile -q
  check_witness storage_plan.v '/pose (_field_input_d1/s/46/45/' \
    'Cannot find witness' rocq compile -q
  check_witness family_fares.v '/pose (_field_input_d1/s/(2)/(3)/' \
    'Cannot find witness' rocq compile -q
  check_witness bundle_prices.v 's/_field_input_d3 := ((42) : Z)/_field_input_d3 := ((20) : Z)/' \
    'Cannot find witness' rocq compile -q
  check_witness special_offers.v 's/_field_input_d1 := (((x_cost + x_margin) + (1)) : Z)/_field_input_d1 := ((x_cost + x_margin) : Z)/' \
    'Cannot find witness' rocq compile -q
  check_witness same_prices.v 's/_field_input_d2 := ((1) : Z)/_field_input_d2 := ((0) : Z)/' \
    'Cannot find witness' rocq compile -q
  check_witness same_prices.v 's/_field_input_d1 := ((x_limit + (1)) : Z)/_field_input_d1 := (x_limit : Z)/' \
    'Cannot find witness' rocq compile -q
  check_witness saved_quote.v '/^Theorem law_renew_calls_charge_quote_1/{n;s/> (0)/> (1)/;}' \
    'Cannot find witness' rocq compile -q
  check_witness previous_bill.v '/^Theorem law_pair_total_calls_charge_pair_1/{n;s/> (0)/> (2)/;}' \
    'Cannot find witness' rocq compile -q
  check_witness renewals.v '/^Theorem law_two_paid_months/{n;s/(2) \*/(3) */;}' \
    'Cannot find witness' rocq compile -q
  check_witness first_invoice_free.v '/^Theorem law_total_due_calls_collect_1/{n;s/> (0)/> (1)/;}' \
    'Cannot find witness' rocq compile -q
  check_witness payment_batches.v '/^Theorem law_pay_batch_calls_charge_1/{n;s/> (0)/> (1)/;}' \
    'Cannot find witness' rocq compile -q
  check_witness optional_payments.v '/^Theorem law_pay_calls_charge_1/{n;s/> (0)/> (1)/;}' \
    'Cannot find witness' rocq compile -q
  check_witness callbacks.v '/^Theorem law_one_fee/{n;s/(1)/(2)/;}' \
    'Cannot find witness' rocq compile -q
  check_witness callbacks.v '/^Theorem law_pay_later_ensures/{n;s/(2)/(3)/;}' \
    'Cannot find witness' rocq compile -q
  check_witness receipt.v '/^Theorem law_one_receipt_calls_charge/s/(2)/(1)/' \
    'Cannot find witness' rocq compile -q
  check_witness transfer.v 's/(negb x_enabled)/x_enabled/' \
    'Cannot find witness' rocq compile -q
  check_witness split_bill.v 's/x_first := ((1) : Z)/x_first := ((2) : Z)/' \
    'Cannot find witness' rocq compile -q
)
