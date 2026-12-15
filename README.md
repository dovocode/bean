# Bean

Bean checks rules about functions and state machines. It is written in Rust and can generate Rust, Go and TypeScript.

See [the latest checks](docs/parity/last-58.md) for proof search, readable notation, model recovery and local IO.

Start with the [parity map](docs/parity/map.md) for dependencies and the [work list](docs/parity/README.md) for individual requirements. The [full parity plan](docs/parity-plan.md) defines the release criteria. The [comparison checklist](docs/parity.md) shows what Bean already tests against Lean 4, Coq/Rocq, Bend 2 and TLA+.

Bean can [load native libraries](#use-a-native-library), [run a helper through its own runtime](#run-a-helper-through-its-own-runtime) or [solve some laws without the original plugin](#check-a-theory-when-a-plugin-is-missing).

**`inconclusive`** means Bean found neither a proof nor a verified counterexample. No algorithm can decide every claim Bean can express. Bean blocks export in this case. Use [`verdict --all`](#check-the-rest-of-a-theory-when-search-stops) to check the remaining laws.

## Verify with Bean alone

Build once with Rust. The standard build uses only the Rust standard library. The resulting binary checks programs, theories, signal sequences, populations and state machines without Lean, Rocq, Bend, Java or TLC.

```sh
cargo build --offline
./target/debug/bean verdict examples/dependent_orders.bean
./target/debug/bean verdict examples/review_queue.bean
./target/debug/bean verdict examples/paired_counters.bean --show-proof
./target/debug/bean verdict examples/infinite_progress.bean
./target/debug/bean run examples/inferred_calls.bean 'twice (fun n => n + 1) 40'
./target/debug/bean verdict examples/tactics.bean --show-proof
./target/debug/bean prove examples/finish_batch.bean --show-proof
./target/debug/bean verdict examples/recursion.bean
./target/debug/bean prove examples/drain_jobs.bean
./target/debug/bean check examples/team_progress.bean
```

The first command after the build checks six laws about orders. Try changing `pack key with lookup key` to `pack key with key` in a copy. Bean rejects the function because a key cannot stand in for its value.

Only the optional reference tests use other proof tools. The optional `gpu` command loads a system graphics driver on demand. Bean needs no JavaScript runtime. Running generated code needs the matching language runtime or compiler.

## Try a one-line change

In [Booking](examples/booking.bean), start each call with two seats taken. Try reserving one more seat, then try two. With a limit of three, the first call returns `3`. The second returns `2` because the request would exceed the limit.

```sh
cargo run -- run examples/booking.bean "reserve(2, 1, 3)"
cargo run -- run examples/booking.bean "reserve(2, 2, 3)"
cargo run -- verdict examples/booking.bean
```

The function says what to do. The law says what must be true. Each input and assumption gets its own line so adding one leaves the others untouched.

```bean
program Booking

  function reserve
    takes used: Int
    takes seats: Int
    takes limit: Int
    returns Int
    ensures result is at least used
    if seats is at most 0
      used
    else if used + seats is at most limit
      used + seats
    else
      used

  law within_limit
    for any used: Int
    for any seats: Int
    for any limit: Int
    when used is at most limit
    then reserve(used, seats, limit) is at most limit
```

- `takes` names an input. `returns` gives the type of the answer. `Int` means integer.
- `ensures` describes a result Bean must prove. The final expression in each branch gives the result.
- `for any` asks Bean to consider every value of that type. Each `when` adds an assumption. `then` gives the claim.
- `verdict` checks the proofs again and fails if there are no laws or theorems to check.

Change just the line that decides whether the seats fit.

```diff
-    else if used + seats is at most limit
+    else if used is at most limit
```

Run `cargo run -- verdict examples/booking.bean` again. The new rule admits a booking when the limit is zero.

```text
  counterexample: used = 0, seats = 1, limit = 0
  expected 1 to be at most 0
```

Restore the line to pass both checks. Compact signatures like `fn reserve(used: Int, seats: Int, limit: Int) -> Int` and `law within_limit (for any used: Int, seats: Int, limit: Int)` still work. Choose one input style per declaration.

| Words in functions, laws and models | Symbol |
| --- | --- |
| `is` | `==` |
| `is not` | `!=` |
| `is less than` | `<` |
| `is at most` | `<=` |
| `is greater than` | `>` |
| `is at least` | `>=` |

## Find a helper and handle a failed payment

Run `cargo run -- list lib/base.bean` to see the checked types, constructors, functions and laws, including imports. Each declaration gets one line. The index shows input and result types and marks functions with preconditions. Read the source for the full conditions and law statements. `list` does not run IO functions. Use `bean --version` to see the package version.

[The payment example](examples/result_helpers.bean) imports [the library](lib/base.bean) with `import "../lib/base.bean"`. A `Result` contains either `ok(value)` or `err(error)`. Use `result_bind` when the next step can also fail. It skips that step on an error. Use `StateResult` to keep track of a balance as well.

```sh
cargo run -- run examples/result_helpers.bean 'run_two_charges(10, 4, 8)'
cargo run -- verdict examples/result_helpers.bean
```

You start with 10. Paying 4 leaves 6. The second charge costs 8, so Bean returns `step_err(insufficient_budget, 6)`. The first payment still counts. A negative second charge also leaves 6 in the account.

For a short diff, put each `|>` step two spaces past the starting value. The next function receives the previous result as its last argument.

```bean
    raw_price
      |> result_from_maybe(missing_price)
      |> result_bind(check_positive_price)
      |> result_ensure(price => quantity is greater than 0, non_positive_amount)
      |> result_map(price => price * quantity)
      |> result_ensure(total => total is at most limit, over_limit)
```

Use [Receipt](examples/receipt_text.bean) to try `print` with Unicode text. A `#` inside a quoted message prints as written. Outside the quotes it starts a comment.

## Show how to split a bill

Run `cargo run -- verdict --show-proof examples/split_bill.bean`. [The law](examples/split_bill.bean) asks for two positive payments that add up to the bill. The second payment must be at least as large as the first.

```bean
  law both_pay
    for any total: Int
    when total is at least 2
    there is first: Positive
    there is second: AtLeast(first)
    where first + second is total

  proof both_pay
    witness first = 1
    witness second = total - first
```

Each `there is` asks for a value. Give the values in order with `witness`. A later value can use an earlier one. Change `first = 1` to `first = 2`. For a bill of 2 the sum still works, but the second payment is 0. Bean reports which payment broke the rule.

## Check inputs before a function runs

```sh
cargo run -- run examples/bend_v2_laws/app.bean "add_positive(4, 3)"
cargo run -- run examples/bend_v2_laws/app.bean "add_positive(0, 3)"
```

The first call returns 7. The second stops with `a must satisfy Positive`. During execution, `run` checks refined parameters and `requires` before entering each function body. A guard cannot consume a single-use input that the function will need.

For functions with input conditions, `emit` adds a checked entry point. Use it when passing values from outside Bean.

| Target | Valid call | Invalid call |
| --- | --- | --- |
| Rust | `try_add_positive(4, 3)` returns `Some(7)` | `None` |
| Go | `TryAddPositive(4, 3)` returns `7, true` | `0, false` |
| TypeScript | `try_add_positive(4, 3)` returns `7` | `undefined` |

The ordinary function now checks the same conditions, including when another function calls it. Invalid input causes a panic in Rust or Go and a `RangeError` in TypeScript before the body runs. Use the `try` form for a recoverable input error. It does not catch failures inside the body. Keep using `check_*` to validate individual refined values.

### Divide a refund

Run `cargo run -- run examples/signed_division.bean 'quotient(-7, 3)'`. The result is `-2` and the remainder is `-1`. Both operations truncate the quotient toward zero. Bean checks that a divisor cannot be zero on the path to each operation. In [Signed division](examples/signed_division.bean), remove the first `requires parts != 0` and run `cargo run -- verdict examples/signed_division.bean`. The unguarded division now blocks verification, even if a law compares the result with itself.

For `program` functions, Rust and Go check signed 64-bit arithmetic. TypeScript accepts direct `Int` arguments in the safe integer range and uses `BigInt` internally for division and remainder. Generated arithmetic stops if an intermediate result exceeds the target range, even if the final value would fit. A proof about mathematical integers does not establish that all inputs fit the target.

### Catch a bad call before running it

In [Checkout](examples/checkout.bean), `charge` takes a positive amount. The checkout function handles zero before calling it.

```bean
    if total is at most 0
      0
    else
      charge(total)
```

Run `cargo run -- verdict examples/checkout.bean`. Bean checks both the result and the input to `charge`. Change `at most` to `less than`. The result still looks nonnegative, but the new branch calls `charge(0)`. Bean reports `counterexample: total = 0` and blocks code generation.

Bean also checks each type's public validator. Even if a proof only uses positive amounts, a caller can pass zero to `is_billed`. Guard the call inside the type so the validator can return `false` safely.

```bean
  type Billed = Int where if it > 0 then charge(it) is it else false
```

The same rule applies inside a proof. In [Receipt](examples/receipt.bean), the fee is 1 and the remaining payment must be positive.

```bean
  law one_receipt
    for any total: Int
    when total is at least 2
    there is paid: Int where paid + 1 is total

  proof one_receipt
    witness paid = charge(total - 1)
```

Run `cargo run -- verdict examples/receipt.bean`. Change `at least 2` to `at least 1`. The sum still works, but Bean points to `charge` and reports `total = 1`. The proof would have charged zero.

Bean reads `when` and `requires` lines from top to bottom. Put `when amount is greater than 0` before a condition that calls `charge(amount)`. A later line cannot make an earlier call safe. [Transfer](examples/transfer.bean) shows how to write a Boolean guard like `when not enabled`.

### Check a callback before it runs

Run `cargo run -- verdict examples/callbacks.bean`. In [Payments](examples/callbacks.bean), `payment` is a function that takes an integer and returns an integer. The helper subtracts a fee before calling it.

```bean
  function after_fee
    takes payment: fn(Int) -> Int
    takes total: Int
    returns Int
    payment(total - 1)
```

The caller passes `charge` to `after_fee`. Try changing `requires total is at least 2` to `requires total is at least 1`. Bean reports `total = 1` because `charge` would receive zero. The same check applies when an inline callback uses a value from the surrounding code, as in `amount => charge(amount + tip)`.

Bean checks named and inline callbacks in pure and IO functions. It follows local names, branches, nested matches and calls through generic helpers. If a callback receives `charge` and calls it with zero, Bean checks the payment requirement there too.

On a direct or mutual recursive call, pass a callback parameter, name an earlier pure function or write an inline rule. An ordinary callback can remember reusable values from the current step. A template must be independent of those values. Parallel folds and `bend` blocks keep their original callbacks. Bean checks every input allowed by the step's guards, so it can ask for a stronger guard even when one starting value is safe.

In [Payments](examples/callbacks.bean), `prepare_payment` returns a callback that remembers the fee. Bean checks the arguments when `pay_later` calls it. Change `amount is greater than 2` to `amount is greater than 1`. Bean finds `amount = 2`, which would send zero to `charge`.

Return a single-use callback directly with `input => expression`. If you supply a callback from another language, check its inputs there. Generated entry points only validate their own declared conditions.

### Compare two price rules

Use a `program` law to check a change before you replace a function. In [Same prices](examples/same_prices.bean), one function adds 2 and the other adds 1 twice.

```bean
  law same_prices
    then add_fee is add_fee_twice

  law fee_order
    then bill is (price, fee) => fee + price

  law large_orders_can_cost_a_different_amount
    then add_fee is not add_large_order_fee
```

```sh
cargo run -- verdict --emit-proof-terms examples/same_prices.bean
```

Expect six checked laws. For `is`, Bean must prove the results agree for every input. For `is not`, one difference is enough. Look for `input.1 = 101` in the large-order proof. At 100 both rules return 102. At 101 the first returns 103 and the second returns 104.

Change `is not` to `is` in the large-order law. Bean reports the price and both results. Agreement on samples never proves equality.

If each customer has a different limit, the price that shows a difference can depend on that limit.

```bean
  law every_limit_changes_some_bill
    for any limit: Int
    then add_fee is not price => if price is greater than limit then price + 3 else price + 2
```

Look for `input.1 = limit + 1`. The two rules agree at the limit. One unit above it, the new rule charges one more. Bean proves this for every limit. The proof uses mathematical integers. When you run generated code, the numbers must fit the target language.

For a rule with several conditions, Bean can find inputs that meet them together. Try [Special offers](examples/special_offers.bean).

```sh
cargo run -- verdict --emit-proof-terms examples/special_offers.bean
```

The discount applies above `cost + margin`, for a full pack with the right coupon. Bean picks `cost + margin + 1` for the price, `pack` for the item count and `coupon` for the code. With a cost of 70, a margin of 20, a pack of 12 and coupon 42, the regular price is 91 and the sale price is 90.

What if the old and new rules already share a discount? Try [Bundle prices](examples/bundle_prices.bean).

```sh
cargo run -- verdict --emit-proof-terms examples/bundle_prices.bean
```

Both rules give the same discount on 10 items with code 20 at a price of 50. Bean tries the new offer's three conditions together and finds `base + 100`, 12 items and code 42. To see the amounts, add `when base > 1000` above the last line and change `is not` to `is`. Bean finds a counterexample at `base = 1001`. The regular price is 1101 and the offer costs 1100.

Sometimes one condition tells you the total and another tells you the difference. In [Family fares](examples/family_fares.bean), the discount applies when both conditions hold.

```bean
    if adult + child == 3 * base + 90 and adult - child == base + 30
      adult + child - 5
    else
      adult + child
```

Run `cargo run -- verdict --emit-proof-terms examples/family_fares.bean`. Bean finds both fares together. The adult pays `2 * base + 60` and the child pays `base + 30` before the discount. These amounts work for every integer base price.

Change `3 * base` to `2 * base`. At a base price of 101, the total must be 292 and the difference must be 131. Two whole-number fares cannot have an even total and an odd difference. At 102, fares of 213 and 81 qualify. That one sale disproves a claim that the rules always agree. It cannot prove that every base price allows a discount.

For a difference law with parameters, Bean tries up to 64 combinations. It groups conditions from each branch and can solve sums, differences and multiplication by fixed integers together. This part of the search considers up to eight paths through the rules, each with up to 16 distinct integer names. Bean also tries nearby numbers, opposite Boolean values and other inputs of the right type.

If the search fails, you can give the input yourself with `there is` and `witness`. A failed search leaves the law unverified.

Use this shorthand for reusable functions with the same signature. Both functions must accept every input. If you only want to compare positive prices, write `for any price: Int`, `when price > 0` and `then first(price) is second(price)` on separate lines.

For a `program`, Bean rechecks the proof in its kernel before it reports success, runs the code or writes an export. Lean and Rocq can check the same output comparisons separately. These program laws need no assumption about equality of function objects. The separate `theory` language supports reasoning about the functions themselves.

### Fix a callback at compile time

Use `takes template` when you know which function to apply before the program runs. In [Template fees](examples/template_fees.bean), `twice` applies the same change to an amount two times.

```bean
  function twice
    takes template change: fn(Int) -> Int
    takes amount: Int
    returns Int
    change(change(amount))

  function add_two
    takes amount: Int
    returns Int
    twice(value => value + 1, amount)
```

```sh
cargo run -- verdict examples/template_fees.bean
cargo run -- run examples/template_fees.bean "add_two(40)" --verify-parallel
cargo run -- emit typescript examples/template_fees.bean
```

Expect three proved laws and a result of 42. The TypeScript module exports `add_two(amount)`. Its private helper calls the fee function directly. Calls with the same template arguments and types reuse a helper.

Put template inputs first. You can pass a named pure function such as `double`, forward another template input, or write a callback that uses only its own inputs and top-level definitions. Try `value => value + amount`. Bean points out that the callback captures `amount` from the caller. Remove `template` when the callback needs that runtime value.

Bean checks the laws using the original callbacks. With `--verify-parallel`, Bean also compares the specialized result with sequential execution of the original program for that input.

### Pay every second bill

[Alternating payments](examples/alternating_payments.bean) uses two functions in a `mutual` block. `skip_one` skips the first bill. `pay_one` pays the next bill if the amount is positive. Each passes the remaining bills and the same callback to the other.

```sh
cargo run -- verdict examples/alternating_payments.bean
cargo run -- run examples/alternating_payments.bean "pay_every_second(bill(3, bill(7, bill(9, bill(2, done)))))" --verify-parallel
```

Expect 9 from bills 2 and 4. In `pay_one`, change `if amount is greater than 0` to `if amount is at least 0`. Run `verdict` again. The example still adds up, but Bean reports `bill.amount = 0` because `charge` requires a positive amount.

Inside a mutual block, each function can choose its own names and order for callbacks and type parameters. Bean checks each combination of callbacks that the recursive calls can pass along. If a swap sends a positive amount to a refund function that requires a negative amount, Bean reports the invalid call.

Write input rules with earlier definitions outside the block. Bean checks each reachable function under its own guards, so a failed step may need a stronger local guard even if your example never reaches it.

### Make the first invoice free

In [First invoice free](examples/first_invoice_free.bean), start with `total_due(waive, invoices)`. The first invoice is free. Switch to regular pricing for the remaining invoices in the recursive call.

```bean
paid + total_due(collect, rest)
```

```sh
cargo run -- verdict examples/first_invoice_free.bean
cargo run -- run examples/first_invoice_free.bean "first_invoice_free(invoice(5, invoice(7, invoice(2, finished))))" --verify-parallel
```

Expect 9. Bean skips 5 and collects 7 and 2. Change `if amount is greater than 0` to `if amount is at least 0` and run `verdict`. Bean finds `invoice.amount = 0` because `collect` requires a positive amount. Bean checks that rule inside `total_due` even if you remove the wrapper and its law.

You can share a reusable callback or move a `single-use fn` to another position. Passing the same single-use callback twice fails the ownership check.

### Add a fee after a free trial

In [Renewals](examples/renewals.bean), the first month is free. Start with `subscription(price => 0, rate, 3)`. The next call changes the rule for the remaining months.

```bean
bill(rate) + subscription(price => charge_rate(price) + 1, rate, months - 1)
```

`price` is the input to the new rule. Pass `rate` separately so the rule can run on any later month. Using `charge_rate(rate)` inside the rule would capture the current month's rate, which Bean rejects here.

```sh
cargo run -- verdict examples/renewals.bean
cargo run -- run examples/renewals.bean "three_months(7)" --verify-parallel
```

Expect 16. The two paid months cost 8 each. The law proves the total for every positive rate. Change `charge_rate(price)` to `charge_rate(price - 1)` and run `verdict` again. Bean finds `rate = 1` because that change would send zero to `charge_rate`.

### Remember a value for the next call

In [Previous bill](examples/previous_bill.bean), each positive bill pairs with the next positive bill. A zero leaves the previous bill in place.

```bean
price(amount) + pair_total(rest, next => charge_pair(amount + next))
```

`price(amount)` completes the previous pair. The rule after `rest` saves this bill's amount for the next pair. With bills 5, 7 and 2, the total is (5 + 7) + (7 + 2) = 21. Replace 7 with 0 and the only pair is 5 + 2 = 7.

```sh
cargo run -- verdict examples/previous_bill.bean
cargo run -- run examples/previous_bill.bean "adjacent_pairs(statement(5, statement(7, statement(2, end_of_year))))" --verify-parallel
```

Change `amount + next` to `amount - next + 1` and run `verdict` again. Bean reports `previous.price.amount = 1` and `statement.amount = 2`. That step would charge zero. A step can fail its input rule even if the sample bills never reach it.

[Saved quote](examples/saved_quote.bean) saves a whole `Quote<Int>`. The first month is free. The next two cost the quoted amount plus one each. Run `cargo run -- run examples/saved_quote.bean "trial(quoted(7))"` to get 16. With `quoted(0)`, the total is 0. Change the guard to `if quoted_amount(offer) is at least 0` and Bean reports `previous.price.offer = quoted(0)`. A recursive rule cannot capture a single-use value or another callback.

### Find the order that breaks a limit

In [Packing orders](examples/packing_orders.bean), a small pack holds 6 pieces and a large pack holds 12. The truck can carry 15,000 pieces.

```bean
  law fits_the_truck
    for any small: Int
    for any large: Int
    when small + large is 1500
    when large - small is 500
    then pieces(small, large) is at most 15000
```

Run `cargo run -- verdict --emit-proof-terms examples/packing_orders.bean`. Both laws pass. The second law compares two truck limits. Look for `input.1 = 1251`. That many large packs contain 15,012 pieces, which fit tomorrow's truck but exceed today's limit.

Change `at most` to `less than` in the first law. Bean looks for an order that meets both `when` conditions and breaks the tighter limit. It finds `small = 500, large = 1000`. The order fills the truck exactly.

In [Order sizes](examples/order_sizes.bean), each pack holds 12 pieces. The warehouse accepts 120 through 12,000 pieces. This law checks the same rule in packs.

```bean
  law exact_range
    then accepted is packs => packs is at least 10 and packs is at most 1000
```

Run `cargo run -- verdict examples/order_sizes.bean`. All five laws should pass. Change `at least 10` to `at least 9` in `exact_range`. Bean reports `input.1 = 9` because nine packs contain only 108 pieces.

The other laws use `when accepted(packs)`, `when not rejected(packs)` and `or`. An order outside the range can be too small or too large. Bean checks whether any whole number of packs could satisfy the conditions and break the law.

Bean can check comparisons joined by `and`, `or` and `not` together, even when a rule contains more than 32 comparisons. Run `cargo run -- verdict --emit-proof-terms examples/order_sizes.bean` to see all five laws pass in one case each. If the direct check cannot prove a law, Bean can still split the search into cases. That fallback shares 32 comparison splits across all branches. Reaching a search limit never counts as a proof.

In [Order approval](examples/order_approval.bean), a supplier accepts at least 36 packs and needs approval for that exact quantity. The caller supplies the approval rule.

```bean
  function accepted
    takes packs: Int
    takes approved: fn(Int) -> Bool
    returns Bool
    packs is at least 36 and approved(packs)
```

Run `cargo run -- verdict examples/order_approval.bean`. Both laws should pass for every approval rule. In `reasons_to_decline`, change `not approved(packs)` to `not approved(packs + 1)`. Bean finds `approved = arg1 => arg1 is 37, packs = 36`. The supplier approved 37 packs, but the order contains 36. Replay the decision with `cargo run -- run examples/order_approval.bean "accepted(36, arg1 => arg1 is 37)"`. It returns `false`.

[Customer orders](examples/customer_orders.bean) adds a customer ID. The rule `approved(customer, packs)` takes two integers, so swapping them still passes the type checker. Run `cargo run -- verdict examples/customer_orders.bean` to check all three laws. Then change just `not approved(customer, packs)` to `not approved(packs, customer)` in `reasons_to_decline`.

Bean finds `approved = (arg1, arg2) => arg1 is 0, customer = 0, packs = 36`. This rule approves customer 0. With the arguments swapped, it checks customer 36 instead. Try the original order with `cargo run -- run examples/customer_orders.bean "accepted(0, 36, (id, count) => id is 0)"`. It returns `true`.

### Can two customers swap their orders?

Customer 42 ordered 36 packs. Customer 75 ordered 48. [Order policies](examples/order_policies.bean) checks whether swapping the quantities can change the decision.

```sh
cargo run -- verdict --emit-proof-terms examples/order_policies.bean
```

Bean proves the policies can disagree by finding an approval rule that accepts both original orders and rejects both swaps.

```bean
(arg1, arg2) => (arg1 is 42 and arg2 is 36) or (arg1 is 75 and arg2 is 48)
```

Here `arg1` is the customer ID and `arg2` is the number of packs. Change `is not` to `is` in the law. Bean reports the same rule as a counterexample to equality.

For callbacks that take integers or Booleans and return a Boolean, Bean can try combinations of answers to calls it observes, including calls inside helpers. It tries combinations for the first six distinct calls. For longer lists it also tries accepting or rejecting just one call. This extra search uses at most 512 replays per input set for up to three sets. Bean rechecks the original conditions and checks proof witnesses in the kernel. A missed example never establishes equality.

Run `cargo run -- verdict --emit-proof-terms examples/shipping_prices.bean` to compare two [shipping prices](examples/shipping_prices.bean). Both charge 812 for 101 packs. Bean finds `input.1 = 102`, where the original price is 824 and the revised price is 822.

The first law checks that the original price fits the budget for every order from 0 to 990 packs. Change `at most 990` to `at most 991`. Bean reports `packs = 991` and `expected 11492 to be at most 11491`. It uses the conditions and the arithmetic inside each branch to find an order, then runs the original rules to check it.

The last law compares the full price calculation with a single cutoff.

```bean
  law exact_cutoff
    then shipping_is_affordable is packs => packs is at most 990
```

Bean proves that the two rules give the same answer for every input. Change only the last line to `at most 989`. Bean reports `input.1 = 990` because the lower cutoff rejects an order that still fits the budget.

The [storage plan](examples/storage_plan.bean) has a different limit for each customer. The bill starts at 10 and increases by 2 per extra unit. Run `cargo run -- verdict --emit-proof-terms examples/storage_plan.bean`. Bean finds `input.1 = included + 46` for every allowance. At 45 extra units the bill is exactly 100. At 46 it reaches 102 and triggers the warning.

Bean can follow simple arithmetic through helper functions and local names. It can also try simple callbacks. For example, `(arg1, arg2) => arg2` shows why `choose(7, 3) is choose(7, 4)` fails for some choices. Bean checks all conditions and both results before reporting a failure. It tries up to 512 assignments and skips sample expressions that need more than 128 function calls. These limits apply only to the counterexample search.

### Check approval before paying

In [Every third row](examples/every_third.bean), `first` and `second` take `pay` before `approved`. The third function takes `approved` first because it checks the flag before paying. Follow the calls around the loop.

```bean
second(pay, approved, tail)
third(approved, pay, tail)
first(pay, approved, tail)
```

The amount stays an `Int` and the approval flag stays a `Bool`, even though `third<Flag, Value>` lists the flag type first.

```sh
cargo run -- run examples/every_third.bean "pay_thirds(six_bills(true))" --verify-parallel
cargo run -- run examples/every_third.bean "pay_thirds(six_bills(false))" --verify-parallel
```

The first run pays bills 3 and 6 for a total of 18. The second skips the unapproved third bill and pays 11.

### Check each step of a payment

[Payment batches](examples/payment_batches.bean) skips nonpositive amounts before calling `charge`. The parallel fold checks both children, even when you discard a result with `_`. [Payment receipts](examples/payment_receipts.bean) also checks each step in a countdown.

```bean
    requires remaining is at least 0
    bend remaining
      when remaining is 0 => 0
      otherwise => payment(remaining) + fork(remaining - 1)
```

```sh
cargo run -- verdict examples/payment_receipts.bean
cargo run -- run examples/payment_receipts.bean "pay_countdown(3)" --verify-parallel
cargo run -- run examples/payment_receipts.bean "receipt(7)"
```

Expect six input checks, a total of 6 from 3 + 2 + 1, and a single `Paid 7` message from the last command. Try changing `payment(remaining)` to `payment(remaining - 1)`. At `countdown.remaining = 1` the next charge would be zero. Bean checks that step independently of the starting value and rejects the call before export.

When you save a `fork` or IO result with `let`, Bean checks the next call for any possible result. Check the value you pass, as in `if paid > 0 then charge(paid) else 0`. Checking a different parallel result cannot establish that `paid` is positive.

### Charge only when a value is present

[Optional payments](examples/optional_payments.bean) uses one helper for two kinds of mail. An invoice contains an integer amount. An approval contains a Boolean. If the envelope is empty, the helper returns zero without calling the payment function.

```bean
  function apply_if_present<T>
    takes payment: fn(T) -> Int
    takes envelope: Envelope<T>
    returns Int
    match envelope
      received(some(value)) => payment(value)
      received(none) => 0
```

```sh
cargo run -- run examples/optional_payments.bean 'pay(some(7))'
cargo run -- run examples/optional_payments.bean 'pay(none)'
cargo run -- run examples/optional_payments.bean 'pay_if_approved(some(true))'
cargo run -- verdict examples/optional_payments.bean
```

Expect `7`, `0` and `1`. The verdict checks three laws and two calls to `charge`. In `pay`, change `if amount is greater than 0` to `if amount is at least 0`. Bean reports `invoice = some(0)` and blocks export because `charge` requires a positive amount.

### Keep a ticket single-use

Run `cargo run -- run examples/tickets.bean "use_once(sealed(fresh(7)))"`. The result is `7`. In [Tickets](examples/tickets.bean), the envelope inherits the single-use rule from `Ticket`. The generic helper `deliver<single-use T>` accepts the envelope and can use it at most once. An ordinary `<T>` helper can copy its input, so it cannot accept the envelope. Change the last line to `redeem(envelope) + redeem(envelope)`. Bean rejects the second use before running either call.

Bean checks the rule in the source language. Generated Rust moves the envelope. Go and TypeScript callers can still copy their own values.

### Pass a ticket to a callback

Use `single-use fn` when a callback needs to spend a ticket. In [Ticket fees](examples/ticket_fees.bean), `prepare` hands the ticket to a callback. The caller supplies the fee later.

```bean
  function prepare
    takes ticket: Ticket
    returns single-use fn(Int) -> Int
    fee => redeem(ticket) + fee

  function checkout
    takes finish: single-use fn(Int) -> Int
    takes fee: Int
    returns Int
    finish(fee)
```

```sh
cargo run -- run examples/ticket_fees.bean 'checkout(prepare(fresh(7)), 2)'
cargo run -- verdict examples/ticket_fees.bean
```

Expect `9` and a proof that paying now and paying later give the same total. Replace `finish(fee)` with `finish(fee) + finish(1)`. Bean rejects the second call. Passing the callback to another function also counts as a use. A callback can go unused or run once on each possible path. A reusable `fn` cannot capture a single-use ticket.

Generated Rust uses `FnOnce`, so a second call fails to compile. In Go and TypeScript, the returned callback checks each call at runtime. A second call panics in Go or throws an error in TypeScript with the message `single-use callback already called`. The guard belongs to that callback. External callers can still copy a ticket and create two separate callbacks.

### Save a payment for later

In [Pending payments](examples/pending.bean), each pending payment holds a callback that owns a ticket. A cancelled payment has no callback.

```bean
  enum Payment
    pending(finish: single-use fn(Int) -> Int)
    cancelled

  function collect
    takes payment: Payment
    returns Int
    match payment
      pending(finish) => finish(2)
      cancelled => 0
```

```sh
cargo run -- run examples/pending.bean 'collect(deliver(schedule(fresh(7))))'
cargo run -- run examples/pending.bean 'collect(cancelled)'
cargo run -- verdict examples/pending.bean
```

Expect `9`, then `0`. The law proves that scheduling and delivering a ticket adds exactly 2 at collection. Try changing `finish(2)` to `finish(2) + finish(1)`. Bean rejects the second call. The single-use rule also applies to the whole payment and any envelope that holds it.

The field accepts any `Int`, including zero. In a pure, non-generic helper, Bean checks the callback's input requirements when you store it. For a function that requires positive amounts, use a guard such as `pending(n => if n > 0 then charge(n) else 0)`.

Rust moves the payment. In Go, copies share a guard so only one goroutine can consume the payment. In TypeScript, the module tracks the objects it issued. Spreading a payment into a new object loses that identity. Use the generated constructors and pass the returned object directly. Moving a ticket into an envelope also consumes the old ticket. These checks cover generated single-use values. An external function wrapped twice can still have two separate callback guards.

### Combine tickets in parallel

In [Ticket batches](examples/ticket_batches.bean), two workers each return one ticket. Run this command to check that sequential and parallel execution both give a total of 9.

```sh
cargo run -- run examples/ticket_batches.bean 'redeem(collect(both(one(fresh(7)), one(fresh(2)))))' --verify-parallel
```

Replace `collect(right)` with `collect(left)`. Bean rejects the second use of the left ticket. A parallel fold also cannot send the same single-use input to two children. In a `bend` block, list single-use inputs in the state so each `fork` passes them explicitly.

## Change one item and keep the original

Import [array.bean](lib/array.bean) in a program to use small, immutable arrays. Try `bean run examples/array_prices.bean 'change_one_price(1, 0)'` to see the updated price of 17. Row 0 still costs 7.

`array_fill(3, 5)` makes three cells. `array_at_depth(2, 5)` makes four. Indexes start at zero. Reads outside the array return the fill value. Invalid writes and swaps leave the array unchanged. Mapping also transforms the fallback value. Cells form a linked list, so indexing can visit every cell.

For Bend 2 style wrapping, use `array_get_wrapped` and `array_exchange_wrapped`. On four cells, indexes 0, 4 and 8 select the same cell. The exchange returns a pair with the updated array and the old value. Negative indexes and empty arrays keep the default behavior.

## Limit the size of an inbox

Run `cargo run -- check tests/targets/inbox.bean`. The [inbox](tests/targets/inbox.bean) has seven reachable states and twelve enabled transitions.

```bean
  queue jobs of (1..2) max 2

  action submit one
    push 1 to jobs

  action submit two
    push 2 to jobs

  action process
    pop jobs
```

The range says which job numbers are allowed. The capacity says how many jobs fit. A full inbox blocks a push. An empty inbox blocks a pop. An out-of-range constant is an error. If a computed number falls outside the range, Bean disables the whole action for that state. Inside an `if`, these checks apply when the branch runs. Use `never deadlocks` to catch states where every action is blocked.

## Count repeated items

A set records whether you have an apple. A bag records how many apples you have. Run `cargo run -- check examples/fruit_bags.bean --coverage` to follow [a fruit delivery](examples/fruit_bags.bean) through six states.

```bean
  enum Fruit: apple, pear
  bag basket of Fruit
  set kinds of Fruit

  rule add one
    when size of basket < 2
    add apple to basket

  rule list kinds
    copy basket into kinds

  always copies of apple in basket <= 2
```

A bag starts empty. Declare an enum or an integer range like `bag coins of (1..5)`. The range limits the possible items. Use a guard to limit the total number of copies. An out-of-range constant is an error. A computed item outside the range blocks a bag update when its branch runs.

| What you want | What to write |
| --- | --- |
| Remove one copy, stopping at zero | `remove apple from basket` |
| Empty the bag | `clear basket` |
| Test membership | `apple is in basket` |
| Test that every count fits | `basket is a subbag of delivery` |
| Add the counts | `combine basket and extras into delivery` |
| Subtract counts, stopping at zero | `subtract basket from delivery into leftovers` |
| Keep distinct items, or make one copy of each set member | `copy delivery into kinds` or `copy kinds into extras` |
| Replace each apple and each pear with an apple | `map delivery into delivery using apple, apple` |

List one destination per source item in declaration order. All updates in a rule read the state before that rule runs.

## Check every way a door can open

Run `cargo run -- check examples/choices.bean --graph`. In [Door choices](examples/choices.bean), the door can start shut or open. When it is shut, the same action can either leave it shut or open it.

```bean
  enum Position: shut, open
  door: Position = shut
  also start with door = open

  rule choose
    when door is shut
    then door = shut

  or rule choose
    when door is shut
    then door = open
```

Each `also start with` overrides the declared defaults. Use commas to set more than one field. Identical starts count once. Try [Swap](examples/swap.bean) with `cargo run -- check examples/swap.bean --param size=3 --graph`, then use `cargo run -- prove examples/swap.bean` for every allowed size.

Use `or rule` for another outcome of an earlier rule. Each branch reads the original state. A choice currently needs a plain rule without group bindings or fairness. Give fair actions distinct names to specify fairness for each action separately.

The DOT graph marks each start with `initial=true`. It includes every explicit step, even when two actions have the same endpoints. It omits implicit temporal stuttering. A symmetry-reduced check shows the reduced graph. A failed check writes no graph.

| Task | Rust | Go | TypeScript |
| --- | --- | --- | --- |
| List starting states | `State::starts()` | `Starts()` | `State.starts()` |
| List enabled actions | `s.enabled_actions()` | `s.EnabledActions()` | `s.enabledActions()` |
| Follow every outcome | `s.successors(name)` | `s.Successors(name)` | `s.successors(name)` |
| Read the state as text | `s.snapshot()` | `s.Snapshot()` | `s.snapshot()` |

Pass model parameters to the start functions in declaration order. Invalid parameters give an empty list. Disabled or unknown actions have no successors. The single-state `start` API remains available for models with one declared start. The single-result `step` API requires one branch per action name.

### Check which rule can run next

After the last rule, use `enabled(reset)` for a rule with no group bindings. It includes automatic guards, such as a queue having room. `enabled(choose, reset)` asks whether **some** outcome of `choose` lets `reset` run immediately afterwards. The check leaves the state unchanged.

In a copy of [Door choices](examples/choices.bean), change `then door = open` to `then door = shut`. Run `bean check` on your copy. The claim fails after zero steps. Both alternatives now leave the door shut, so neither lets you reset it. Restore the line and check again.

### Replay a sample

```sh
cargo run -- simulate examples/choices.bean --seed 42 --depth 10 --traces 4
cargo run -- check examples/choices.bean --coverage --check-deadlock
```

Simulation chooses a starting state and one enabled branch at each step. The defaults are seed 0, depth 100 and one trace. Each trace uses the next seed. To replay a failure, use its printed seed with the same model, Bean build, parameters and depth, and set `--traces 1`. Repeat `--check-deadlock` if you used it.

A sample can expose a safety violation. It cannot certify safety or progress. Use `check` for exhaustive exploration and temporal claims. Simulation counts visits to each branch. Exhaustive coverage counts explicit edges from reachable states. The bracketed number distinguishes branches with the same name. `--check-deadlock` adds a check for any state with no enabled action, even when the model allows a terminal state.

## Check what happens when two people work at once

Run `bean check examples/checkout_process.bean`. Bean explores 9 states and 13 transitions. In the [cashier's process](examples/checkout_process.bean), change the assertion to `assert waiting is 1`. Bean shows how the customer can leave after paying, before the cashier checks.

Each `step` runs as one action. All assignments and assertions read the state at the start of the step. An `await` condition must hold for the step to run. Use `go to email or print` to check both choices, `skip` to advance or `finish` to stop. Without a jump, the last step finishes the process. Use `cashier at email` or `cashier finished` in claims.

The [counter](examples/atomic_counter.bean) and [channel](examples/closing_channel.bean) model concurrent operations. The [tests](tests/processes.rs) compare outcomes with Rust atomics and a bounded channel.

## Check progress over time

Run `cargo run -- check examples/booking_window.bean`. [The model](examples/booking_window.bean) has three reachable states and three enabled transitions.

```bean
  until seats taken is 2,
    seats taken is at most 1
```

This is **strong until**. Every fair run must reach two bookings. The second line must hold in each state before the first full booking. A later cancellation does not restart this check. Remove `must run eventually` and Bean shows how the model can wait forever at zero. Use `check` to see a concrete run in a finite model. Use `prove` to check safety and progress for all allowed integer parameters.

To combine rules, run `cargo run -- check examples/booking_progress.bean`. [The first rule](examples/booking_progress.bean) says that if a seat keeps opening up, the room must keep filling up.

```bean
  on every run
    always eventually (seats taken is 1)
    implies always eventually (seats taken is 2)
```

Remove `must run eventually` from `reserve`. Bean shows a run that waits forever with one seat taken. This wait is called a *stutter*. A stutter counts as a step for `next`.

Use parentheses to group conditions. From tightest to loosest, the operators are `not`, `next`, `always` and `eventually` together, then `until`, `unless`, `releases`, `and`, `or`, and `implies`. In `A until B`, B must happen and A must hold up to that point. Each block checks one formula on every fair run. The same rules apply to projected states in `refine --check-liveness`. If the search exceeds `--max-states`, Bean reports an inconclusive result.

### Follow the same worker across time

[Team Progress](examples/team_progress.bean) gives each worker a fair chance to finish. Run `cargo run -- check examples/team_progress.bean`. Bean finds eight states and twelve transitions.

```bean
  on every run
    every worker in workers:
      worker.finished is 0 until always worker.finished is 1
```

The same worker must stay finished once it finishes. `every worker in workers: eventually ...` lets workers finish at different times. `eventually (every worker in workers: ...)` requires a single time when everyone meets the condition. Use `some` for at least one member. A `where` filter selects members at the point where the quantifier starts.

- `A unless B` allows B to never happen if A stays true forever. This is weak until.
- `A releases B` requires B through the first time A holds, including that instant. If A never holds, B must hold forever.
- `step (next value is greater than value)` compares a field before and after the same step. A stutter leaves it unchanged.

Bean keeps member identities for temporal checks and refinement. This can take more states. Models with only safety claims still use symmetry reduction. Remove `must run eventually` from the worker example to see a fair run that waits forever.

### Check delivery rules before you have a model

Run `cargo run -- verdict examples/delivery_signals.bean --show-proof`. Bean proves two claims in [Delivery](examples/delivery_signals.bean). Try removing the second assumption. Bean then prints a sequence of values and tells you which part repeats forever.

```bean
temporal Delivery
  signal requested
  signal sent
  signal received

  assume always (requested implies eventually sent)
  assume always (sent implies eventually received)

  prove always (requested implies eventually received)
  prove always eventually requested implies always eventually received
```

Each signal can be true or false at every instant, including the first. The first claim says that each request has a receipt now or later. The second says that if requests keep happening, receipts also keep happening. One receipt can satisfy several requests. Use a model with message IDs if you need to match individual receipts.

Declare signals before using them. Put all assumptions before the first claim. Each `prove` line must follow from the assumptions alone. Bean rejects inconsistent assumptions so a proof cannot pass just because no run is possible.

This checks propositional linear temporal logic (LTL) over infinite sequences. You can nest the operators from `on every run` and use the constants `true` and `false`. Bean searches for a repeating counterexample. `--max-states` limits the search work, with no deadline on when a signal may change. Exhausting the budget gives an inconclusive result. Signal checks run in Bean and do not export proof terms.

### Prove that every batch finishes

```sh
cargo run -- prove examples/count_forever.bean --show-proof
cargo run -- prove examples/finish_batch.bean --show-proof
cargo run -- check examples/finish_batch.bean --param size=3
```

In [Count Forever](examples/count_forever.bean), the counter never stops. Bean proves it reaches every positive goal by checking that the distance `goal - total` shrinks until the goal holds. It also checks that no rule can take the counter back below the goal.

In [Finish Every Batch](examples/finish_batch.bean), starting a job makes the running count go up. Bean checks two counts in order, called a **rank**. Starting a job reduces `waiting`. When `waiting` stays the same, finishing a job reduces `running`. Neither count can fall below zero. The same proof works for every positive batch size.

The proof depends on fairness. A weakly fair rule must run if it stays enabled. A strongly fair rule must also run if it keeps becoming enabled. Try removing `must run eventually` from the finish rule. Both commands show how a job can wait forever.

Bean searches for ranks using integer fields and differences in target comparisons. It checks `eventually`, `until`, `whenever`, `always eventually` and `eventually always`. It proves the `always` invariants first. It assumes mathematical integers and the declared scheduling rules. Generated programs still need a scheduler that meets those assumptions and numbers that fit the target language.

### Find a proof or a repeating failure

Run `cargo run -- prove examples/retry_budget.bean --show-proof`. In [Retry Budget](examples/retry_budget.bean), processing one job earns three retry tokens. Spending four tokens puts one job back in the queue. A clock can keep ticking forever.

Bean finds the sum `7 * queued + 2 * retries`. Starting a job subtracts seven and adds six. Retrying adds seven and subtracts eight. Either step reduces the sum by one. A clock tick leaves it unchanged. Bean checks that the sum cannot go below zero and that fair scheduling forces progress whenever work remains.

In a copy, change `increase retries by 3` to `increase retries by 4`. Bean finds a concrete failure.

```text
  parameters: jobs = 1
  initial: queued = 1, retries = 0, seconds = 0
  step 1: start -> queued = 0, retries = 4, seconds = 0
  step 2: retry -> queued = 1, retries = 0, seconds = 0
  repeat steps 1 through 2 forever
```

For direct progress rules, Bean looks for a fair repeating run of up to `--max-k` transitions (eight by default). With `--max-k 1` the loop is too long to see. Bean can still prove that the goal is unreachable. Starting the last job adds at least four tokens, and retrying puts a job back in the queue.

Bean accepts a weighted sum only after checking it against all allowed states and steps. The search tries up to 32 rounds over at most 32 integer fields.

Run `cargo run -- prove examples/alternating.bean --show-proof`. The [clock](examples/alternating.bean) ticks forever. Bean proves that phase one keeps coming back by checking just two groups of states. Try changing the last line.

| Last line | Result |
| --- | --- |
| `always eventually phase is 1` | Proved. Each tick switches between zero and one. Fairness makes ticks keep happening. |
| `always eventually phase is 2` | Disproved. Repeat the two ticks forever. The seconds keep changing, but they cannot affect the phase. |
| `always eventually seconds is 0` | Disproved. After the first tick, repeat steps two and three forever. Each repetition adds two seconds. |

Bean checks every rule condition and follows dependencies through updates before ignoring a changing counter in a loop. If a counter matters, Bean can still show that the same actions repeat while its value changes by a fixed amount each time. It checks every future repetition with the integer solver. The actions must remain enabled, the updates must produce the predicted values, the schedule must remain fair and the claim must still fail.

Try changing the last line to `always eventually seconds is 0` and running `prove --max-k 3`. Look for `change per repetition: seconds = 2`. Bean also checks this example written as `on every run always eventually seconds is 0`. A short prefix alone cannot establish a failure. For example, a fair reset that becomes enabled after 100 ticks can invalidate the proposed run.

Run `cargo run -- prove examples/timed_reset.bean --show-proof`. In [Timed Reset](examples/timed_reset.bean), each tick reduces the distance `limit - seconds` until the reset can run. Further ticks keep the reset enabled. Fairness ensures it eventually runs and returns the clock to zero. This works for every positive limit. Change `at least limit` to `limit` and a tick can skip the chance to reset.

To check the reset itself, run `cargo run -- prove examples/reset_event.bean --show-proof`. [Clock Reset](examples/reset_event.bean) checks both readings on the same step. The clock must reach the limit and then move backwards. Bean proves that this happens repeatedly for every positive limit.

```bean
  on every run
    always eventually (ticks is at least limit and step (next ticks is less than ticks))
```

In a copy, change `fair rule reset` to `rule reset`. Run `prove` again. Bean shows a run that keeps ticking past the limit. With `--max-k 1` the search is too short to confirm this run and the result is `inconclusive`.

A failure can also occur without a repeating pattern. Suppose a counter starts at one and doubles on each tick. Bean can disprove `eventually total is 0` by checking that the counter starts outside the target and no step from a nonzero value can reach zero.

### Wait for two conditions before uploading

Run `cargo run -- prove examples/batch_upload.bean --show-proof`. In [Batch upload](examples/batch_upload.bean), photos and notes arrive independently.

```bean
  fair rule upload
    when photos is at least size
    when notes is at least size
    set photos to 0
    set notes to 0
```

Bean proves that uploads keep happening for every positive batch size. It checks that each counter reaches its threshold and stays ready while waiting for the other. Once both are ready, fairness requires an upload.

Try adding `set notes to 0` to the photo rule and `set photos to 0` to the note rule. Bean finds a run where the arrivals alternate forever. The first two steps set up the loop. Bean checks that steps 3 and 4 can repeat forever. With `--max-k 3`, the search stops before confirming the loop and reports `inconclusive`.

### Combine time rules on an unbounded counter

Run `cargo run -- prove examples/clock.bean --show-proof`. The [clock](examples/clock.bean) alternates between two phases. This claim says that ticks keep advancing from phase one.

```bean
  on every run
    always eventually (phase is 1 and step (next ticks is greater than ticks))
```

Bean uses the same check for nested formulas and direct progress claims when a rank does not settle them. It groups states by the conditions in the claim, the guards of fair rules and alternatives in proven invariants. If those groups allow a possible failure, Bean also separates observed fields at their initial values from fields that have changed. It checks every possible step between groups, including a wait where nothing changes. All `step` tests at the same instant must hold on the same transition.

Grouping can introduce an impossible run. Before giving up, Bean tries to prove extra facts about zero, initial values and the sum of the counters. It drops a candidate if it can fail initially or after a step. It checks the remaining facts again alongside your claims.

For nested claims, Bean checks a possible failure against the original rules. It looks for one set of parameters that works for the whole run. It then checks that the loop can repeat forever, including all step tests and fairness conditions. `--max-k` limits the length of the initial steps and one loop combined. A loop that fails this check provides no evidence against the claim.

Try `cargo run -- prove examples/backoff.bean --max-k 1`. In [Backoff](examples/backoff.bean), every retry doubles the delay. Bean disproves the claim that the delay keeps dropping. The first retry takes it from 1 to 2. Bean then proves that **every** retry from a delay of at least 1 increases it. This works even when the amount of change varies.

Add this rule before `on every run` and run the same command with `--show-proof`.

```bean
  fair rule reset
    when delay is at least 100
    set delay to 1
```

Bean proves the claim for every starting delay of at least 1. It checks that the delay stays positive and that each retry below 100 reduces the distance to 100. Once the reset is enabled, fairness makes it run eventually.

In [Retry threshold](examples/retry_threshold.bean), the limit can be any positive integer. Run `cargo run -- prove examples/retry_threshold.bean --max-k 1 --show-proof`. Bean proves `always eventually step (next delay is at least limit)` by checking that every retry below the limit reduces `limit - delay`. This works because the test reads only the new delay. A comparison like `next delay is delay` needs both states.

Remove `fair` from the retry rule. Bean finds a starting delay below the limit and shows how the system can wait there forever.

Run `cargo run -- prove examples/two_clocks.bean --show-proof`. In [Two clocks](examples/two_clocks.bean), each clock must return to zero again and again.

```bean
  on every run
    (always eventually east is 0) and (always eventually west is 0)
```

Bean checks each clock separately. For example, when a possible loop keeps the east clock above zero, Bean proves that fair ticks bring it to the reset limit and a fair reset brings it back to zero. Only then can it rule out that loop.

Remove `fair` from `fair rule reset east`. With `--max-k 1` the result is `inconclusive`. With `--max-k 6` Bean shows how the east clock can grow forever while the west clock resets.

Restore `fair` and change the last line to `always eventually (east is 0 and west is 0)`. This asks both clocks to read zero at the same time, again and again. At `limit = 1`, Bean shows a five-step counterexample. Steps 2 through 5 repeat forever.

Run `cargo run -- prove examples/delayed.bean --show-proof`. In [Delayed](examples/delayed.bean), each tick copies the old value of `seconds` to `delay` and the old value of `delay` to `ready`. Bean traces `ready is 1` back through both copies. Eight groups of states suffice even though the clock can grow forever.

In [Rotation](examples/rotation.bean), the clock runs forever and a second counter cycles from 0 through 4. Run `cargo run -- prove examples/rotation.bean --show-proof`. Bean proves that phase 3 keeps coming back using five groups of states. Remove `fair` and the clock can stay at phase 0 forever.

Bean works backwards through conditional assignments and constant offsets. For example, if the next value of `ready` is `delay + 1`, then `delay is 2` predicts `ready is 3`. These tests help distinguish states. The original rules still decide which steps are possible. `--max-k` limits how many rounds Bean can spend finding tests. A successful recurrence proof covers the entire run.

Try removing `always seats taken is at least 0` from [Booking Progress](examples/booking_progress.bean). Run `prove --show-proof` on your copy. Bean distinguishes the empty room from one or two bookings and checks all three groups. Use `--max-states` to control the search budget. If a possible failure remains in the grouped states alone, the result is `inconclusive`.

### Write a proof about an infinite stream

Run `cargo run -- verdict --show-proof examples/infinite_progress.bean`. [Infinite Progress](examples/infinite_progress.bean) treats a run as a function from time to a value. Both time and the count can grow without a bound.

```bean
  law every_target_is_reached
    for any count: Nat -> Nat
    for any target: Nat
    given growing: over time t: always (count (t + 1) is greater than count t)
    then over time t: always eventually (count t is at least target)
```

The proof first shows that the count at time `n` is at least `n`. From any start time, `start + target` is a witness. Change the assumption to `is at least count t` and the proof fails. A count that stays at zero now satisfies the assumption.

`over time` starts at time zero. It uses the same temporal operators as `on every run`. For a transition, write both `count t` and `count (t + 1)`. You supply the assumptions and proof steps. Bean does not infer a stream's behavior or fairness from a separate model. Use a temporal file for automatic reasoning about Boolean signals. Automatic exploration of a concrete model still needs a finite graph.

## Larger examples

### Distributed protocol: Two-Phase Commit

From [examples/two_phase_commit.bean](examples/two_phase_commit.bean):

```bean
model Two Phase Commit
  enum TMState: init, committed, aborted
  enum RMState: working, prepared, committed, aborted

  tm: TMState = init

  group rms: rm1, rm2, rm3
    state: RMState = working

  let all prepared  = every r in rms: r.state is prepared
  let all committed = every r in rms: r.state is committed
  let all aborted   = every r in rms: r.state is aborted

  rule deliver commit (for r in rms)
    must run eventually
    if tm is committed and r.state is not committed
    then r.state = committed

  # Agreement: never one participant committed while another aborted
  never (any a in rms: a.state is committed)
    and (any b in rms: b.state is aborted)

  # Decision Permanence: once decided, nobody ever changes their mind
  once tm is committed, it stays committed
  for every r in rms: once r.state is committed, it stays committed

  # Termination: every decision eventually reaches all participants
  whenever tm is committed, eventually all committed
```

### Verified parallel code: Parallel Trees

From [examples/parallel_trees.bean](examples/parallel_trees.bean):

```bean
program Parallel Trees

  enum Tree
    leaf(val: Int)
    node(left: Tree, right: Tree)

  # Builds a balanced tree for lo..hi across CPU cores
  parallel fn range_tree(lo: Int, hi: Int) -> Tree
    if lo >= hi
      leaf(lo)
    else
      let mid = (lo + hi) / 2
      node(range_tree(lo, mid), range_tree(mid + 1, hi))

  parallel fn tree_sum(t: Tree) -> Int
    match t
      leaf(v)    => v
      node(l, r) => tree_sum(l) + tree_sum(r)

  # Proven automatically for every possible tree of any depth
  guarantee inc_adds_size_to_sum (for any t: Tree)
    tree_sum(tree_inc(t)) == tree_sum(t) + tree_size(t)

  guarantee tree_sum_equals_flatten_sum (for any t: Tree)
    tree_sum(t) == list_sum(flatten(t))
```

```sh
cargo run -- prove examples/parallel_trees.bean
cargo run --release -- run examples/parallel_trees.bean "range_tree(1, 65536) |> tree_mirror |> tree_sum" --verify-parallel
cargo run -- emit rust examples/parallel_trees.bean > trees.rs
cargo run -- emit go examples/parallel_trees.bean > trees.go
cargo run -- emit typescript examples/parallel_trees.bean > trees.ts
```

## Examples

### Verified programs & parallel algorithms (`program NAME`)

| Example | Command | Verified guarantees |
| --- | --- | --- |
| [peano.bean](examples/peano.bean) | `bean prove examples/peano.bean` | 10 Peano arithmetic guarantees (`add_comm`, `add_assoc`, `mul_comm`, `mul_distrib_left`, `to_int_add`, ...) auto-proved across 20 cases |
| [lists.bean](examples/lists.bean) | `bean prove examples/lists.bean` | 10 list guarantees (`append_assoc`, `reverse_append`, `reverse_reverse`, `sum_reverse`, `scale_append`, ...) auto-proved across 20 cases |
| [parallel_trees.bean](examples/parallel_trees.bean) | `bean prove examples/parallel_trees.bean` | 9 guarantees proving parallel `tree_sum` / `tree_size` match sequential list flatten, `mirror_involution`, and `inc_adds_size_to_sum` |
| [expr_optimizer.bean](examples/expr_optimizer.bean) | `bean prove examples/expr_optimizer.bean` | Verified constant-folding + identity + double-negation AST optimizer (`eval(simplify(e)) == eval(e)` for all ASTs) |
| [stack_compiler.bean](examples/stack_compiler.bean) | `bean prove examples/stack_compiler.bean` | Verified bytecode compiler + stack VM (`exec(compile(e), s) == Stack.push(eval(e), s)` for all expressions and stacks) |
| [boolean_algebra.bean](examples/boolean_algebra.bean) | `bean prove examples/boolean_algebra.bean` | 7 guarantees proving De Morgan's laws and Negation Normal Form preservation (`eval_prop(to_nnf(p)) == eval_prop(p)`) |
| [parallel_mapreduce.bean](examples/parallel_mapreduce.bean) | `bean prove examples/parallel_mapreduce.bean` | 8 Map-Reduce fusion and homomorphism guarantees + parallel `squares_tree` execution |

### Distributed protocols & state machines (`model NAME`)

| Example | Command | Verified properties |
| --- | --- | --- |
| [seats.bean](examples/seats.bean) | `bean check examples/seats.bean` | 3 states, 4 transitions: bounded seat count |
| [peterson.bean](examples/peterson.bean) | `bean check examples/peterson.bean` | 32 states, 64 transitions: mutual exclusion (TLC-verified) |
| [peterson_liveness.bean](examples/peterson_liveness.bean) | `bean check examples/peterson_liveness.bean` | Mutual exclusion, never gets stuck, and starvation freedom |
| [dining_philosophers.bean](examples/dining_philosophers.bean) | `bean check examples/dining_philosophers.bean` | 42 states, 103 transitions: fork exclusion, never gets stuck, and starvation freedom |
| [circuit_breaker.bean](examples/circuit_breaker.bean) | `bean check examples/circuit_breaker.bean` | 6 states, 10 transitions: threshold safety, single-probe safety, recovery liveness |
| [distributed_lock.bean](examples/distributed_lock.bean) | `bean check examples/distributed_lock.bean` | 112 states, 254 transitions: Kleppmann fencing-token storage safety and mutual lease exclusion |
| [two_phase_commit.bean](examples/two_phase_commit.bean) | `bean check examples/two_phase_commit.bean` | 54 states, 146 transitions: Agreement, Validity, decision permanence, and termination (TLC-verified) |
| [raft_election.bean](examples/raft_election.bean) | `bean check examples/raft_election.bean` | 332 states, 1,323 transitions: Election Safety, Quorum Justification, Term Monotonicity (TLC-verified) |
| [paxos.bean](examples/paxos.bean) | `bean check examples/paxos.bean --max-states 200000` | 19,519 states, 68,259 transitions: Single-Decree Paxos Consensus Agreement + ballot monotonicity |
| [mesi_cache.bean](examples/mesi_cache.bean) | `bean check examples/mesi_cache.bean` | 456 states, 2,736 transitions: SWMR, data coherence, memory coherence, and never gets stuck |
| [seats_unbounded.bean](examples/seats_unbounded.bean) | `bean prove examples/seats_unbounded.bean` | Unbounded proof for any `capacity >= 0` |
| [unbounded_bank.bean](examples/unbounded_bank.bean) | `bean prove examples/unbounded_bank.bean` | Unbounded conservation of money, non-negativity, and never gets stuck |
| [sliding_window.bean](examples/sliding_window.bean) | `bean prove examples/sliding_window.bean` | Unbounded flow-control safety, monotonicity, and never gets stuck for any `window >= 1` |
| [token_bucket.bean](examples/token_bucket.bean) | `bean prove examples/token_bucket.bean` | Unbounded rate-limiter safety and never gets stuck for any `burst >= 1, 1 <= refill <= burst` |
| [bounded_queue.bean](examples/bounded_queue.bean) | `bean prove examples/bounded_queue.bean` | Unbounded ring-buffer producer-consumer safety and never gets stuck for any `capacity >= 1` |

### Impossible theories (`examples/impossible/`)

These examples test individual models and proof attempts. A counterexample to one protocol only refutes the claim in that model.

| Theory | Command | Bean's verdict |
| --- | --- | --- |
| [cap_theorem.bean](examples/impossible/cap_theorem.bean) | `bean check examples/impossible/cap_theorem.bean` | Disproved in 3 steps (`west value = 1`, `east value = 2` under partition) |
| [two_generals.bean](examples/impossible/two_generals.bean) | `bean check examples/impossible/two_generals.bean` | Disproved in 3 steps (`ack courier captured`, Beta attacks alone) |
| [byzantine_3f.bean](examples/impossible/byzantine_3f.bean) | `bean check examples/impossible/byzantine_3f.bean` | Disproved in 6 steps (traitor Commander equivocates; loyal lieutenants split) |
| [flp_consensus.bean](examples/impossible/flp_consensus.bean) | `bean check examples/impossible/flp_consensus.bean` | Disproved in 2 steps (async delay causes conflicting wait-free decisions) |
| [pigeonhole.bean](examples/impossible/pigeonhole.bean) | `bean prove examples/impossible/pigeonhole.bean` | Refutes the universal claim with `holes = 1` in 2 steps |
| [cantor_barber.bean](examples/impossible/cantor_barber.bean) | `bean prove examples/impossible/cantor_barber.bean` | For `p = alice`, Bean reports `expected true to equal false` |
| [halting_paradox.bean](examples/impossible/halting_paradox.bean) | `bean prove examples/impossible/halting_paradox.bean` | Blocked at parse time by the structural termination checker |
| [fermat_frontier.bean](examples/impossible/fermat_frontier.bean) | `bean prove examples/impossible/fermat_frontier.bean` | Uses [infinite descent](docs/cubic-descent.md) to rule out a sum of two positive cubes equal to a third cube |

### Solved counterparts & TLA+ / Lean / Coq / Bend edges (`examples/solved/`)

| Example | Command | What it proves |
| --- | --- | --- |
| [byzantine_4nodes.bean](examples/solved/byzantine_4nodes.bean) | `bean check examples/solved/byzantine_4nodes.bean` | Solves Byzantine Generals with $n = 3f + 1 = 4$ nodes (Lamport OM1, 593 states, 1,318 transitions) |
| [cap_eventual.bean](examples/solved/cap_eventual.bean) | `bean check examples/solved/cap_eventual.bean` | Resolves CAP via AP + CRDT merge with eventual convergence liveness |
| [two_generals_fair.bean](examples/solved/two_generals_fair.bean) | `bean check examples/solved/two_generals_fair.bean` | Solves Two Generals under strong fairness on retry delivery |
| [pigeonhole_proved.bean](examples/solved/pigeonhole_proved.bean) | `bean prove examples/solved/pigeonhole_proved.bean` | Positively proves the Unbounded Pigeonhole Principle for all `holes >= 1` |
| [atomic_commit_abstract.bean](examples/solved/atomic_commit_abstract.bean) | `bean refine examples/two_phase_commit.bean examples/solved/atomic_commit_abstract.bean` | TLA+ refinement proof that Two-Phase Commit implements Abstract Atomic Commit |
| [lean_coq_bend_edges.bean](examples/solved/lean_coq_bend_edges.bean) | `bean prove --show-proof examples/solved/lean_coq_bend_edges.bean` | Proof certificates, positive impossibility proofs (`no_russell_barber`, `2a+1 != 2b`), SMT-checked `decreases` (`gcd`), relational induction (`>=`, `>`), and higher-order parallel `tree_map(f, t)` |
| [all_edges_showcase.bean](examples/solved/all_edges_showcase.bean) | `bean prove --show-proof examples/solved/all_edges_showcase.bean` | Polymorphic generics (`List<T>`, `Option<T>`, `Tree<T>`), `requires`/`ensures` contracts, multivariate polynomial ring (`gauss_sum`), `calc` proof chains, and Bend capturing lambdas (`x => x * 2 + k`) |
| [mesi_symmetric.bean](examples/solved/mesi_symmetric.bean) | `bean check examples/solved/mesi_symmetric.bean` | 4-core MESI coherence with TLA+ symmetry reduction (`symmetric group cores (1..4)`, 1,920 -> 198 states) |
| [two_lane_queue.bean](examples/solved/two_lane_queue.bean) | `bean refine examples/solved/two_lane_queue.bean examples/solved/abstract_queue.bean --map "queued = lane a + lane b"` | TLA+ refinement with custom `--map` expression proving a sharded two-lane queue with rebalancing stutters implements [abstract_queue.bean](examples/solved/abstract_queue.bean) |
| [PROOF.bean](examples/bend_v2_laws/PROOF.bean) | `bean verdict --show-proof --emit-proof-terms examples/bend_v2_laws/PROOF.bean` | Bend v2-style `LAWS.bean` / `PROOF.bean` separation, isolated proof-term kernel (`ALL PROOFS CHECK`), refinement types (`type Positive = Int where it > 0`), existential witnesses (`there is ... where ...`), single-use `unique enum` affine types, and explicit `let a, b = parallel(e1, e2)` |
| [tla_sets_and_ltl.bean](examples/solved/tla_sets_and_ltl.bean) | `bean check examples/solved/tla_sets_and_ltl.bean` | TLA+ finite `set`s (`add`/`remove`/`is in`/`size of`) + persistence (`eventually always`) and recurrence (`always eventually`) |
| [full_parity_showcase.bean](examples/solved/full_parity_showcase.bean) | `bean verdict --show-proof examples/solved/full_parity_showcase.bean` | E-Graph-free kernel (`ALL PROOFS CHECK`), indexed refinements (`InRange(lo, hi)`, `SizedList<T>(n)`), mutual structural recursion (`is_even`/`is_odd`), isolated `io fn` (`print`), and WebGPU WGSL compute shader emission (`bean emit wgsl ...`) |
| [fifo_broker.bean](examples/solved/fifo_broker.bean) | `bean refine examples/solved/fifo_broker.bean examples/solved/abstract_broker.bean --map "pending = length of jobs" --check-liveness` | TLA+ bounded FIFO `queue` (`push`/`pop`/`front of`/`length of`), conditional persistence (`whenever ..., eventually always ...`), and liveness-preserving refinement (`--check-liveness`) |

## Get a second check from Lean or Rocq

Bean checks the source and writes a proof file. **Export success only confirms the Bean check.** Run the second command to get an independent verdict from Lean 4.34. To inspect a proof for an existing program, run the following from the repository root.

```sh
cargo run -- emit lean examples/split_bill.bean > Bill.lean
lean Bill.lean
```

Bean checks its proof first. It translates the typed declarations, assumptions, witnesses and bounds into Lean. Running `lean Bill.lean` asks Lean to reconstruct the proof. Try changing both payments in the `refine` line from `1` to `2` and running Lean again. The second payment can now be too small.

To check the same program in Rocq, install Rocq and its matching standard library (tested with 9.2). This route works without Lean.

```sh
cargo run -- emit rocq examples/split_bill.bean > Bill.v
rocq compile -q Bill.v
```

Check that Rocq reports `Closed under the global context` for every theorem and recursive definition. Try changing the first payment to `2` in the generated `pose` line. Rocq rejects the altered proof.

### Count seats one row at a time

[Seat rows](examples/seat_rows.bean) starts with no seats. Each row has one more seat than the row before it.

```bean
  function seats
    takes rows: Nat
    returns Nat
    match rows
      zero => 0
      one more than previous => seats previous + (previous + 1)
```

The two branches cover every natural number. The recursive call uses the smaller number `previous`. Change it to `seats rows` and Bean rejects the function. The same match can determine the length in a return type such as `Pack Nat rows`.

```sh
cargo run -- run examples/seat_rows.bean 'seats 10'
cargo run -- verdict examples/seat_rows.bean --show-proof
cargo run -- emit lean examples/seat_rows.bean > SeatRows.lean
lean SeatRows.lean
cargo run -- emit rocq examples/seat_rows.bean > SeatRows.v
rocq compile -q SeatRows.v
```

The first command prints `55`. The second checks four laws, including `2 * seats rows is rows * (rows + 1)` for every row count. The proof checks zero and then shows how the result for one row count gives the result for the next. The last two laws use natural subtraction, which stops at zero. Returning sold seats restores the original count only if sales did not exceed capacity.

The optional exports include the checked declarations and the steps Bean found during search. Rocq checks the generated induction, indexed matches and guarded coinduction itself. Read each `Print Assumptions` result. In [Order Details](examples/dependent_orders.bean), the step `compare at key` uses Rocq's `functional_extensionality_dep` axiom to conclude two functions are equal when they agree at every key. The reference test checks this assumption explicitly.

### Check a recursive function

[Orders](examples/orders.bean) converts each item in a list. A change can turn an amount into a yes or no answer. The first law says the count stays the same for any change, even if the answer has a different type.

```bean
  law updates_keep_the_order_count<A, B>
    for any change: fn(A) -> B
    for any orders: List<A>
    then count(update(change, orders)) is count(orders)
    prove by induction on orders
```

`A` is the input type and `B` is the output type. Induction checks the empty list first. For a list with a first item, it assumes the law holds for the rest and checks that adding the first item preserves it. Two more laws check that leaving each value alone keeps the list unchanged and that two updates can be combined in order.

```sh
cargo run -- run examples/orders.bean 'count(update(x => x > 0, item(1, item(-1, empty))))'
cargo run -- verdict examples/orders.bean
cargo run -- emit lean examples/orders.bean > Orders.lean
cargo run -- emit rocq examples/orders.bean > Orders.v
```

The first command prints `2 : Int`. The next checks three laws. The last two commands write source files for optional review. To test termination, change `f_update _x_change _x_rest` to `f_update _x_change _x_orders` in `Orders.lean`. Run `lean Orders.lean`. Lean rejects the call because it uses the whole list again.

For a proof that uses earlier laws, export [Lists](examples/lists.bean) and look for `law_reverse_reverse`. The proof uses the rule for reversing two joined lists. Both checkers also handle the [stack compiler](examples/stack_compiler.bean) and [expression optimizer](examples/expr_optimizer.bean).

### Check that recursion stops

Run `bean verdict examples/recursion.bean` to check five laws, including the sum rule for every positive integer. To check [Counting](examples/recursion.bean) a second time, choose either pair of commands.

```sh
cargo run -- emit lean examples/recursion.bean > Counting.lean
lean Counting.lean

cargo run -- emit rocq examples/recursion.bean > Counting.v
rocq compile -q Counting.v
```

Inside `mutual`, `even` and `odd` call each other on the previous count. For integers, `decreases n` tells the checker what must get smaller. The common divisor example uses `decreases a + b` because either argument can change. Try replacing `total(n - 1)` with `total(n + 1)`. Bean rejects the call before exporting anything.

The external tools use the natural number `max(0, measure + 1)`. The extra one allows the last call to go from zero to a negative base case. Bean requires a nonnegative measure at the caller and a strictly smaller measure at each recursive call. An external proof can still fail if the tool cannot establish those inequalities.

For a known count and a symbolic input, the Rocq export can follow up to 24 steps with a known branch before trying the usual equation proof. For example, [Renewals](examples/renewals.bean) fixes the count at three months and leaves the rate open.

### What the exporters check

Both exporters handle pure functions over `Int`, `Bool` and enums, including generic lists, callbacks, pattern matching and structural recursion. Bean passes the case split and earlier results to Lean or Rocq. Each tool must prove the claims itself. A proof that passes in Bean can still fail if the external tool cannot reconstruct a step.

- A recursive enum may store a callback that returns the enum. It cannot store a callback that takes that same enum as input, even through a generic wrapper.
- A parallel fold calls itself on a smaller part and forwards its other arguments unchanged. Reusing an argument name for a new value does not count as forwarding it.
- The exporters check the values of parallel expressions. They do not certify scheduling, generated machine code, Bean's parser or its Rust proof kernel.
- Lean and Rocq check the equations for pure callbacks. Bean checks the single-use rule before export. Single-use enums and type parameters, IO and parallel unfolds are outside the export subset.
- Signed division and remainder use `Int.tdiv` and `Int.tmod` in Lean and `Z.quot` and `Z.rem` in Rocq. Both exports include the checks on variable divisors.

For scalar examples, [Payments](examples/callbacks.bean) checks any payment function and chooses `charge` as a witness. [Receipt](examples/receipt.bean) checks that the payment is positive before verifying the receipt.

## Write a proof one step at a time

Run `cargo run -- verdict --show-proof examples/typed_proofs.bean`. [The theory](examples/typed_proofs.bean) contains four laws. A `Pack T 1` holds exactly one item. The `single` function must produce that type for any item type `T`. The two rules for `Paired` explain how to build a proof starting at zero.

```bean
  proposition Paired : Nat -> Prop
    none : Paired 0
    two (n : Nat) (previous : Paired n) : Paired (n + 2)

  law four_is_paired
    then Paired 4
    use Paired.two 2 (Paired.two 0 Paired.none)
```

In a copy of the example, remove the last two lines. Run `cargo run -- interact copy.bean`. The symbol `⊢` marks what is left to prove. Enter `rewrite backwards same` to change `Paired m` to `Paired n`. Enter `use proof` to finish. Use `undo` to remove a step or `quit` to leave the proof unfinished. Bean prints the accepted steps and leaves your file alone.

Use `construct`, `introduce`, `apply`, `induct on`, `split on`, `simplify` and `arithmetic` for other goals. A `coinductive` proposition describes behavior that can continue forever. In the example, `coinduct with KeepsCounting keeping n where n is at least start` asks you to show that the condition holds initially and that each step preserves it.

Use spaces to apply a function to arguments. The [Rust theory checker](src/certify/native/mod.rs) checks each definition before making it available to later proofs. It checks every branch and rejects unfinished goals. It treats function equality pointwise and allows a proof to split on whether a proposition holds.

### Ask Bean to write the proof

Put `prove automatically` after the claim. In this example, a summary function takes a callback. Replacing the callback is safe because the two callbacks agree on every item.

```bean
theory Counting
  law equal_callbacks_give_equal_results
    for any Item: Type
    for any summarize: (Item -> Nat) -> Nat
    for any count: Item -> Nat
    for any tally: Item -> Nat
    given agree: for every item: Item, count item is tally item
    then summarize count is summarize tally
    prove automatically
```

In [Function Reasoning](examples/higher_order.bean), Bean finds three steps for this law.

```bean
    congruence
    compare at input1
    apply agree
```

First Bean checks that both calls use the same summary function. Then it compares the callbacks on an arbitrary input and applies the agreement for that input. Agreement on just one example would leave the law open. Rocq uses the `functional_extensionality_dep` axiom to turn agreement on every input into equality of functions.

To check a Rocq export without functional extensionality, run the [callback example](examples/callback_agreement.bean).

```sh
cargo run -- emit rocq examples/callback_agreement.bean --no-funext > target/Callbacks.v &&
rocq compile -q target/Callbacks.v
```

Expect three lines saying `Closed under the global context`. Bean can prove that a wrapper passes its input straight through and that two callbacks are equal through a chain of assignments. If you only need equal prices, state the result for each item.

```bean
    given same_price: for every item: Item, listed item is charged item
    then for every item: Item, discount (listed item) is discount (charged item)
    prove automatically
```

With `--no-funext`, Bean disables `compare at` and keeps the original claim. Try exporting `examples/higher_order.bean` with that flag. Its first law asks for equality of the functions themselves from agreement on every input. Bean stops without emitting a file body. The flag controls this one axiom. Check Rocq's `Print Assumptions` output for the full list.

In [Comparing reports](examples/reports.bean), the report reads two counts. Bean opens the definition and checks just those two calls. For an unknown report function, the second law asks the caller for evidence that equal counts give equal reports.

When a proof really does use functional extensionality, choose how to handle it in Rocq.

| Rocq export | What a caller needs |
| --- | --- |
| `--no-funext` | Bean must find a proof without functional extensionality. |
| `--funext-premise` | The caller supplies functional extensionality as an argument to each theorem that needs it. |
| Default | The generated file imports the Rocq axiom if the proof uses `compare at`. |

```sh
cargo run -- emit rocq examples/higher_order.bean --funext-premise > target/Conditional.v &&
rocq compile -q target/Conditional.v
```

Read the types printed by `Check` after the section closes. Four of the five theorems take an extra argument. The theorem about two calls inside a larger call needs no such argument. `Closed under the global context` means the file uses no global axioms for that theorem. The caller must still supply every premise shown in its type.

In [Dependent Equality](examples/dependent_equality.bean), the type `Record first` ties a record to its key. To reuse that record as a `Record second`, Bean needs evidence that the keys are equal. It can follow a chain of equalities and update facts that refer to the record.

Try the [indexed packing example](examples/automatic.bean) to see how Bean builds a two-item box and a proof that six items can be paired. The final law combines all three techniques. Bean uses equal keys to pack a signed record and proves that two scoring callbacks give the same review. Inspect the steps, save them and check them again with search limited to one attempt.

```sh
cargo run -- verdict --show-proof examples/automatic.bean
cargo run -- emit bean examples/automatic.bean > target/packing-proof.bean &&
cargo run -- replay examples/automatic.bean target/packing-proof.bean --search-budget 1
```

Bean checks each generated step using the same rules as handwritten proofs. Automatic search uses local facts, earlier verified laws and built-in rules. It never calls an external helper. If a witness fails its condition, Bean tries other constructors and other field values. It can split a deep proof into short steps. For example, `apply Even.add_two 198` reduces `Even 200` to `Even 198`. A field used in a later field's type or in the result index must be supplied explicitly. Constructor attempts share the search budget. If search stops, supply a missing step by hand and use `prove automatically` for the remaining goal.

### Build a large witness in steps

Run `cargo run -- emit bean examples/large_package.bean`. The [package law](examples/large_package.bean) asks for 150 items with the order number first. Bean starts with `choose using Package.add 149 order`. That leaves one field open. Bean proves that the first item is correct for **any** remaining package of length 149, then builds one such package. Both proofs are required. The saved proof contains short constructor steps, so the complete package can exceed the parser's nesting limit.

In [Shipping labels](examples/shipping_labels.bean), the order number is inside 150 layers of packaging. The first step, `choose through Parcel.wrap 149`, removes one layer from the goal and keeps the requirement on the inner label. Bean repeats this until it can choose the actual order number. The second law computes the next order number with `choose order + 1`.

```sh
cargo run -- emit bean examples/shipping_labels.bean > target/labels.bean &&
cargo run -- replay examples/shipping_labels.bean target/labels.bean --search-budget 1
```

### Prove a claim by following the alternatives

Use `tautology` for constructive reasoning with `and`, `or`, `implies`, `True` and `False`. Write `paid implies False` for the negation of `paid`. Other propositions act as indivisible facts. Bean checks the steps it finds and saves them with `emit bean`. Search obeys `--search-budget` and `--timeout-ms`.

[Follow a payment proof](docs/parity/trace.md) to see how to inspect a script, remove one payment method and find the missing case.

### Reuse proof steps

Run `cargo run -- verdict examples/tactics.bean --show-proof`. In [Reusable Proofs](examples/tactics.bean), the same three steps prove both a receipt and a refund.

```bean
  tactic follow first second evidence
    apply $second
    apply $first
    use $evidence
```

In the refund law, `using follow review transfer request` asks Bean to apply the transfer rule, then the review rule, then the original request. Each argument must be a single name. Define tactics before using them. They can call earlier tactics and expand only inside proofs. Bean checks the expanded steps and limits expansion to 100,000 steps.

```bean
  tactic pick_side
    first that works
      try
        left
        assumption
      try
        right
        assumption
```

For a goal such as `paid or invited`, `using pick_side` tries to prove payment first. If that fails, it starts again with the original goal and tries the invitation. Here `first that works` requires an attempt to finish the goal. You can also enter `using pick_side` in `bean interact`.

In [Tactic choices](examples/tactic_choices.bean), `first that applies` accepts the first attempt that runs successfully. Later steps finish its remaining goals. Use `if possible` to try a block once. If a step fails, Bean restores the original goal and facts. A checked counterexample still fails the law.

Run `cargo run -- verdict --all --show-proof examples/tactic_choices.bean`. In `paid_and_packed`, the first attempt uses the payment proof twice. The second attempt starts again with both parts of the claim and leaves packing for the final step.

### Teach Bean how to search

Run `cargo run -- verdict examples/proof_search.bean --show-proof`. This [delivery example](examples/proof_search.bean) needs a receipt, a dispatch rule and a delivery rule. One tactic can find a different chain of evidence for each goal.

```bean
  tactic follow_facts
    search
      assumption
      both
      left
      right
      apply any fact
```

Bean tries the steps in order. If a step opens several goals, it must close them all. A dead end sends it back to the last choice. It checks the resulting proof again, and `--show-proof` prints the steps it used.

| Search rule | What Bean tries |
| --- | --- |
| `introduce` | Give the next input or assumption a fresh name, such as `input1`. |
| `take apart any fact` | Open a `there is` fact, unpack an `and` fact, or prove the goal separately for both sides of an `or` fact. |
| `apply any fact` | Apply each local implication or universal rule to the goal. |
| `apply any law` | Try earlier checked laws, starting with the most recent. |
| `choose any value` | Try values and functions suggested by the claim, known facts and numeric bounds, then try local names. |
| `try every number` | Try natural numbers in order, skipping ranges that Bean can rule out. Check each choice against the goal. |
| `rewrite any equality` | Use each local equality in either direction. |
| `compare functions` | Compare functions on a fresh input or use a pointwise fact inside a call. |
| `use equal indices` | Use a known equality to match the type of a value to the required type. |
| `build a value` | Use constructors, available inputs and the requested indices to build a value or proof. |
| `try induction` | Try a natural number and a function that matches on an input. Check both the zero case and the next number. |

[Square garden](examples/plugins/square_garden.bean) asks a helper to count tiles. You can try it without installing the helper.

```sh
cargo run -- verdict examples/plugins/square_garden.bean --offline --show-proof
cargo run -- emit bean examples/plugins/square_garden.bean --offline
cargo run -- emit helper examples/plugins/square_garden.bean --offline
```

The saved proof uses `prove by induction on side using tiles`. The reusable helper contains `try induction`, so it can also work with other names and functions. If the automatic step fails, write out the two cases as in [Seat rows](examples/seat_rows.bean).

You can add individual steps such as `arithmetic` or `apply deliver`. Bean skips cycles and tries up to 4,096 steps per search by default. A branch can use the whole budget. Try the same proof with two budgets.

```sh
cargo run -- verdict examples/proof_search.bean --search-budget 1
cargo run -- verdict examples/proof_search.bean --search-budget 10000
```

The first command reports `inconclusive` and exits with an error. The second verifies all three laws. Bean starts with short proofs and doubles the depth when a branch needs more steps. Each pass shares the same budget and deadline. This lets Bean try a later rule even when the first rule can run forever.

### Check every input combination

Run `bean emit bean examples/gates.bean`. The [alarm law](examples/gates.bean) uses `check every combination of front, back`. Each signal is low or high. The saved proof has four cases that Bean can replay. Only use finite enums without fields. Each combination takes one search attempt. A single step accepts at most 32 inputs.

### Check the rest of a theory when search stops

```sh
cargo build --locked --offline
target/debug/bean verdict --all examples/proof_search.bean --offline --search-budget 12
```

With twelve attempts per search, Bean leaves `delivered_and_logged` open and verifies the other two laws. The report ends with `2 verified, 1 unverified, 0 disproved`. Only verified laws can support later proofs. If a later proof calls an unverified law, Bean reports the missing name.

Use the process exit code in CI. These codes apply to `verdict --all` on a `theory` file.

| Code | Meaning |
| --- | --- |
| 0 | All laws passed. |
| 1 | Bean could not complete the report, for example because an import failed. |
| 2 | At least one law remains unverified and none was disproved. Check for exhausted budgets, missing helpers or invalid proof steps. |
| 3 | Bean checked a counterexample to at least one law. Other laws may still be open. |

Failed text reports go to standard error. Only code 0 passes the check. The default `verdict` still stops at the first failure. Export requires every proof to pass.

For live checks, start `bean editor examples/gates.bean`. After each save, send a larger positive integer on its own line, starting at 1. Bean rereads the theory and imports offline. It returns one JSON line with the revision and either a report or an error. It can skip superseded revisions. Only display replies for the latest edit.

For a single report, run `cargo run -- verdict --all --json examples/tactic_choices.bean`. Codes 0, 2 and 3 write one JSON object to standard output. Each law includes its name, status, file, original declaration line, failure reason or `null`, and an optional trace populated by `--show-proof`. Code 1 reports an error on standard error. A broken import names its importer and line. Follow the file chain to find an import cycle or fix a stale path.

Use `cargo run -- format examples/tactic_choices.bean` to preview a small whitespace change. Bean removes trailing spaces and tabs, uses LF line endings and terminates the last line. It preserves comments, indentation on nonblank lines and line numbers. The source stays untouched. Add `--check` to fail when the file needs formatting. Formatting does not verify claims.

For an open law, add explicit steps or give search more attempts. Once the proof passes, save the steps and replay them against the current theory without repeating the search.

```sh
target/debug/bean emit bean examples/proof_search.bean --offline --search-budget 10000 > target/delivery-proof.bean &&
target/debug/bean replay examples/proof_search.bean target/delivery-proof.bean --offline --search-budget 1
```

Expect `ALL PROOFS CHECK (replayed 3 laws)`. Changing a statement or removing a required step invalidates the saved proof.

### Search without an attempt limit or deadline

[Repeated checks](examples/repeated_checks.bean) has a rule that can keep replacing `current` with `step current`. Run the following to see Bean find the two steps `rewrite stable` and `assumption`.

```sh
cargo run -- verdict examples/repeated_checks.bean --show-proof --search-budget unlimited --timeout-ms unlimited
```

| Option | Default | What `unlimited` changes |
| --- | --- | --- |
| `--search-budget` | 4,096 attempts per proof search or higher-order argument search | Removes the attempt limit. For natural number witnesses, `choose any value` also tries numbers after its usual suggestions. |
| `--timeout-ms` | 30,000 milliseconds per search or external helper call | Removes the deadline, including for native plugins and their hosts. |

**With both limits off, a search or helper can run forever.** Keep a deadline in CI. For example, `--search-budget unlimited --timeout-ms 2000` gives each search two seconds. Bean checks the clock between attempts and before accepting a result. A single expensive step can overrun the deadline.

A search stops when it finds a checked proof or a confirmed counterexample, or when it exhausts the available rules. Removing both limits leaves the proof rules, arithmetic solver and term reduction limits in place. Bean can still report `inconclusive`. Models use `--max-states` and `--max-k` separately.

### Find the inputs that break a law

Save this as `stock.bean` and run `cargo run -- verdict stock.bean --offline`.

```bean
theory Checkout
  law keep_one_spare
    for any stock: Nat
    for any ordered: Nat
    given enough: ordered is at most stock
    given minimum: ordered is at least 250
    then ordered + 1 is at most stock
    ask checkout
```

Bean reports `counterexample: stock = 250, ordered = 250`. Filling the order leaves nothing on the shelf. Change the first condition to `given enough: ordered is less than stock` and the proof passes.

When a search runs out of rules, Bean tries to find values for natural numbers (`Nat`) and propositions (`Prop`, either `True` or `False`). It checks every assumption and the original claim with those values. A failed proof branch alone cannot disprove a law. The same check applies to `solve`, `decide`, `arithmetic` and a successful plugin process that returns no steps. If Bean cannot confirm a proof or a counterexample, it reports `inconclusive` and blocks export.

### Check what follows from matching labels

Run `cargo run -- verdict --all examples/parcel_tracking.bean --offline`. Bean checks [five parcel rules](examples/parcel_tracking.bean) without running an external prover. The [optional cross-checks](#optional-cross-checks) run the exported proofs through Lean and Rocq. Both must accept all five laws and reject the first law when the link between the second and third parcels is removed.

If two names refer to the same parcel, looking up either name must give the same label. The reverse can fail. Try this in a separate theory.

```bean
theory Label lookup
  law matching_labels_identify_the_parcel
    for any Parcel: Type
    for any Label: Type
    for any label: Parcel -> Label
    for any first: Parcel
    for any second: Parcel
    given matching: label first is label second
    then first is second
    solve
```

Bean gives two different parcels the same label. In the counterexample, `label(0) = 0` and `label(1) = 0`. The numbers stand for example parcels and labels. Bean checks that the table satisfies every assumption and makes the original claim false.

`solve` can follow nested calls, compare several arguments, and combine equality with arithmetic and logical conditions. It handles functions whose inputs are natural numbers or values of abstract types and whose output is one of those types or a proposition. A function that takes another function or whose return type depends on its input needs other proof steps.

### Find a number that works

Run `cargo run -- emit bean examples/plugins/tickets.bean --offline`. In [Ticket sales](examples/plugins/tickets.bean), Bean fills in the missing choices.

| Claim | What Bean chooses |
| --- | --- |
| Packs contain three tickets each. Reserve more than 100 tickets and at most 102. | `choose 34` |
| The next ticket must be greater than the last and at most one higher. | `choose last + 1` |
| Split nine tickets between adults and children, with twice as many adults. | `choose 6` followed by `choose 3` |

Bean solves the constraints on consecutive `there is` declarations for natural numbers together. It checks each choice against the full claim. In a copy of the example, change 102 to 101. Bean can rule out every pack count. If the solver proposes a value that fails the check, Bean keeps searching. Running out of choices alone leaves the result `inconclusive`.

In [Square layout](examples/square_layout.bean), can you arrange 289 tiles in a square? Run `cargo run -- emit bean examples/square_layout.bean --search-budget 2`. Bean finds `choose 17` and checks it with `by definition`. Change 289 to 290 in a copy. Bean reports `no natural number satisfies the conditions`. A side of 17 uses 289 tiles and a side of 18 needs 324. Every larger square needs even more tiles.

Bean finds the ranges that can work for one unknown natural number. Use natural constants, `+`, `-` and `*` on either side of a comparison. Combine comparisons with `and` or `or`. Subtraction stops at zero, so `3 - 5` is zero. Both `choose any value` and `try every number` use these ranges.

### Find a formula that works at every size

In [Adding a border](examples/plugins/border.bean), one new row and one new column meet at a single corner. How many tiles do they add?

```bean
  law extra_tiles
    for any width: Nat
    for any height: Nat
    then there is extra: Nat, width * height + extra is (width + 1) * (height + 1)
    ask layout
```

Run `cargo run -- emit bean examples/plugins/border.bean --offline`. Bean expands the product, cancels the old area and writes `choose 1 + width + height`. It checks that formula in the original equation. Drop the 1 from the saved proof and `verdict` rejects it.

In [Comparing areas](examples/plugins/squares.bean), Bean proves that `width * width + height * height` is at least `2 * width * height`. The difference is the square of the gap between the sides. The second law proves the two-dimensional Cauchy–Schwarz inequality.

Bean can split a polynomial into squares and terms that are nonnegative for natural inputs. It uses exact fractions and up to 16 distinct products as the basis for the squares. For two inputs it can also check both orders, or check zero and positive inputs separately. For quadratic expressions with up to three inputs, it can repeat these splits up to 32 times. Each branch must pass. The Lean and Rocq exports can use square identities. Some case splits still need manual proof steps in those tools.

### Check shapes with whole-number sides

Run `cargo run -- verdict examples/solved/whole_numbers.bean --offline --show-proof`.
The [four laws](examples/solved/whole_numbers.bean) cover a square's diagonal, the golden rectangle, doubling a cube's volume and maximizing the volume of a box.

```bean
  law the_diagonal_falls_between_whole_numbers
    for any side: Nat
    for any diagonal: Nat
    given solid: side is greater than 0
    then diagonal * diagonal is not 2 * side * side
    solve
```

Divide both lengths by their greatest common divisor. The equation would still hold, but the only solution modulo 3 has both remainders zero. That would make both reduced lengths divisible by 3. Change the 2 to 4 and Bean finds `side = 1, diagonal = 2`.

Bean tries primes below 100 for two-input equations where the remaining terms all have the same total degree. A premise must rule out the all-zero solution. The Lean and Rocq exporters can reconstruct direct two-input proofs with primes up to 7 by induction on the sum of the inputs.

For the volume law, Bean checks all six orders of three lengths. In each order it writes the lengths as the smallest length, that length plus a gap, and the same sum plus another gap. If the expanded difference has only nonnegative terms in every order, the inequality holds even when lengths tie.

### Check a claim about cubes

Run `cargo run -- verdict examples/solved/three_cubes.bean --offline --show-proof`.
In [Three cubes](examples/solved/three_cubes.bean), the proof ends with two lines.

```bean
    then cube small + cube large is not cube target
    by descent
```

A solution would give a smaller solution, forever. Positive integers cannot keep decreasing forever. The native rule checks the algebra and residue cases for this argument. `solve` can also find it. Change `small is greater than 0` to `small is at least 0` and Bean reports `small = 0, large = 1, target = 1`.

See [the proof and its trust boundary](docs/cubic-descent.md). Lean and Rocq can check the [six ring identities](examples/solved/cubic_identities.bean) independently. The complete descent uses a trusted Bean rule and only supports native replay.

### Prove that one more game is impossible

In [Tournament](examples/plugins/tournament.bean) every pair of players meets twice. Run `cargo run -- verdict examples/plugins/tournament.bean --offline --show-proof`.

```bean
  law count_the_players
    then there is count: Nat, count * count - count is 1722
    ask layout

  law one_extra_game_is_impossible
    for any count: Nat
    then count * count - count is not 1723
    solve
```

Bean finds 42 players. With 43 players the schedule already needs 1,806 games. Bean proves that no player count gives exactly 1,723 games. Change the second law to `is not 1722` and Bean reports `counterexample: count = 42`. The Lean and Rocq exports include the case split at 42.

For expressions that change direction, Bean checks where the difference between consecutive values changes sign. It then uses binary search on each increasing or decreasing range. This method supports polynomials up to degree 16 with at most 128 pieces per expression. Polynomial coefficients use exact integers. The finite points where Bean splits a range must fit signed 128-bit arithmetic. If Bean cannot justify a split, it tries other rules.

In a `theory`, decimal natural numbers can have up to 1,620 significant digits. Try replacing 289 in [Square layout](examples/square_layout.bean) with `340282366920938463463374607431768211456`. Bean finds `choose 18446744073709551616` and checks the square. The numeric limits of generated programs and native plugins are unchanged.

### Find several numbers together

[Garden layout](examples/plugins/garden_layout.bean) asks whether 80 metres of fence can surround a rectangular garden of 391 square metres. Run `cargo run -- emit bean examples/plugins/garden_layout.bean --offline`. Look for `choose 17` and `choose 23`. Change 391 to 392 in a copy and Bean rules out every pair of whole numbers.

The fence gives Bean a bound. Since `width + length is 40`, neither dimension can exceed 40. Bean splits the ranges and skips any group of pairs that cannot satisfy the conditions. This works with sums, products, natural subtraction, comparisons, `and` and `or`. The bound must hold for every possible answer. For example, a product of zero leaves one factor free to be any number.

What if you know only the area? Run `cargo run -- emit bean examples/plugins/packaging.bean --offline`. For 391 boxes, Bean finds 17 rows of 23. Both factors must be positive, so neither can exceed 391. Change 391 to 397 and Bean rules out every layout with more than one row and more columns than rows. The second law finds a rectangle with sides 5 and 12 and a diagonal of 13. Neither side can exceed 13.

The last law in [Packaging](examples/plugins/packaging.bean) proves that every such layout for 391 boxes has 17 rows. Change `then rows is 17` to `then rows is 18` to see `counterexample: rows = 17, columns = 23`. For Lean and Rocq, Bean splits the proof into cases. At least one factor must be 19 or smaller because 20 times 20 exceeds 391. Bean generates this split for products below 1,024 to keep each branch to at most 32 cases.

This arithmetic check visits at most 10,000 groups per call. If a bound is missing, an intermediate value overflows or the check reaches its limit, Bean can still try other proof rules. It reports `inconclusive` if it cannot prove or refute the claim.

### Prove a pattern for every size

Run `cargo run -- verdict examples/plugins/remainders.bean --offline`. The first law asks whether two square boards can ever leave three spare tiles when you pack the tiles in groups of four.

```bean
  law two_squares_never_leave_three_tiles
    for any width: Nat
    for any height: Nat
    for any groups: Nat
    then width * width + height * height is not 4 * groups + 3
    solve
```

A square leaves zero or one tile. Two squares together can leave zero, one or two. That rules out three for every board size. Change `+ 3` to `+ 2` and Bean reports `width = 1, height = 1, groups = 0`.

The next laws show how two equations can rule each other out. For example, if a square leaves one tile after packing groups of four, its side cannot be even. Bean checks the same remainder for each occurrence of a variable across the assumptions and the claim. It considers both alternatives of an `or`. For an equation such as `x - y is z`, it allows both `z is 0` and `x is y + z` because natural subtraction stops at zero.

Bean tries divisors from 2 through 64 and checks up to 4,096 combinations per divisor. Multiples of the divisor have remainder zero, so Bean can skip their factors. The Lean and Rocq exports can replay supported splits with up to 128 combinations. When the rule cannot settle a claim, Bean can try progressively larger ranges for a concrete answer. Missing an answer in those ranges never proves impossibility.

When there are too many combinations, Bean can still compare sets of possible remainders. For example, each product `x * (x + 1)` is even. A sum of sixteen such products cannot be odd. Bean checks each product separately and combines its possible remainders with the running sum. Disjoint sets rule out equality. Overlapping sets alone cannot prove a solution exists.

### Share proofs between files

To share tactics, functions and laws, put imports directly under the theory header.

```bean
theory Reuse Shared Rules
  import "proof_search.bean"
  import "dependent_table.bean"
```

Run `cargo run -- verdict examples/share_proofs.bean`. Bean checks [the combined theory](examples/share_proofs.bean) and all imported laws, seven in total. Imports resolve relative to the importing file. Bean loads each file once and rejects cycles. Lean export includes the steps found by search.

### Check a theory when a plugin is missing

In [Order updates](examples/plugins/order_updates.bean), two proofs end with `ask orders`. You can solve them without installing the plugin or collecting any previous answers.

```sh
mkdir -p target
cargo run -- verdict examples/plugins/order_updates.bean --offline --show-proof
cargo run -- emit helper examples/plugins/order_updates.bean --offline > target/orders.bean
cargo run -- verdict examples/plugins/order_updates.bean --plugin orders=target/orders.bean
```

The first command finds a proof for each request using Bean's own rules. The second saves the rules and checks both requests again with discovery disabled. The third uses the saved helper. Remove `given dispatch: paid implies sent` and the first proof stays open.

Try `cargo run -- emit bean examples/plugins/delivered_orders.bean --offline` to see the seven steps Bean found for [Delivered orders](examples/plugins/delivered_orders.bean). It opens the receipt, gets the order ID and splits the payment and shipment facts. It uses that same ID to prove delivery. Change the tracking rule to `shipped id implies delivered (id + 1)` and the proof stays open.

Run `cargo run -- emit bean examples/plugins/returns.bean --offline` to see a proof with two possible receipts. In [Returns](examples/plugins/returns.bean), a customer can ship a return or hand it to the store. Each receipt supplies its own ID. The step `take apart receipt as parcel or visit` opens two goals. Prove the first with `parcel`, then the second with `visit`. A proof that handles only mailed returns fails.

In [Pickup](examples/plugins/pickup.bean), the notice says `ready (locker order)`. To prove `there is box: Nat, ready box`, Bean tries `choose locker order`. It can also build a function from an equation. For example, `issue count is count + 1` suggests `choose fun input1 => input1 + 1`. Every choice must have the right type and satisfy the whole claim.

```sh
cargo run -- emit bean examples/plugins/pickup.bean --offline
cargo run -- emit helper examples/plugins/pickup.bean --offline > target/pickup.bean
cargo run -- verdict examples/plugins/pickup.bean --plugin pickup=target/pickup.bean --show-proof
```

In a copy of the example, change `+ 1` to `+ 4` and run the last command on that copy. The saved helper uses `choose any value` to compute the new answers. If a plugin supplies a value that Bean cannot reconstruct, `emit helper` tries the original choice and verifies the helper again before saving it.

`--offline` rejects executable plugins. Bean uses any supplied Bean helpers as written and searches only for missing ones. The usual search budget and timeout apply. Without this flag, an unknown helper name remains an error. To save the exact proof steps, use `emit bean --offline`.

### Write a proof helper in Bean

Run `cargo run -- verdict examples/plugins/acceptance.bean --show-proof`. [Acceptance](examples/plugins/acceptance.bean) imports [reuse.bean](examples/plugins/reuse.bean) directly under its theory header.

```bean
theory Acceptance
  import "reuse.bean"
```

The helper splits a pair of goals with `both`, then uses `apply any law` to find the proof for each order. Rename `law accept` to `law approve` and run the command again. The helper finds the renamed law. Run `cargo run -- emit bean examples/plugins/acceptance.bean` to see the exact steps in a standalone proof.

You can also put the `helper` block inside a theory before its first use. Imports only load Bean source. Bean rejects duplicate helper names. To choose the helper on the command line, leave out its import and pass `--plugin`.

```sh
cargo run -- verdict examples/plugins/receipt.bean --plugin matching_fact=examples/plugins/matching_fact.bean --show-proof
```

The [receipt law](examples/plugins/receipt.bean) ends with `ask matching_fact`. The [helper](examples/plugins/matching_fact.bean) finds the receipt using `assumption`. A helper can choose different rules for each new goal.

```bean
helper matching_fact
  for any goal
    assumption
  for both
    both
  for either
    left
    right
  for any goal
    apply any fact
```

For `paid and sent`, `both` opens two goals. For `paid or invited`, Bean tries the left side first. A failed choice restores the original goal. You can also use `for an equality`, `for a witness` and `for an implication`.

A plugin path ending in `.bean` loads rules as data. The helper name must match the registered name. Bean checks all branches, including unused ones. Rules cannot run programs, call helpers or add assumptions. The normal proof checker replays the steps before accepting a law.

### Ask an external helper for proof steps

```sh
mkdir -p target
rustc --edition 2021 examples/plugins/matching_fact.rs -o target/matching_fact
cargo run -- verdict examples/plugins/receipt.bean --plugin matching_fact=target/matching_fact --show-proof
```

In the [receipt law](examples/plugins/receipt.bean), `ask matching_fact` sends the current goal to the [helper](examples/plugins/matching_fact.rs). Bean writes the local facts and the goal to standard input as UTF-8 and closes the stream.

```text
  paid : Prop
  receipt : paid
⊢ paid
```

The helper prints `use receipt`. Return one ordinary proof step per line on standard output and exit successfully. Bean rejects declarations, missing steps, extra steps and calls to other helpers. It checks every step against the original goal before accepting the proof. `emit lean` writes the checked steps into the export.

Only register executables you trust. They run with your permissions outside a sandbox. Bean limits each output stream to 1 MiB. On timeout it stops the helper and discards any answer. On Unix it also stops children in the same process group. Imported proofs can also call registered helpers. A theory can name a helper but cannot supply its path.

### Ask Z3 or cvc5 for numbers

Use an existing solver executable with the same [garden example](examples/plugins/garden_layout.bean). Pick the command for a solver you have installed.

```sh
cargo run -- emit bean examples/plugins/garden_layout.bean \
  --plugin layout="$(command -v z3)" --plugin-protocol layout=z3
cargo run -- emit bean examples/plugins/garden_layout.bean \
  --plugin layout="$(command -v cvc5)" --plugin-protocol layout=cvc5
```

Both commands produce `choose 17`, `choose 23` and `solve`. Save the output in a file to [replay it without the solver](#save-a-proof-and-check-it-without-the-helper). The standard Bean build needs neither solver.

Bean sends an SMT-LIB 2 query for one or more `there is ...: Nat` declarations. The arithmetic condition can use the requested numbers and constants. It cannot depend on an unspecified input. Subtraction stops at zero. Use `--plugin-protocol layout=smtlib` for another trusted solver that reads standard input with no arguments and supports `QF_NIA` and `get-value`.

Bean checks the numbers against the original claim. An incomplete answer or a wrong number blocks export. An `unsat` or `unknown` reply supplies no proof. Bean must independently rule out every answer or report `inconclusive`. The usual plugin timeout, output limits and `--offline` restrictions apply.

### Use a native library

A shared library can suggest proof steps through [Bean's C interface](include/bean_plugin.h). On Linux, build the [example](examples/plugins/matching_fact.c) and check a receipt.

```sh
cargo build --offline
cc -std=c11 -Iinclude -shared -fPIC examples/plugins/matching_fact.c -o target/matching_fact.so
./target/debug/bean verdict examples/plugins/receipt.bean --plugin matching_fact=target/matching_fact.so --show-proof
```

Look for `ask matching_fact found: use receipt`. Use `emit helper` in place of `verdict` and omit `--show-proof` to save a reusable search rule.

For the [Go version](examples/plugins/matching_fact.go), enable cgo and run `go build -buildmode=c-shared -o target/matching_fact.so examples/plugins/matching_fact.go` instead of the C compiler command. The same Bean command works with either library.

Bean recognizes `.so`, `.dylib` and `.dll` files. Build the library for the operating system and CPU of the [worker](#use-a-library-built-for-another-cpu). The entry point `bean_prove_v1` gets the same UTF-8 request as an executable. Write the reply into Bean's buffer and return the byte count. Return zero for no suggestion or a negative number for an error. Keep diagnostics on standard error.

**Load only trusted libraries.** A separate worker loads the library for each request with your permissions. Bean rejects a failed worker's output and checks each proposed step itself. The worker does not sandbox native code. `--offline` blocks native libraries and other executables.

### Call an existing C function

On Linux with glibc, try the system math library on [Tile count](examples/plugins/tile_count.bean). The library already exports `sqrt`.

```sh
cargo run -- verdict examples/plugins/tile_count.bean --show-proof \
  --plugin layout="$(cc -print-file-name=libm.so.6)" --plugin-entry layout=sqrt:f64
```

Look for `choose 17 → by definition`. Bean passes 289 to `sqrt`, then checks that 17 times 17 equals 289 using natural numbers. A rounded answer must pass that same check. To run the example without any library, use `cargo run -- verdict examples/plugins/tile_count.bean --offline`.

Use `--plugin-entry NAME=SYMBOL:TYPE` with the exact C signature from the library's header. **An incorrect signature can crash the worker or cause undefined behavior.** Bean cannot infer it from the symbol name.

| Type | C signature | What the function receives and returns |
| --- | --- | --- |
| `bean` | As in [bean_plugin.h](include/bean_plugin.h) | Read a goal and write proof steps to a buffer. You can choose a different symbol name. |
| `callback` | `bean_callback_plugin` in [bean_plugin.h](include/bean_plugin.h) | Read a goal and send the reply in chunks through the supplied writer. |
| `text` | `const char *f(const char *)` | Read a NUL-terminated UTF-8 goal. Return a borrowed NUL-terminated string of proof steps or `NULL` for no suggestion. The string must remain valid until Bean copies it. |
| `u64` | `uint64_t f(uint64_t)` | Read the literal on either side of a natural number equation. Return the proposed witness. |
| `f64` | `double f(double)` | Same as `u64`. The input must convert exactly and the result must be a finite whole number in the `u64` range. |

Numeric functions handle goals such as `there is side: Nat, side * side is 289`. Bean checks the proposed value with `by definition`.

### Send proof steps through a callback

On Linux, build the [receipt helper](examples/plugins/stream_receipt.c). It sends `use ` and `receipt` in separate calls.

```sh
mkdir -p target
cc -std=c11 -Iinclude -shared -fPIC examples/plugins/stream_receipt.c -o target/receipt.so
cargo run -- verdict examples/plugins/receipt.bean --show-proof \
  --plugin matching_fact=target/receipt.so --plugin-entry matching_fact=stream_receipt:callback
```

Call `write(context, data, len)` serially with the original context. The writer joins the bytes exactly as sent. Put a newline between proof steps. Finish all writes before returning and keep no pointers. Return zero on success. A write error, a reply over 1 MiB or a nonzero plugin result discards the entire reply. Bean checks the complete UTF-8 proof after the worker exits.

On x86-64, use `sysv64/` for System V or `win64/` for Microsoft x64 before the function name, for example `--plugin-entry matching_fact=sysv64/stream_receipt:callback` on x86-64 Linux. The prefix selects the entry point's calling convention. The writer always uses the host C convention. Omit the prefix for the default C convention. The operating system must still be able to load the library. Selecting `win64/` on Linux does not load Windows DLLs.

### Call a function with several numeric arguments

On Linux with glibc, try [Screen size](examples/plugins/diagonal.bean). The system function `hypot` takes two doubles and returns a double.

```sh
cargo run -- emit bean examples/plugins/diagonal.bean \
  --plugin measure="$(cc -print-file-name=libm.so.6)" \
  --plugin-entry 'measure=hypot(f64,f64):f64'
```

The law asks for `diagonal * diagonal is diagonal_squared 12 5`. Bean sends the two literal arguments in order. It checks the answer `13` by evaluating the Bean definition of `diagonal_squared`. Use `--offline` alone to solve the same law without loading the library.

Use `NAME=SYMBOL(INPUTS):OUTPUT` for a fixed C signature with one or more numeric inputs and one numeric result. You can mix `u8`, `u16`, `u32`, `u64`, `i8`, `i16`, `i32`, `i64`, `f32` and `f64`. Inputs must be natural number literals that fit the declared types exactly. The result must be a natural number that fits `u64`.

Bean directly calls functions with one or two arguments when all arguments and the result are the same type, either `u64` or `f64`. Other numeric signatures use `libffi.so.8` in the worker on x86-64 or little-endian ARM64 Linux. For other calling conventions, structures or different callback signatures, use an adapter or [run a compatible host](#run-a-helper-through-its-own-runtime).

### Use a library built for another CPU

With `--plugin-worker`, the local verifier checks the proof and a separate Bean executable loads the library. Use a worker built from the same revision as the verifier. On x86-64 Linux you can run an ARM64 worker through QEMU. Set `QEMU_LD_PREFIX` to your ARM64 Linux filesystem root containing the loader and libraries. Install the Rust ARM64 target, QEMU user-mode tools and an ARM64 cross compiler before running these commands.

```sh
export CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_LINKER=aarch64-linux-gnu-gcc
cargo build --offline --target aarch64-unknown-linux-gnu
aarch64-linux-gnu-gcc -Iinclude -shared -fPIC examples/plugins/stream_receipt.c -o target/receipt-arm64.so
cargo run -- verdict examples/plugins/receipt.bean --show-proof \
  --plugin matching_fact=target/receipt-arm64.so \
  --plugin-worker matching_fact=target/aarch64-unknown-linux-gnu/debug/bean \
  --plugin-host matching_fact=qemu-aarch64 \
  --plugin-entry matching_fact=stream_receipt:callback
```

Look for `use receipt`. The host receives any `--host-arg` values before the worker path. Omit `--plugin-host` if the operating system can run the worker directly. The worker must be able to read the library at its absolute path. Use only trusted workers and hosts. `--offline` blocks them. You can save the result with `emit bean` and replay it without the worker.

### Call a Python module or compiled extension

With Python 3.9 or later on your path, try the [Python helper](examples/plugins/matching_fact.py).

```sh
cargo run -- verdict examples/plugins/receipt.bean --show-proof \
  --plugin matching_fact=examples/plugins/matching_fact.py --plugin-protocol matching_fact=python
```

You can also supply a compiled CPython extension that matches your `python3` interpreter. Export `prove(goal)` and return proof text or a list of strings with one step per item. Bean also accepts an async function. Python runs with `-I -B`, so it skips the user site and the helper directory on the import path and writes no bytecode cache. Only run trusted code. Python has your permissions. Bean checks the steps before accepting them.

### Call a Node module or native addon

With `node` on your path, try the [JavaScript helper](examples/plugins/matching_fact.mjs).

```sh
cargo run -- verdict examples/plugins/receipt.bean --show-proof \
  --plugin matching_fact=examples/plugins/matching_fact.mjs --plugin-protocol matching_fact=node
```

Look for `use receipt`. You can replace the module with a CommonJS file (`.cjs`) or a compiled Node-API addon (`.node`) for your platform. Export a function named `prove`. It receives the goal as a string and returns proof text or a list of strings with one step per item. It can also return a promise. Send diagnostics to standard error.

Use only trusted modules. Node runs with your permissions. Bean applies the plugin timeout, limits the reply to 1 MiB and checks each step. Use `emit bean` to save a proof and `replay` to check it on a machine without Node.

### Run a compiled helper without installing a runtime

Build the WebAssembly edition of Bean to run WASI Preview 1 command modules. The optional build includes Wasmi and its WASI library. It uses a separate Cargo manifest so the standard build still works offline with an empty package cache.

```sh
cargo build --locked --manifest-path wasm/Cargo.toml
rustup target add wasm32-wasip1
rustc --target wasm32-wasip1 -O examples/plugins/matching_fact.rs -o wasm/target/receipt.wasm
wasm/target/debug/bean verdict examples/plugins/receipt.bean \
  --plugin matching_fact=wasm/target/receipt.wasm --show-proof
```

Look for `use receipt` in the proof. Only the machine compiling the helper needs the Rust WASI target. You can copy the compiled module to another machine with the WebAssembly edition of Bean.

Bean starts a fresh worker for each request. The module reads the goal from standard input and writes proof steps to standard output. It gets no host environment variables or preopened directories. Bean limits the module to 16 MiB, linear memory to 64 MiB and the table to 100,000 entries. The usual plugin deadline, output limits and proof checks apply. `--offline` rejects executable modules. Use `emit helper` to save checked Bean rules for offline use.

Use trusted modules. An explicit `--plugin-host` takes precedence and runs outside the embedded interpreter. Other binary formats still need a compatible host that speaks the Bean proof protocol.

### Run a helper through its own runtime

With Lean 4.34 installed, run the [Lean helper](examples/plugins/MatchingFact.lean) directly through Lean.

```sh
cargo run -- verdict examples/plugins/receipt.bean \
  --plugin matching_fact=examples/plugins/MatchingFact.lean \
  --plugin-host matching_fact=lean \
  --host-arg matching_fact=--run --show-proof
```

Bean runs `lean --run` followed by the absolute path to the helper. For a Java helper in a runnable JAR, use its path with `--plugin`, set `--plugin-host matching_fact=java` and pass `--host-arg matching_fact=-jar`. Repeat `--host-arg` once per argument. Bean passes each value literally, in order, before the file path.

Only use hosts and files you trust. The host must understand the file format and the helper must read a Bean goal and print Bean proof steps. Bean checks those steps even if the host exits successfully. A `.bean` helper cannot have a host. `--offline` rejects all executable helpers, including hosted ones.

### Save a proof and check it without the helper

```sh
mkdir -p target
cargo run -- emit bean examples/plugins/receipt.bean --plugin matching_fact=examples/plugins/matching_fact.bean > target/receipt.bean
cargo run -- replay examples/plugins/receipt.bean target/receipt.bean
cargo run -- verdict target/receipt.bean
```

Open `target/receipt.bean`. The last line is now `assumption`. Bean includes imported declarations, expands tactics and saves the steps that solved each search or helper request. It checks the result again without helpers before writing it. A native plugin needs its host only when generating the steps.

Use `replay` in CI to check the saved proof against the current theory. Expect `ALL PROOFS CHECK (replayed 1 law)`. Changes to definitions, assumptions or claims require a new export. You can edit comments and proof steps in the original file without invalidating the saved proof. Use `verdict` on the saved file alone when you only need to check the claims in that file.

### Reuse a helper on a new claim

```sh
mkdir -p target
cargo run -- emit helper examples/plugins/receipt.bean --plugin matching_fact=examples/plugins/matching_fact.bean > target/offline.bean
cargo run -- verdict examples/plugins/shipping.bean --plugin matching_fact=target/offline.bean --show-proof
```

Open `target/offline.bean`. Only `assumption` was needed for the receipt. In [Shipping](examples/plugins/shipping.bean), the same rule finds the fact named `tracking`. Remove that fact and the proof stays open.

`emit helper` collects steps from successful calls and generalizes them where possible. For example, `apply dispatch` becomes `apply any fact` for a local implication or `apply any law` for a checked law. Bean runs the theory again with the new rules and writes the file only if those calls still succeed. Every new claim gets its own proof check.

When several helpers are missing, `emit helper --offline` writes one theory containing their rules. Save it as `helpers.bean` beside the original theory and add `import "helpers.bean"` under the header. You can also supply several `--plugin NAME=PATH` arguments to export rules from multiple registered helpers.

To try this with Lean installed, use the three plugin options from the Lean example above. The resulting Bean helper runs without Lean. This captures strategies used in the example. Other plugin behavior can still require the original host.

### Work backward from a goal

Run `cargo run -- verdict examples/proof_steps.bean --show-proof`. In [Proof Steps](examples/proof_steps.bean), the first law needs to show that a message was saved.

```bean
    given delivery: for every n: Nat, sent n implies received n
    given storage: for every n: Nat, received n implies saved n
    given dispatched: sent message
    then saved message
    apply storage
    apply delivery
    use dispatched
```

Bean infers that `n` is `message`. The first step changes the goal to `received message`. The next changes it to `sent message`, which is exactly what `dispatched` proves. If the conclusion leaves an argument unknown, supply it explicitly, as in `apply storage message`.

| Step | What to prove next |
| --- | --- |
| `substitute first` | Use an equality to replace `first` in the goal and dependent facts. |
| `congruence` | For `label a is label b`, prove `a is b`. The result type must be independent of that argument. |
| `transitivity copy` | Prove two equalities with `copy` in the middle. |
| `clear receipt` | Continue without the unused fact. Bean rejects this if another fact or the goal still needs it. |
| `prove false` | Derive a contradiction from the current facts. |
| `suffices enough: CLAIM` | In the indented block, finish the current goal using `enough`. Then prove the claim without assuming it. |
| `all goals` | Run the indented proof on every remaining goal in this block. Each must close. Use explicit `case` blocks for induction. |

### Keep two counters in sync

In [Paired Counters](examples/paired_counters.bean), each step sends one message and saves one message. Run `bean verdict examples/paired_counters.bean --show-proof` to see what the first law requires.

```bean
  law every_message_is_saved
    for any start: Nat
    then InSync start start
    coinduct with InSync keeping sent saved where sent is saved
    introduce sent saved same
    both
    use same
    arithmetic
    by definition
```

The `keeping` line names the counters and states the rule they must keep. `both` splits the step into two checks. `use same` proves that the counts agree now. `arithmetic` proves that adding one to each keeps them equal. Finally, `by definition` checks the starting counts. Change `saved + 1` to `saved + 2` in the step and Bean rejects the proof.

The second law uses `generalize same` before induction. This moves the fact named `same` and any facts that depend on it back into the goal. Each case can then use `introduce same` to get the version of that fact for its count.

Coinduction supports one constructor with one or more typed state variables, including enums. Each condition and each next state must depend only on those variables. The proof must cover every next state.

### Reuse a function for numbers and types

In [Reusable Values](examples/universes.bean), `keep` takes a type and a value of that type. The level `u` can change with each call.

```bean
  universe u

  function keep
    takes A: Type u
    takes value: A
    returns A
    value
```

```sh
bean run examples/universes.bean 'keep Nat 42'
bean run examples/universes.bean 'keep Type Nat'
bean type examples/universes.bean 'fun A: Type u => fun B: Type v => A -> B'
```

The first call returns `42`. The second returns `Nat`. The last command prints a type ending in `Type (max u v)`. That level is large enough for both the input type and the output type.

`Type` means `Type 0`. Each universe belongs to the next one, so `Type u` has type `Type (u + 1)`. Declare each level on its own line. A proof must work for every choice of its levels. Bean rejects `Type u is Type v` when `u` and `v` are independent.

Bean infers levels from explicit type and type-family arguments. It handles natural offsets and maxima. It cannot infer arbitrary constraints from a maximum alone.

### Check two counts in one type

[Review Queue](examples/review_queue.bean) keeps separate counts for orders and issues. In `Review Order Issue orders issues`, the first two arguments say what the queue holds. The last two say how many entries of each kind it holds.

```sh
bean verdict examples/review_queue.bean
bean run examples/review_queue.bean 'swap Nat Nat 1 1 example_queue'
```

The first command proves three laws, including that swapping twice restores the queue. The second prints `Review.add 0 1 42 (Review.flag 0 0 7 Review.empty)`. Try replacing `Review.flag n m order` with `Review.flag m n order` in the definition of `swap`. Bean rejects the function even though the example queue has equal counts.

Data and inductive propositions can take multiple parameters and indices. A later index can depend on an earlier one. Recursive fields must be direct children with the same type parameters. For induction, give each index a distinct variable that does not occur in the type parameters.

### Leave out arguments Bean can infer

```sh
cargo run -- type examples/inferred_calls.bean 'read_entry example_entry'
cargo run -- type examples/inferred_calls.bean 'sample (fun n => Fin.last n) 3'
cargo run -- run examples/inferred_calls.bean 'twice (fun n => n + 1) 40'
```

Both type queries return `Fin 4`, the type of numbers from zero through three. The last command prints `42`. In [Inferred Calls](examples/inferred_calls.bean), the last argument tells Bean what kind of input the callback receives.

```bean
  function twice
    infer T: Type u
    takes change: T -> T
    takes item: T
    returns T
    change (change item)
```

Put `infer` before explicit parameters in a theory function or law. Bean matches argument types and the expected result to fill in missing types or values. For example, `read_entry` gets the key type, the value type for each key and the key itself from one entry. Bean checks the completed call, including recursive calls. If the context gives no input type for a lambda, write it out as `fun n: Nat => n + 1`.

In [Table Lookup](examples/dependent_table.bean), the callback takes a row and then a column. The type `Cell column row` uses them in the opposite order. Bean tracks both names, infers the missing function and checks the result.

```sh
cargo run -- type examples/dependent_table.bean 'read_cell (fun x => fun y => Fin.last (x + 2 * y)) 2 4'
```

The result is `Fin 11`. Bean can also use later arguments to resolve earlier ones. Bean tries direct matches and constant results, then compares the calls together before trying subsets of arguments. When fitting numeric sizes, it ignores inputs that never change across calls. For example, if only the last of 16 inputs changes, three calls can reveal that the size is twice that input plus one. Bean checks the candidate against all available equations.

Run `cargo run -- verdict examples/inferred_sizes.bean --show-proof`. In [Numbered tickets](examples/inferred_sizes.bean), the three arguments have types `Fin 1`, `Fin 3` and `Fin 5`. Bean infers that `Ticket n` can be `Fin (2 * n + 1)`. It can try a constant plus a weighted sum of several natural-number indices when it has enough observations. It checks the completed call against every argument. Change both occurrences of `Fin.last 4` to `Fin.last 5` and the sizes no longer fit this rule. Bean reports `inconclusive`.

Run `cargo run -- verdict examples/square_slots.bean --show-proof`. In [Square storage](examples/square_slots.bean), the sizes are 1, 2 and 5 for side lengths 0, 1 and 2. Bean finds `Fin (n * n + 1)`. It can compare matching fields in nested types and try squares and products of two indices with nonnegative integer weights. A fit gives a candidate for this call. The samples alone cannot determine what you intended for every other input.

Run `cargo run -- verdict examples/cube_slots.bean --show-proof`. In [Cube storage](examples/cube_slots.bean), the ticket determines the first side length. Bean uses that length to compare the four boxes and infer `Fin (n * n * n + 1)`. It tries increasing polynomial degrees while there are enough observations for the coefficients and checks the result against the complete call.

Bean also checks decreasing sizes. With inputs 0, 1 and 2, the sizes 7, 5 and 3 suggest `7 - 2 * used`. This rule needs at least three distinct inputs and must agree with every observation. Natural subtraction stops at zero.

### Infer a type from several callbacks

In [Pricing rules](examples/pricing_rules.bean), `Ticket` depends on a price function and a user count. Bean tries applying the function to the count and checks the inferred type `Fin (price users + 1)` against both quotes.

```sh
cargo run -- type examples/pricing_rules.bean 'quote (fun x => Fin.last (x + 1)) (fun y => Fin.last (2 * y)) 6'
```

Expect `Quotes (Fin 8) (Fin 13)`. With six users, the two prices are 7 and 12. Each ticket also allows zero.

The order of two price rules matters. Doubling 6 and adding 1 gives 13. Adding 1 first gives 14. Bean uses both calls to infer which function runs first.

```sh
cargo run -- type examples/pricing_rules.bean 'combined (fun x => Fin.last (2 * x + 1)) (fun y => Fin.last (2 * (y + 1))) 6'
```

Expect `Quotes (Fin 14) (Fin 15)`. The inferred type is `Fin (outer (inner users) + 1)`.

Run `cargo run -- verdict examples/readers.bean --show-proof`. In [Storage plans](examples/readers.bean), each plan offers two more slots than the previous one. The result type depends on both the plan and the user count.

```bean
    infer Slots: Nat -> Nat -> Type
    takes basic: for every users: Nat, Slots 0 users
    takes plus: for every users: Nat, Slots 1 users
    takes premium: for every users: Nat, Slots 2 users
```

Bean compares all three callbacks, even when each uses a different name for its input. At 10 users, the three types are `Fin 12`, `Fin 14` and `Fin 16`. A callback's local input can affect the inferred type only through an argument of `Slots`.

To keep the callbacks for later, run `cargo run -- verdict examples/plan_functions.bean --show-proof`. In [Plan functions](examples/plan_functions.bean), `Plan 0`, `Plan 1` and `Plan 2` each describe a whole function. Bean compares their input and result types together. It checks the inferred type against all three functions before accepting the call.

### Choose the missing argument for one call

Run `cargo run -- verdict examples/remaining_tickets.bean --show-proof`. In [Remaining tickets](examples/remaining_tickets.bean), the first ticket has three choices and the second has two. When the arithmetic patterns fail, Bean tries previously defined functions with the required type. Here it finds `remaining`, which returns `Fin (3 - used)`.

If several named functions fit, Bean reports `inconclusive`. Put `explicit` before the function name and supply all its `infer` arguments first. Other calls can still use inference.

```bean
explicit collect remaining (Fin.last 2) (Fin.last 1)
```

You can also supply a function directly, as in `explicit collect (fun n => Fin (4 - n)) (Fin.last 3) (Fin.last 2)`. Bean checks every argument in both forms.

### Let the key choose the type

[Keyed Records](examples/keyed_records.bean) defines a record where each key selects the type of its value. `Value` is a function that takes a key and returns a type. The key can have any declared type.

```bean
  data Record (Key : Type u) (Value : Key -> Type v) : Key -> Type (max u v)
    save (key : Key) (value : Value key) : Record Key Value key
```

```sh
cargo run -- verdict examples/keyed_records.bean
cargo run -- run examples/keyed_records.bean 'read_record Nat (fun k: Nat => Fin (k + 1)) 3 (Record.save 3 (Fin.last 3))'
```

The first command checks four laws. The second returns `Fin.last 3`. Change only the last argument to `Fin.last 4`. Bean rejects the call because key 3 requires a value of type `Fin 4` and the replacement has type `Fin 5`.

The same example uses `Saved Key Value key value` to index a proposition by both a key and a value of type `Value key`. Induction replaces both indices together. A function can also return a lambda that builds a dependent pair. Bean checks its body against the declared result type.

### Check both ways to get approval

Run `bean verdict --show-proof examples/approval.bean`. In [Approval](examples/approval.bean), someone who paid or has an invitation can enter. The first proof uses `solve` to check the possible combinations of facts. The second spells out the two cases.

```bean
    split on route
    case inl payment
      use ticket payment
    case inr invitation
      use guest invitation
```

`inl` selects the left side of “or” and `inr` selects the right. Remove the invitation case and Bean reports an open goal. The third law uses `by contradiction as possible` to give the opposite of the claim a name. The next steps must prove `False` from that assumption.

### Check a value whose type depends on a key

In [Order Details](examples/dependent_orders.bean), each key selects a type. The lookup must return a value of that type. A dependent pair keeps the key and its value together.

```bean
  function remember
    takes Key: Type u
    takes Value: Key -> Type u
    takes lookup: for every key: Key, Value key
    takes key: Key
    returns pair k: Key, Value k
    pack key with lookup key
```

Use `bean type` to see the inferred type. The first command prints `(n : Nat) → Fin (n + 1)`. The second prints a pair type whose second component depends on its first.

```sh
cargo run -- type examples/dependent_orders.bean 'fun n: Nat => Fin.last n'
cargo run -- type examples/dependent_orders.bean 'remember Nat (fun k: Nat => Fin (k + 1)) (fun k: Nat => Fin.last k) 4'
cargo run -- verdict examples/dependent_orders.bean
```

Try replacing `lookup key` in the last line of the function with `key`. Bean reports that it expected `Value key` and received `Key`. Use `for every x: T, ...` for a dependent function or a universal claim. Use `there is x: T, ...` to ask for a witness. Parentheses let you nest these expressions.

| Proof step | What to do next |
| --- | --- |
| `have positive: limit is at least 1` | Indent a proof of this fact. Use `positive` in later steps. |
| `choose limit` | Prove that this witness meets the condition. |
| `choose using Package.add 149 order` | Prove the condition for any final field, then build a value of that field's type. |
| `choose through Parcel.wrap 149` | Find an inner parcel that meets the condition after wrapping it. |
| `take apart available as limit room` | Use the witness `limit` and its proof `room`. |
| `both`, `left`, `right` | Prove both parts of an AND, or select a side of an OR. |
| `compare at key` | Prove that two functions agree at an arbitrary key. |
| `consider count is 0 as empty` | Handle `case pos` and `case neg` separately. |
| `rewrite same in detail` | Replace equal terms inside the named fact. |
| `specialize bound n` | Apply a general fact to a specific value. |

You can also use `show`, `change to`, `unfold`, `split branches`, `symmetry`, `simplify all`, `decide` and `solve` in a proof or in `bean interact`. Bean checks each completed proof. `arithmetic` handles linear constraints, natural subtraction and polynomial identities. Bean treats equal products as one unknown. If expanding a product would exceed 256 terms or factors, it keeps that expression as an unknown. This can leave a claim unproved.

### Read the first item without an empty case

[First Item](examples/first_item.bean) includes the length in the type. The input must contain `n + 1` items, so it always has a first item.

```bean
  function first
    takes T: Type u
    takes n: Nat
    takes items: Pack T (n + 1)
    returns T
    match items
      Pack.add _ item _ => item
```

```sh
cargo run -- run examples/first_item.bean "first Nat 0 (Pack.add 0 42 Pack.empty)"
cargo run -- run examples/first_item.bean "first Nat 0 Pack.empty"
```

The first command prints `42`. The second fails type checking. For a pack of arbitrary length, the recursive `count` function needs both branches. Its proof uses `case empty` and `case add` to check each constructor separately. Try removing the empty branch to see the missing case.

To try these steps interactively, remove the last four lines in a copy of the file. Run `cargo run -- interact copy.bean` and enter those lines one at a time. Bean indents the first proof step after each `case` and prints the lines you can paste back into the file.

For a theory, `run` checks the laws and reduces the expression in Rust without performing IO. Theory functions are separate from the Rust, Go and TypeScript generators.

### Prove a bound for any group size

Run `cargo run -- prove examples/token_handoff.bean`. [Token Handoff](examples/token_handoff.bean) starts with one token holder and any number of idle workers. Each rule changes the states of the workers it names. Everyone else stays in the same state.

```bean
  rule deliver
    sending and idle become idle and holding

  always at most 1 in holding or sending
```

Try shortening the claim to `always at most 1 in holding`. Delivering a token increases the number of holders, so checking each rule in isolation is insufficient. Bean works backward from two holders to find the combinations of workers that could lead to a violation. [Bean checks](src/certify/population/search.rs) that no starting group contains any of those combinations, that the rules cannot reach them from outside that set, and that excluding them proves the claim.

Change the output of `deliver` to `holding and holding`. Bean finds a group that breaks the rule and replays the steps before reporting the failure.

```text
  initial: idle = 1, holding = 1
  step 1: send -> idle = 1, sending = 1
  step 2: deliver -> holding = 2
```

### Check several rules in one file

[Readers and Writers](examples/readers_writers.bean) lets two workers read together or one worker write alone.

```bean
  rule begin reading
    ready and idle become reading and reading

  rule finish reading
    reading and reading become ready and idle

  always at most 1 in writing
  always at most 2 in reading
  never reading and writing together
```

Each occurrence names a distinct worker. For example, `reading and reading` requires two readers. `--show-proof` lists the combinations the proof excludes. `--max-states` limits the number of patterns in the backward search. Reaching that limit gives an inconclusive result.

```sh
cargo run -- check examples/readers_writers.bean --param workers=4
cargo run -- prove examples/readers_writers.bean --show-proof
cargo run -- emit typescript examples/readers_writers.bean > workers.ts
```

The first command checks just four workers using Bean's finite checker, without Lean. It visits three states and four transitions. The second proves all three claims for every group size from one upward. The third checks the all-sizes proof before generating a module. Use `rust` or `go` for the other targets.

```ts
import { State } from "./workers";

const readers = State.start(1000)?.step("begin reading");
readers?.value("reading");       // 2
readers?.step("begin writing");  // undefined while readers are active
```

Generated modules use signed 32-bit counts and reject group sizes smaller than the starting group. The proof covers the population rules. The generated code is tested separately.

### Prove that every job finishes

[Finish Jobs](examples/drain_jobs.bean) lets jobs finish alone or in pairs. A rule marked `must run eventually` cannot wait forever if it stays enabled. This is weak fairness.

```bean
  rule finish
    must run eventually
    running becomes done

  eventually everyone stays done
```

```sh
cargo run -- check examples/drain_jobs.bean --param jobs=6
cargo run -- prove examples/drain_jobs.bean --show-proof
```

The first command explores 28 states and 57 transitions. The second proves the claim for every positive number of jobs. Bean assigns two units of work to a waiting job, one to a running job and zero to a finished job. [Bean checks](src/certify/population/progress.rs) that every rule that changes the state counts reduces the total. A heartbeat such as `running becomes running` can leave the counts unchanged. Each unfinished state still needs a fair rule that moves a single job out of that state.

Try these changes separately in a copy of the example and run `prove` again.

| Change | Result |
| --- | --- |
| Remove `must run eventually` from `finish`. | One job starts and can wait forever. |
| Add a rule named `retry` with `running becomes waiting`. | One job can repeat `start` and `retry` forever. The finish rule keeps becoming disabled. |
| Add a rule named `heartbeat` with `running becomes running`. | Every job still finishes under the original fairness rules. |

If the proof fails, Bean searches for a group size and a fair run that breaks the claim. Use `--max-k` to limit the number of steps in the search, including one pass through a loop. The default is eight. The retry loop needs two steps, so `--max-k 1` gives `inconclusive` and blocks code generation. You can replay a reported group size with `check --param jobs=1`. Generated modules leave fair scheduling to the caller.

## Run a batch with a system graphics driver

Pipe signed 32-bit integers separated by spaces or newlines into a function in [Batch](examples/batch.bean). Bean loads the driver at runtime. You can build and check proofs without a graphics SDK.

| Platform | Default for `bean gpu` | Driver requirement |
| --- | --- | --- |
| Linux | `egl` | Headless EGL 1.5 and OpenGL ES 3.1 compute. Use `--backend opencl` to select an installed OpenCL driver instead. |
| macOS | `opencl` | The system OpenCL framework. Apple has deprecated OpenCL. |
| Windows | `opencl` | System OpenCL loader and an OpenCL 1.2 device driver. |

```sh
echo '2 3 4' | cargo run -- gpu examples/batch.bean map double
echo '2 3 4' | cargo run -- gpu examples/batch.bean reduce product
```

The first command prints `4 6 8`. The second prints `24`. A reduction combines adjacent pairs and carries an unmatched value forward. For operations that depend on order this can give a different result from a left-to-right fold.

Bean checks the calls on the CPU and rejects signed 32-bit overflow in intermediate results, including conditions. It then dispatches the shader and compares results before printing them. The device name appears on stderr. OpenCL looks for a GPU first, then tries the default device, which may be a CPU. `llvmpipe` means Mesa ran the shader in software. This comparison checks the supplied inputs only. EGL accepts up to 4,194,240 values. OpenCL limits depend on device memory and the 32-bit input count.

Use `bean emit wgsl examples/batch.bean`, `bean emit metal examples/batch.bean` or `bean emit cuda examples/batch.bean` to write shader source without opening a graphics device. External callers must check input conditions and keep intermediate results in the signed 32-bit range.

Metal and CUDA kernels take a signed integer input buffer, a separate output buffer and an unsigned 32-bit element count, in that order. A map writes one output per input. A reduction combines adjacent pairs and carries the last item forward for an odd count. Repeat with the smaller buffer until one item remains. See the [Metal driver](tests/reference/metal.swift).

Run `bash tests/metal.sh` on macOS with Swift and a Metal device. For CUDA, run `cargo build --locked` and `python3 tests/reference/cuda.py` with NVIDIA NVRTC 12 available. Set `NVRTC_LIBRARY` to the library path if needed. This compiles five kernels to PTX without executing them.

## What the checks cover

| Reference | What you can check in Bean | Limits |
| --- | --- | --- |
| Lean 4 | Universe-polymorphic functions, dependent pairs and indices, higher-order pattern matching, interactive proofs and programmable proof search | Inference is incomplete. Bean runs its own helpers. Lean plugins still need a Lean host. The Rust kernel has no whole-kernel soundness proof. |
| Coq / Rocq | Contracts, witness search, rewriting, induction, mutual and measured recursion, shared Bean tactic libraries | Bean exports programs and theories. Rocq may need extra proof steps or assumptions. Native Rocq plugins require a compatible host. |
| [Bend 2](https://bend-lang.com/) | Separate laws, proof replay, single-use values, CPU parallelism, native map and reduce, WGSL export | Direct compute needs a compatible EGL or OpenCL driver. Kernels accept selected pure scalar functions. |
| TLA+ / TLC | Propositional LTL, finite graphs, fairness, refinement, population bounds, ranks and nested temporal proofs over unbounded integers | Concrete exploration requires finite graphs. Rank search and predicate abstraction can be inconclusive. |

General higher-order unification and unrestricted infinite-state verification are undecidable. A larger [search budget](#teach-bean-how-to-search) can resolve a particular case. If a plugin fails to start, check its [runtime](#run-a-helper-through-its-own-runtime) or remove the executable plugin options and try `--offline`.

Function proofs assume input refinements and `requires`. Generated calls check those conditions. External callers must still supply well-formed data and callbacks. See [numeric limits](#divide-a-refund) before choosing a target.

## Run the tests

Run `bash tests/checkout.sh` to build and test the current Git commit in a second checkout with an empty Cargo cache. See [linked test evidence](docs/parity/map.md#record-linked-rust-tests) for per-case results.

Run `cargo test --offline` for the Rust and CLI suites. The CLI tests exercise theory checking, evaluation, type queries, population proofs and source exports with an empty `PATH`.

Run `cargo test --offline --test cli equality_agrees` to compare 144 laws with every possible pattern of equality between `x`, `y`, `f x` and `f y`. Four distinct values suffice because each law observes only those four terms. The check fails if any law stays open or receives the wrong verdict.

Run `cargo test --offline --test squares` to check 2,839 generated inequalities through the CLI. This suite fails on any unresolved verdict. It evaluates every reported counterexample and compares the results with independent algebraic checks or direct evaluation on small inputs.

Run `bash tests/native.sh` with Rust and a C compiler to check native libraries, worker failures, rejected proofs and offline reuse. With Go and cgo available, the script also compares the Go and C helpers.

Run `bash tests/node.sh` with Node.js, its headers and a C compiler to test a compiled Node-API addon, CommonJS, async modules and offline replay. Set `NODE_INCLUDE_DIR` to the directory containing `node_api.h` if the headers are installed separately.

Run `bash tests/python.sh` with Python 3.9 or later, its development headers and a C compiler. It builds a CPython extension and checks source, async and offline proofs.

Run `bash tests/native-arm64.sh` on an Apple silicon Mac or an ARM64 Linux machine. The script checks the CPU, Rust host and executable architecture before testing the CLI, native libraries, callbacks and offline theory examples. Use a native terminal on macOS. A Rosetta shell or an Intel build fails the architecture check. Linux also requires glibc and `libffi.so.8` for mixed numeric arguments. The manual [Native ARM64 verification](.github/workflows/native-arm64.yml) workflow covers Linux.

For emulation, run `bash tests/arm64.sh` with the [ARM64 worker setup](#use-a-library-built-for-another-cpu) and ARM64 `libffi.so.8` in the guest filesystem. It compares two ways to send proof steps and rejects a wrong numeric answer under QEMU.

Run `bash tests/solvers.sh` with Z3 and cvc5 on `PATH` to check both SMT-LIB interfaces and replay their answers offline.

Run `bash tests/wasm.sh` after installing the `wasm32-wasip1` Rust target to test WebAssembly helpers, offline replay and failure handling.

Run `bash tests/webgpu.sh` for the default compute driver. Use `bash tests/webgpu.sh opencl` or `bash tests/webgpu.sh egl` to test a specific driver. These tests clear `PATH` for each call to Bean. The optional `bash tests/reference/compare_gpu.sh` also runs exported WGSL in Deno 2 for comparison.

### Optional cross-checks

Run `TLA2TOOLS_JAR=/path/to/tla2tools.jar bash tests/parity.sh` for the Rust tests, offline proof replay, reference comparisons and generated targets. See the [checklist](docs/parity.md) for tool versions and separate graphics checks.

`tests/certified.sh` uses Lean and the target compilers to validate generated files. Bean, Lean 4, Rocq and Bend 2 each check [two proofs](tests/reference/AddZero.bean). They must accept `x` for `x + 0` and the pair `(x, 0)` for a sum of `x`. They must reject the replacements `0` and `(x, 1)` respectively. The proof comparison checks ticket reuse, the count for ten rows and the recursive step against Bend 2. It also exports theories offline and compiles the results with Rocq and its standard library. The TLC comparisons require Java and a local `tla2tools.jar`. The generation tests require Rust, Go, Node.js and `tsc`.

```sh
bash tests/certified.sh
bash tests/reference/compare_gpu.sh
bash tests/generated.sh
bash tests/reference/compare_proofs.sh
TLA2TOOLS_JAR=/path/to/tla2tools.jar node tests/reference/compare.mjs
TLA2TOOLS_JAR=/path/to/tla2tools.jar node tests/reference/compare_distributed.mjs
TLA2TOOLS_JAR=/path/to/tla2tools.jar node tests/reference/compare_choices.mjs
```
