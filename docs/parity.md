# Compare Bean with Lean, Rocq, Bend 2 and TLC

Use the [work list](parity/README.md) to find the requirements and the [full parity plan](parity-plan.md) for release criteria. Each check below covers a specific comparison.

Start in the repository root. For a quick check, run the focused tests with Rust alone.

```sh
cargo test --locked --offline --test construction --test higher_order --test dependent_equality --test parallel_tickets --test single_use_callbacks --test generic_matches --test parallel_payments --test templates --test function_laws --test counterexamples --test queues
```

To run the current set of comparisons, put the reference tools on your path and run the [comparison script](../tests/parity.sh). This script does not check inventory completeness or authorize a full parity claim.

```sh
TLA2TOOLS_JAR=/path/to/tla2tools.jar bash tests/parity.sh
```

The comparison uses Bash, Rust, Go, Node.js, TypeScript, Java, TLC, Lean, Rocq with its standard library and Bend 2. Versions tested on x86-64 Linux include Lean 4.34.0, Rocq 9.2, Bend 2.0.40, TLA+ Tools v1.7.4 (TLC 2.19) and TypeScript 5.9.3. Bean's standard Rust build has no external crates. The reference tools are only needed for comparisons.

## What a passing run establishes

Each checked box covers the behavior in that row. The open items below track differences that still matter when moving a project to Bean.

### Lean 4 and Rocq

- [x] **Replay constructive logic.** [Eleven laws](../examples/propositional.bean) use `tautology`. The [tests](../tests/propositional.rs) check explicit steps, altered scripts, search limits, false claims and claims that require a classical case split. [Follow one verdict](parity/trace.md) through the checker.

- [x] **Retry a proof after partial progress.** [Tactic choices](../examples/tactic_choices.bean) checks optional and nested attempts, pending goals and restoration after failure. The [CLI tests](../tests/tactic_choices.rs) check replay and reject invalid exports.

- [x] **Save and replay proofs.** [The Lean suite](../tests/certified.sh) discovers theories in `examples/` and `examples/plugins/`. It replays the saved steps against the original claims with an empty `PATH`, checks each Lean export and audits the reported axioms. The [Rocq suite](../tests/reference/compare_proofs.sh) compiles the corresponding files and checks each theorem's assumptions.
- [x] **Check dependent values.** [Dependent equality tests](../tests/dependent_equality.rs) move a value and its evidence between equal indices. Removing a necessary equality blocks the proof.
- [x] **Infer callback order.** [Pricing rules](../examples/pricing_rules.bean) distinguish doubling before a fee from doubling after it. Swapping the expected results fails type checking.
- [x] **Build large witnesses.** [Shipping labels](../examples/shipping_labels.bean) requires a particular order number inside 150 wrappers. [Construction tests](../tests/construction.rs) change the layer count, substitute a wrong label and omit the label. Each change must fail.
- [x] **Check proof scripts and recursion.** The suites exercise [reusable tactics](../examples/tactics.bean), interactive steps, induction, mutual calls and decreasing measures. The Rocq suite also changes recursive calls in the exported source and requires rejection.
- [x] **Check deferred payments.** Both tools check the input and result of [a payment with a captured fee](../examples/callbacks.bean). Changing the expected fee from 2 to 3 must break the exported proof. Bean checks ownership before export.
- [x] **Check callback inputs through generic matches.** [Optional payments](../examples/optional_payments.bean) uses the same nested match on integer amounts and Boolean approvals. Lean and Rocq check three laws and both input requirements. Strengthening the exported conclusion from `amount > 0` to `amount > 1` must fail. [CLI tests](../tests/generic_matches.rs) also check that an invalid charge blocks all five exports.
- [x] **Check the input to each payment in a parallel fold.** Lean and Rocq check the pure [payment batches](../examples/payment_batches.bean) example. Both reject changing the required conclusion from `amount > 0` to `amount > 1` in the exported proof. IO and `bend` blocks remain outside these exports.
- [x] **Verify template laws.** Lean and Rocq check the three [fee laws](../examples/template_fees.bean) on the original higher-order functions. Both reject changing the expected fee from 2 to 3. The compiler transformation is tested separately.
- [x] **Follow callbacks through mutual recursion.** Lean and Rocq check [alternating payments](../examples/alternating_payments.bean) and reject strengthening the callback conclusion to `amount > 1`. [CLI tests](../tests/templates.rs) cover both declaration orders, a three-function generic cycle and swapped callbacks.
- [x] **Check a named guard on later calls.** In [Payment rules](../tests/reference/PaymentRules.bean), the first row is free. Later rows use `positive` to decide when to call `charge`. Bean, Lean and Rocq reject changing the guard from `n > 0` to `n >= 0`.
- [x] **Track reordered callbacks and type parameters.** [Every third row](../examples/every_third.bean) moves approval ahead of payment in the third function. Lean and Rocq verify totals of 18 and 11. Both reject 19 in place of 18 and a stronger payment requirement of `amount > 1`. The [CLI tests](../tests/templates.rs) also catch a positive amount passed to a refund callback after a swap.
- [x] **Resolve nested callback types.** Lean and Rocq check the [nested callback](../tests/reference/Bindings.bean) with an integer argument.
- [x] **Compare the outputs of two functions.** Lean and Rocq check all six [pricing laws](../examples/same_prices.bean) without functional extensionality. For every customer limit, Bean finds a price of `limit + 1`. Both checkers reject changing it to `limit` or changing the subtraction witness from 1 to 0. [CLI tests](../tests/function_laws.rs) cover input contracts, multiple arguments, generic inputs and Boolean settings.
- [x] **Find several inputs together.** Bean follows the conditions in [Special offers](../examples/special_offers.bean) to choose a price, pack size and coupon. Lean and Rocq reject lowering the price to the exact cutoff. The search examines up to 16 calls per side and limits each copied integer expression to 64 nodes. Only a checked proof or a replayed counterexample settles a law.
- [x] **Check the type and scope of a witness.** Lean and Rocq verify [function inputs](../tests/reference/FunctionInputs.bean) using `express` and `nothing` as examples. Rocq rejects `standard` because both shipping rates agree there. Bean also checks that a callback parameter cannot hide an outer value used in a witness or its type.
- [x] **Disclose extra assumptions.** The default Rocq exports of six laws in [automatic](../examples/automatic.bean), [dependent orders](../examples/dependent_orders.bean) and [higher order](../examples/higher_order.bean) use functional extensionality. The comparison also checks their explicit premises with `--funext-premise`. Use `--no-funext` to block that assumption.
- [x] **Find a callback that distinguishes two policies.** [Order policies](../examples/order_policies.bean) swaps the quantities for two customers. Bean prints a callback that accepts both original orders and rejects both swaps. The [CLI tests](../tests/function_laws.rs) replay the four decisions. Lean and Rocq reject changing customer 42 to 43 in the exported witness.
- [ ] **Port general libraries.** Broader dependent elaboration, typeclass resolution, arbitrary tactics and native Lean or Rocq metaprograms need more support. Bean's own checker has no machine-checked proof of soundness.

### Bend 2

Run `bash tests/reference/compare_bend.sh` for the extra checks below. They need Lean, Bend 2.0.40, Clang with its standard headers, Node and TypeScript. Set `BENDTT_LEAN` if `bend2/bendtt.lean` is outside the Bend installation. The script checks the kernel's Git blob ID against the pinned version.

- [x] **Check changed proofs at the right stage.** Bend refuses an unsafe dependency shared by two laws. The independent BendTT checker rejects a changed rewrite, a different witness, a duplicated single-use value and a live use of erased evidence for `Empty`. Bean separately replays four of its own laws and rejects a changed rewrite and constructor argument. Bean does not read BendTT artifacts.
- [x] **Redeem the same ticket.** Bend's native, C and JavaScript builds return 7. A Node client compares Bend's ES module with Bean's compiled TypeScript on tickets 0, 7 and 42.

- [x] **Preserve printed text.** [The receipt test](../tests/receipt_text.sh) compares the bytes produced by Bean, Rust, Go and TypeScript, including an empty line, an emoji, a combining accent, a literal `#` and a format marker.

- [x] **Use generic helpers in Bean.** [Library tests](../tests/result_helpers.rs) check failed and successful calls, error order and state after a failed debit. [Clients](../tests/result_helpers.sh) exercise the generated libraries. Lean and Rocq compile the 82 laws in [Bean's library](../lib/base.bean). The Lean check permits only `propext`, `Classical.choice` and `Quot.sound`. Rocq reports all 82 closed under the global context. These checks cover Bean's helpers independently of Bend's Base library. The billing example also passes both checkers with 98 proof obligations and a recursive definition. Both reject a change from truncating to Euclidean division in [Signed division](../examples/signed_division.bean). The Rocq suite also runs `rocq check` on all three compiled modules.

- [x] **Keep laws separate.** [The proof file](../examples/bend_v2_laws/PROOF.bean) imports its sibling laws. The CLI tests reject skipped laws. The [kernel tests](../src/lean/kernel.rs) reject forged rewrites and missing cases.
- [x] **Compare accepted and rejected programs.** The [Bend comparisons](../tests/reference/compare_proofs.sh) check witnesses, recursive seat counts, nested tickets and parallel batches. For [ticket batches](../examples/ticket_batches.bean), both tools return 9 for tickets worth 7 and 2. Both reject using the left result twice.
- [x] **Run generated code.** [Target tests](../tests/generated.sh) compile and run Rust, Go and strict TypeScript. Rust moves single-use tickets. [Downstream clients](../tests/ownership.sh) show that exactly one Go consumer succeeds under the race detector. TypeScript rejects a copied envelope. [Arithmetic tests](../tests/numeric.sh) check overflow and input conditions before effects. TypeScript runs the two calls sequentially.
- [x] **Pass and return a single-use callback.** [Bean](../examples/ticket_fees.bean) and [Bend](../tests/reference/TicketFees.bend) both add a fee of 2 to a captured ticket worth 7. Both reject a second invocation. The [CLI tests](../tests/single_use_callbacks.rs) also cover aliases, competing parallel calls, exclusive branches and payment conditions. The [target tests](../tests/generated.sh) require Rust to reject a second call at compile time. They also check that the returned callback runs only once across competing Go goroutines and TypeScript aliases.
- [x] **Store a callback in an enum.** [Pending payments](../examples/pending.bean) and [Bend](../tests/reference/Pending.bend) return 9 and reject calling the stored callback twice. Bean proves the total after generic delivery. The generated Rust test rejects a second move. The Go and TypeScript tests reject a second charge through a copy made from a generated payment.
- [x] **Fix a callback at compile time.** [Bean](../examples/template_fees.bean) and [Bend 2](../tests/reference/TemplateFees.bend) both return 42 from 40 and reject a template callback that captures the caller's amount. [CLI tests](../tests/templates.rs) cover multiple template inputs, recursion, generic folds and private helper reuse. The [target tests](../tests/generated.sh) compile the specialized functions. The [graphics comparison](../tests/reference/compare_gpu.sh) runs two scalar wrappers through native compute and WebGPU.
- [x] **Alternate between two steps.** [Bean](../examples/alternating_payments.bean) forwards a template between two functions. [Bend 2.0.40](../tests/reference/AlternatingPayments.bend) uses a single recursive function with a turn argument. Both return 9 for bills 3, 7, 9 and 2.
- [x] **Switch to a named pricing rule during recursion.** [Bean](../examples/first_invoice_free.bean) and [Bend](../tests/reference/FirstInvoiceFree.bend) waive the first invoice, then pass `collect` directly. Both return 9 for amounts 5, 7 and 2. Lean and Rocq check the later payment rule and reject changing its conclusion from `amount > 0` to `amount > 1`.
- [x] **Switch to an inline rule on renewal.** [Bean](../examples/renewals.bean) and [Bend](../tests/reference/Renewals.bend) return 16 for a free month and two renewals at 7 plus a fee of 1. Both reject capturing the current rate in the new template. Lean and Rocq check the total for every positive rate and reject charging for three months. [CLI tests](../tests/templates.rs) cover captures, generic mutual recursion and reuse of the same inline rule on later calls.
- [x] **Remember the previous bill.** [Bean](../examples/previous_bill.bean) and [Bend](../tests/reference/PreviousBill.bend) return 21 for bills 5, 7 and 2 and 7 when the middle bill is zero. Lean and Rocq check that the pair total is positive and reject a claim that it always exceeds 2.
- [x] **Carry an offer into the next month.** [Bean](../examples/saved_quote.bean) captures a reusable `Quote<Int>`. [Bend](../tests/reference/SavedQuote.bend) reconstructs the quote from its amount. Both return 16 for a quote of 7 and 0 for a free offer. Lean and Rocq check the positive amount and reject a minimum of 2. The generated Rust, Go and TypeScript tests cover both offers and both bill sequences.
- [x] **Apply a callback to both children.** [Bend](../tests/reference/PaymentBatches.bend) uses a template and Bean uses a reusable function. Both return 9 when adding a fee of 1 to each amount in a batch of 0 and 7.
- [x] **Check calls before generating code.** [Bean CLI tests](../tests/parallel_payments.rs) reject invalid callback inputs inside parallel folds, `bend` blocks and IO functions. The [receipt example](../examples/payment_receipts.bean) runs in all three targets. Bean checks the next state at each `fork`. This check alone does not establish termination.
- [ ] **Match all ownership and runtime behavior.** Bean requires an explicit `single-use fn` signature and a direct lambda for a returned single-use callback. Bean supports reusable function templates. General syntax templates, effects and device execution still differ. Graphics checks are separate and device-specific.

### TLA+ and TLC
- [x] **Change queue capacity.** The distributed suite checks [Inbox](../tests/reference/Inbox.cfg) with capacities 1, 2 and 3. TLC and generated TypeScript must agree on every queue and directed edge.
- [x] **Compare symmetry representatives.** For [MESI](../examples/solved/mesi_symmetric.bean), compare the outgoing action, acting core state, destination and multiplicity for all 1,920 states against 198 representatives. Temporal checks keep worker identities.

- [x] **Test a pair of rules and count duplicates.** The [door example](../examples/choices.bean) checks both orders with a hidden intermediate state. TLC uses explicit finite witnesses. [Fruit bags](../examples/fruit_bags.bean) has six states and five labeled steps. The [reference model](../tests/reference/FruitBags.tla) uses TLC's Bags module.
- [x] **Reproduce a failed safety sample.** [CLI tests](../tests/simulation.rs) replay the failing seed, including the branch number. Bean uses its own scheduler. This does not compare the random sequence to TLC.

- [x] **Compare generated TypeScript graphs with TLC.** [Peterson](../tests/reference/compare.mjs) and [the distributed suite](../tests/reference/compare_distributed.mjs) compare reachable states and directed edges for mutual exclusion, two-phase commit, leader election and a bounded inbox. The distributed suite drops TLC self-loops. The [inbox table](../tests/targets/inbox.txt) also checks each disabled action and the order of queued values in all three targets.
- [x] **Compare labeled choices with TLC.** The [labeled graph suite](../tests/reference/compare_choices.mjs) compares all starts, states and explicit transitions across TLC, Bean, Rust, Go and TypeScript. Door choices has four labeled transitions, the broker has 114, two-phase commit has 146 and Raft has 1,323. Removing one self-loop from just the TypeScript input fails the comparison.
- [x] **Check TLC action arguments.** TLC 2.19 prints operator names. A second run names each finite argument combination. Combining those names by operator must reproduce the original graph. For `TMAbort`, TLC emits the same transition once per aborted participant. The comparison checks the witness count before counting each identical abort once. It preserves distinct labels, including two actions with the same endpoints.
- [x] **Replay a blocked broker.** Remove weak fairness from [the TLC broker](../tests/reference/FifoBroker.tla) and [the Bean broker](../examples/solved/fifo_broker.bean). The test follows both counterexamples through the checked graph and confirms intake is closed and processing is still enabled when the run stutters.
- [x] **Check fair progress.** The distributed suite checks good and broken schedules for booking, uploads, delivery, worker progress, rotation and draining jobs.
- [x] **Check refinement and unbounded cases in Bean.** [CLI tests](../tests/cli.rs) cover queue projections, fair stuttering, symbolic ranks and population bounds. These are separate from the finite TLC graph comparisons.
- [ ] **Represent arbitrary specifications.** Bean's bounded queues, sets and fixed fields cover a subset of TLA+ values. General sequence and record operations and arbitrary TLA+ module translation remain outside these tests.

## How to extend the comparison

Add a small passing example and a change that must fail. Check the original claim when replaying a proof. For a model, compare the state values and transitions because two different graphs can have the same counts. For a new target, compile and run its output.

For graphics, test invalid inputs, reductions across workgroup boundaries and multiple passes. Run `bash tests/webgpu.sh` and `bash tests/reference/compare_gpu.sh` with Deno 2. Check the reported device. A software adapter tests the computation without demonstrating hardware execution.

A stopped proof search supplies no evidence for either verdict. Bean keeps the claim open and blocks export. Use `bean verdict --all` to check the other laws.
