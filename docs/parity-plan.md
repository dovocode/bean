# Bean full parity plan

**Full parity is blocked.** Start with the [detailed work list and upstream file index](parity/README.md). The source baseline and the mapping from upstream behavior to tests are incomplete. The [comparison checklist](parity.md) records individual results. It cannot authorize a parity claim.

The goal is to let a team move a project from Lean 4, Rocq, Bend 2 or TLA+ to readable Bean, preserve what the project guarantees, and run Bean independently. **All four systems and all Bean requirements must pass on the same release candidate.** A subset can ship with a list of supported features. It cannot be called full parity.

## Who decides what must pass

The pinned upstream releases define the scope. Start from their published features, distributions and supported platforms, including optional components. Include the separately distributed libraries and tools named below. Cover each public extension interface, including third-party use. Record individual third-party packages separately so readers know exactly which ones ran.

| Responsibility | Required deliverable |
| --- | --- |
| Reference maintainer for each system | A reproducible list of upstream sources and capabilities, prepared independently of Bean's current support. |
| Bean implementer | A mapping from each capability to its implementation, tests, limitations and evidence. |
| Independent reviewer | A second inventory check against the upstream releases, plus unseen projects and attempts to break the claimed behavior. |
| Release owner | One report for the exact revision with every discrepancy resolved and all four reviews attached. |

Assign named people before closing each milestone. The implementer cannot approve their own coverage. Missing tools, difficult features and unsupported platforms stay on the list. There are no waivers for full parity.

## What counts as parity

| Requirement | Evidence needed to close it |
| --- | --- |
| Same meaning | Map each reference construct to Bean. Preserve inputs, assumptions, types, results, errors and observable effects. Document the translation where the syntax differs. |
| Same verification power | Port both the claim and its proof or model. Check the original assumptions. Reject a broken version for the expected reason. Record automatic discovery separately from checking a supplied proof. |
| Independent operation | Build the standard Rust binary with zero external crates. Run core cases without reference tools, network access, external plugins or cached answers. For plugin tests provide the plugin itself and remove its original host. Repeat from source in a fresh directory. |
| Ecosystem compatibility | Test library imports, interactive tools, automation, plugin interfaces and supported platforms. List host requirements explicitly. A translated proof can close a replay case while the original plugin interface stays open. |
| Readable by a new contributor | Provide a plain-English example and one small edit that breaks it. A new reader must be able to predict the result, run it, locate the failing rule and fix it using the diagnostic. Record the review. |

Different syntax is acceptable. Keep separate entries for source compatibility, binary compatibility and equivalent behavior. If a third-party host is required to run an original plugin, that case cannot count as native support.

**Soundness is mandatory.** A proof must check. A counterexample must replay against the original claim. An exhausted or interrupted search must leave the claim open and block verified export. Every case with a known answer must reach that answer within its published budget. Test interruption separately. General higher-order unification and unrestricted infinite-state verification are undecidable. Compare the actual procedures shipped by each reference system, including their failure behavior.

## 1. Make the baseline reproducible

- [ ] Review and version the source, lockfile, examples, tests, scripts, workflows and docs. Exclude build products, caches and local credentials. At planning time `git ls-files` at `69c65e2` lists only `README.md`. A fresh checkout cannot yet reproduce this workspace.
- [ ] Record tool versions, source revisions, artifact hashes, OS, CPU and device details. Start with Lean 4.34.0, Rocq 9.2 with matching Stdlib, Bend 2.0.40 and TLA+ Tools v1.7.4 containing TLC 2.19. Pin the target compilers and library revisions too. Review newer releases as separate changes.
- [ ] Run the offline and reference suites below from a fresh checkout. Save commands, exit codes, logs and expected failures against that exact revision. Record unavailable tools as blocked.

**Exit check** — a second checkout reproduces the same outcomes with no files copied from a developer's build directory.

## 2. Count the work before claiming coverage

- [ ] Include every upstream test file, including expected failures. Inventory Lean core, Std and Mathlib, Rocq Stdlib and MathComp, Bend Base and the TLA+ standard modules down to public declarations. Include manuals, toolchains, plugin APIs, PlusCal and TLAPS. Pin compatible revisions of separately distributed projects. Require complete library builds and checks in milestone 4.
- [ ] Save an inventory of upstream files, public declarations, syntax rules, commands, flags, platform lists and test IDs. Generate what can be enumerated. Review the manuals and implementation for rules with no named command or test. Record how each list was obtained and pin its digest.
- [ ] Map every upstream entry to stable requirement IDs and each requirement back to its sources. Split combined entries when one part can pass and another can fail. Review duplicates and non-behavioral material with a written reason. A missing feature cannot be classified as documentation or removed to make a run pass.
- [ ] Derive cases from upstream modes, platforms, backends, configurations and feature interactions. Each supported combination needs its own result. Omitting a combination requires upstream evidence that it cannot apply. Include the three output languages, independent operation and readability as separate Bean requirements.
- [ ] Add a machine-readable case list and a runner. Each case needs an ID, reference, owner, Bean example, reference example, expected result, invalid edit, assumptions, platform, resource budget, commands and evidence location. Report **open**, **blocked**, **partial**, **passed** or **regressed**.
- [ ] Have the reviewer regenerate the upstream lists, reconcile them against the mapping in both directions and compare with the previous release. Map each [checklist](parity.md) row to the specific IDs it exercises. Retire a capability only with evidence of upstream removal in a new version. Preserve the history of renamed, split and retired items. Changes to expectations or budgets require a new review and rerun.
- [ ] Before implementation, the reviewer records hashes of unseen test inputs and projects. Set time and memory budgets relative to measured reference runs on the same hardware, with an explicit allowance for startup. Report passed and total counts per system only after scope review.

**Exit check** — every upstream item is accounted for, every capability has expected cases, and every case has an owner. Unimplemented cases enter the report as open. An empty inventory, a missing system or any unresolved difference blocks this milestone.

**First cases to register** — use [Order policies](../examples/order_policies.bean) to test the runner. Store each result separately.

| Proposed ID | Expected evidence |
| --- | --- |
| `orders.discover` | Bean finds a callback that accepts both original orders and rejects both swaps. The [CLI tests](../tests/function_laws.rs) replay all four decisions. |
| `orders.refute` | Changing `is not` to `is` produces a replayable counterexample. |
| `orders.lean` | [Lean](../tests/certified.sh) accepts the export and rejects changing customer 42 to 43 in the witness alone. |
| `orders.rocq` | [Rocq](../tests/reference/compare_proofs.sh) accepts the export and rejects the same mutation. |

These are Bean-originated cases. Upstream imports and round trips need separate IDs.

## 3. Establish trust before broadening automation

- [ ] Document which code must be correct for each verdict. Cover the program kernel, theory checker, arithmetic solver, model checker, refinement checks and code generators separately.
- [ ] Check proof certificates independently of search. Require replayable certificates for solver results and checkable state exploration or proof evidence for models. A solver's success flag cannot close a case. Use an independent pinned checker to verify the soundness argument for the rules and the correspondence between those rules and the shipped implementation.
- [ ] Run upstream negative tests and historical soundness regressions. Generate valid and malformed terms in the shared languages and compare acceptance in both directions. Test inconsistent universes, non-positive inductives, unguarded recursion, missing cases, variable capture, forged rewrites, stale proofs and changed premises.
- [ ] Compare transitive assumptions for every theorem using Lean's `#print axioms` or Rocq's `Print Assumptions`. Reject proof holes, admitted dependencies, new axioms and added premises, even in the equivalence proof. Start with the six Rocq laws using functional extensionality in the [checklist](parity.md). Replacing whole-function equality with pointwise equality leaves the original case open.
- [ ] Recheck every counterexample, including helper contracts, fairness and state bounds. Test cancellation, timeout, overflow and corrupted input. A crash or parse error cannot stand in for the expected rejection.

### Prove that Bean checked the original claim

Apply these steps to every Lean and Rocq theorem, Bend dependent law and TLAPS proof obligation.

1. Save the original statement, definitions and assumptions independently. Port the claim to Bean. Record a hash of the exact statement, proof term or certificate and dependency closure that Bean checked.
2. Export back in a clean process with only those checked objects as input. Remove original sources, saved reference proofs, cached answers and network access. Independently check the mapping from the checked objects to the export. A matching file hash alone cannot establish that the translation preserved meaning.
3. Use the pinned Lean kernel, Rocq kernel, Bend checker or TLAPS to check the exported proof in the original context. Withhold the original proof and any results that depend on it. Check the statement by conversion or prove both directions of equivalence. Preserve binder order, universes, equality kind, definitions and computational content. Check executable results separately.
4. Compare the full assumptions on both sides, including axioms, Bend law premises and TLA+ `ASSUME` declarations, local hypotheses and module substitutions. No new assumptions, omitted obligations, circular citations or unchecked steps may enter either proof. If the checker cannot verify the round trip, leave the case open.

**Exit check** — every verdict path has a trusted-code description, replay test and tamper test. A false proof, false counterexample, hidden assumption or unsound export blocks release immediately.

## 4. Close gaps in independently testable groups

After milestones 1 and 2, the groups can progress in parallel. Each depends on the relevant checks in milestone 3. Start with the first comparison in each row, then work through the complete inventory from milestone 2.

| Group | First comparison | Work required before sign-off |
| --- | --- | --- |
| Lean 4 | Port an indexed collection with dependent pattern matching. Change the index and require rejection. | Universes, definitional equality, inductive families, recursion, termination, inference, coercions, typeclasses, tactics, macros, metaprograms, imports and library builds. |
| Rocq / Coq | Port an indexed relation with dependent elimination and a recursive proof. Mutate the elimination motive. | Conversion, universes, inductive and coinductive definitions, guardedness, modules, canonical structures, typeclasses, tactic languages, plugins, extraction and library builds. |
| Proof discovery | Extend the order example to predicates over user-defined data. Test distinct callbacks, reordered arguments and unreachable branches. | Compare automatic and guided proofs on held-out cases. Track checked proofs, replayed failures, remaining open claims, time and memory. Preserve previous witnesses and reject invalid ones. |
| Bend 2 | Send a captured single-use resource through a helper and parallel branches. Reject a second use through an alias. | Dependent laws, ownership, templates, proof isolation, effects, IO, scheduling, native execution and device execution. Compare results and failure behavior on the declared hardware. |
| TLA+ and TLC | Compare a queue of records with a TLA+ sequence model. Break dequeue order and remove fairness separately. | Values, sets, functions, records, sequences, quantifiers, modules, actions, temporal operators, fairness, refinement, symmetry, PlusCal and proof obligations. Compare actual states and edges, then check fair and unfair traces. Separate finite exploration from unbounded proofs. |
| Rust, Go and TypeScript | Run the same approval tables and integer boundary values in Bean and all three compiled targets. | Check numeric ranges, overflow, data layout, contracts, recursion, ownership, effects and concurrency. An unsupported valid export stays open. Sequential results alone cannot satisfy a parallel execution case. |
| Libraries, tools and plugins | Run a real plugin, replay its proof offline, then remove the host and test native behavior separately. | Port representative projects, dependency resolution, editor feedback, debugging and build workflows. Test each promised ABI, runtime and platform. Separate native hardware, emulation and software graphics results. |

### Compare automation on its own

Give each tactic and configuration its own cases, including Lean's `simp`, `omega`, `decide` and `grind`, and Rocq's `lia`, `ring`, `auto` and `congruence`. Run the upstream scripts with only syntax translated. Match the available hints, intermediate goals, success, failure and backtracking. Test a fallback that runs only if the first tactic fails. Record supplied proofs, guided steps and automatic discovery separately. A hand-written proof cannot close a failed tactic case.

### Where matching output can hide a gap

| Area | Evidence to collect |
| --- | --- |
| TLA+ | Compare the native `bean check` graph and each generated target separately against TLC. Check initial states, enabled actions, labeled edges and deadlocks. Preserve explicit self-loops separately from implicit stuttering. Replay failures both ways, including fairness on infinite repeating traces. Adding bounds creates a separate case. |
| TLA+ language and proofs | Translate original modules and PlusCal algorithms with their configurations. Exercise records, sequences, function updates, `CHOOSE`, `ENABLED`, `INSTANCE`, temporal nesting and refinement together. Check the original TLAPS obligations without shrinking the domains. |
| Bend 2 | Preserve captures, templates, resource use and recursion across the port. Rebuilding a captured value or replacing mutual recursion with a flag only tests the result. Check termination separately from valid fork arguments. Compare CPU and device execution for the workloads supported upstream, including parallel data structures. |
| Devices | Compile, validate and execute the shader. Save adapter, driver, runtime and dispatch evidence. Reject missing device identity, software rendering and CPU fallback for GPU cases. Require native runs for native CPU and operating system claims. |
| Plugins | Load the original binary on unseen goals without the reference host installed. Exercise callbacks, buffers, structures, stateful handles, errors and each supported calling convention and loader. Keep live execution, hosted execution, helper generation and replay separate. |
| Generated code | Call every public entry point from outside the module. Try a broken precondition and copied or competing single-use values. Test intermediate and final values around signed 32-bit and 64-bit limits and ±2⁵³. Preserve the source domain or prove bounds from the original contract. A new range restriction leaves the case open. |

### How to close a requirement

1. Run the original program or model in the reference tool. Save inputs, options, assumptions, expected behavior, failure reason and resource limits before testing Bean.
2. Implement the general rule in Bean. Run the same case, a broken variant and generated boundary cases. Exercise the rule together with the other features it uses. Reject fixes that depend on the example name, known answer or recorded proof when discovery is required.
3. Check both directions. Bean must preserve valid behavior and reject invalid behavior for the same reason. Record a precise translation for differences in syntax. Run original source and binary cases unchanged where compatibility is required.
4. Have the reviewer port and run at least one independently authored, previously unseen project per group, including dependencies, configuration, build, verification and execution where applicable. Log every workaround as a gap. Keep each failure as a regression test and replace exposed holdouts for the next review.

**Exit check** — every group passes its complete set of cases and project reviews. A new counterexample or previously missed feature reopens the requirement and every claim that depends on it.

## 5. Enforce the release decision

Build one release check that schedules the suites on the appropriate machines and collects a result per case. Make it mandatory before publishing a full parity claim. The current [comparison script](../tests/parity.sh) runs only part of the plan.

| When | Required evidence |
| --- | --- |
| Every change | Link requirement IDs, show the original failure, test the fix and a broken variant, run the affected offline and reference checks, and update the checklist. |
| Regular full run | Run all pinned comparisons, held-out projects, target compilers, plugin tests, hardware checks and resource budgets. Publish the exact revision and any regressions. |
| Release candidate | Rebuild from a clean checkout. Reproduce the full run independently. Have a second reviewer audit coverage, assumptions, skipped cases and the readability checks. |

Use the existing commands from the repository root.

```sh
cargo check --locked --offline --all-targets
cargo test --locked --offline
cargo build --locked --offline
env PATH="" target/debug/bean verdict --emit-proof-terms examples/order_policies.bean
TLA2TOOLS_JAR=/path/to/tla2tools.jar bash tests/parity.sh
```

Include the [additional suites](../README.md#run-the-tests) for native libraries, Python, Node, WebAssembly, solvers, emulated and native ARM64, WebGPU and GPU comparisons. Check individual results even when a script exits successfully. For example, [native.sh](../tests/native.sh) can skip checks when cgo or libffi is missing. A missing prerequisite blocks the affected case.

### Test the release check itself

Build the expected list from the reviewed inventories before collecting results. Compare exact case IDs including version, mode, backend and platform. Require exactly one final result for each expected case. Retain all attempts. Bind the report to the source revision, build, approved inventory, inputs, tools and evidence by hash. Derive status from the evidence.

Start with a complete passing test fixture. Apply each change separately and require CI to fail with the affected ID and reason.

| Change to the fixture | Reason to block sign-off |
| --- | --- |
| Remove a Rocq feature and its tests from the Bean list, or mark it optional | The upstream inventory still requires it. |
| Duplicate a Lean pass in place of another result | The counts match but one case is missing. |
| Report a guided proof for an automatic case or add an axiom | The proof mode or assumptions changed. |
| Weaken only the checked Bean theorem while leaving the reference source unchanged | The exported claim must follow the changed Bean term and fail the comparison. |
| Copy the original proof into the export or cite the theorem being checked | The proof cannot be traced solely to Bean's checked objects and permitted dependencies. |
| Add a Bend premise or a TLA+ `ASSUME` to make a difficult obligation trivial | The original law or obligation remains unproved. |
| Submit an old green run or skip a missing compiler | The candidate lacks current evidence. |
| Use emulation for native ARM64 or a software adapter for required GPU execution | The required device did not run the case. |
| Replace an unbounded temporal proof with a finite TLC comparison | The original guarantee remains open. |
| Drop an explicit self-loop or change an action label | Matching reachable states cannot establish matching behavior. |
| Replay a saved answer on a live plugin case | The plugin has not handled the unseen input. |
| Mark a valid export as an expected unsupported error | Rejection leaves target support open. |
| Return `inconclusive` for a known-answer case, or crash on a broken input | The expected behavior was never observed. |

Restore the fixture and require the check to pass. Fixture results are only evidence about the release check.

**Release rule** — all five milestones must pass together. Every expected case must pass with zero missing, unexpected, duplicate, skipped, open, blocked, partial or regressed results. Publish the versions, platforms, inventories, results, trusted assumptions and independent sign-off together. A newly discovered omission suspends the claim until resolved. A new upstream release needs its own inventory review and evidence.
