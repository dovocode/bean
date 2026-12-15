# Everything to check for Bean parity

Start with the [dependency map](map.md) to see how the work fits together. Use the [comparison checklist](../parity.md) to find existing evidence and the [release plan](../parity-plan.md) to decide when the work is done.

**Status — scope review in progress.** There are 270 numbered requirements below. Each row describes a capability and gives one way to expose a difference. All rows remain open for full sign-off. Some already have passing examples. A row can cover hundreds of declarations, modes or tests.

| List | Rows | What it covers |
| --- | ---: | --- |
| [Lean 4](lean.md) | 60 | Kernel, universes, inductives, elaboration, recursion, tactics, metaprogramming, libraries, compiler, Lake and editor |
| [Rocq and Coq](rocq.md) | 48 | Gallina, conversion, coinduction, automation, Ltac, SSReflect, plugins, MathComp, extraction and project tools |
| [Bend 2](bend.md) | 48 | BendTT, quantities, ownership, templates, laws, Base, effects, CPU, GPU, apps, compiler and distribution |
| [TLA+](tla.md) | 52 | Language, values, temporal logic, fairness, refinement, TLC, PlusCal, TLAPS and Toolbox |
| [Shared Bean requirements](bean.md) | 62 | Reproducibility, readable syntax, small diffs, proof checking, search, Rust, Go, TypeScript, plugins, platforms and release checks |

## What to do first

| Order | Work | Evidence needed to move on |
| --- | --- | --- |
| 1 | A01–A02. Reproduce the current checkout. | At `69c65e2` only `README.md` is tracked. Review and version the missing sources and tests. Prove a second checkout works without files from this one. |
| 2 | A03–A10. Turn the source inventory below into a reviewed case list. | Classify all files, enumerate declarations and test IDs, add missing sources, resolve dependencies, assign owners and freeze expected outcomes. |
| 3 | P01–P06 and V01–V03. Establish what each verdict trusts. | Prove that changing a checked statement, premise or dependency invalidates the appropriate result. Detect a skipped branch even when its script exits successfully. |
| 4 | Run the first comparisons below in parallel. | Reproduce each difference on the original and the port. Save the smallest failing case. Fix the general rule, then rerun the case with a new input. |
| 5 | Expand every row, including dependencies and interactions. | Each individual behavior has passing, failing and boundary evidence for every applicable mode. Complete the independent project migrations and new-reader reviews. |
| 6 | V04–V08. Rebuild and audit one release candidate. | Every reviewed case passes on the same revision. The release check rejects every negative fixture. No missing or waived cases. |

## First comparisons with visible gaps

| IDs | What can already be tried | What remains to demonstrate |
| --- | --- | --- |
| L07, L18, L48, P05 | [Dependent equality](../../tests/dependent_equality.rs) and [Lean proof exports](../../tests/certified.sh) | Import an original indexed declaration and eliminate a constructor. Export the exact checked term. A changed index must fail the comparison. |
| R05, R32–R33 | [Proof exports](../../tests/reference/compare_proofs.sh) exercise six laws using functional extensionality. | Compare the original whole-function claims and transitive assumptions. An extra premise leaves the original case open. |
| L15, P07–P09 | [Order policies](../../examples/order_policies.bean) distinguishes swapped orders. | Discover, check and replay policies on unseen data types and argument orders. Report guided and automatic results separately. |
| B07–B11, G06 | [Ticket fees](../../examples/ticket_fees.bean) tests captured single-use callbacks. | Preserve the original ownership and recursion rules under aliases, generic helpers and concurrent use across all targets. |
| B38–B40, G12 | [GPU comparisons](../../tests/reference/compare_gpu.sh) exercise scalar operations. | Run actual supported Bend workloads on Metal and CUDA. Distinguish each physical device from fallback execution. |
| T15, T28, T36 | [Distributed comparisons](../../tests/reference/compare_distributed.mjs) explore emitted TypeScript and drop TLC self-loops. | Compare the native graph and three target graphs independently with action labels, self-loops and a replayed liveness failure. |
| T24, T43–T44 | [Batch upload](../../examples/batch_upload.bean) gets bounds added in the finite comparison. | Check the original unbounded claim and its proof obligations without those bounds. |
| G03–G07 | [Generated targets](../../tests/generated.sh) compile and run selected clients. | Exercise unchecked entry points, intermediate overflow, callback contracts and competing consumers from outside each module. |
| L47, R30, G15 | [Native helper tests](../../tests/native.sh) cover selected interfaces. | Run real unchanged plugins on unseen inputs without the reference hosts. Keep offline replay separate. |
| U03, U06, U09 | [CLI tests](../../tests/cli.rs) cover input lines and diagnostic locations. | Have a new reader add one condition, understand the diff and fix a broken example unassisted. |

## Upstream file inventory

The [index generator](sources.mjs) pins 20 revisions and lists 41,265 file paths with repository, revision and Git blob ID. The count includes implementation files, tests, expected outputs, documentation, assets and generated sources. One file can contain many requirements. Several files may implement one rule.

| Source group | Files | Version or selection |
| --- | ---: | --- |
| Lean compiler, runtime, libraries and tests | 13,319 | Lean 4.34.0 |
| Lean reference manual | 643 | Revision published in the [4.34.0 manual](https://lean-lang.org/doc/reference/4.34.0/) |
| Mathlib | 9,293 | v4.34.0 |
| Mathlib's eight Lake dependencies | 829 | [Manifest](https://github.com/leanprover-community/mathlib4/blob/v4.34.0/lake-manifest.json) including Aesop, Batteries, Qq, ProofWidgets, Plausible, LeanSearchClient, import-graph and Cli |
| Rocq core and Stdlib | 6,529 | V9.2.0 for each |
| MathComp | 244 | mathcomp-2.6.0 |
| Hierarchy Builder, Rocq-Elpi and Elpi | 1,997 | Candidate versions 1.10.4, 3.7.0 and 4.1.1 |
| Bend compiler, Base, effects, guides, tests and demos | 2,353 | v2.0.40 |
| TLA+ Tools including PlusCal and Toolbox | 4,875 | v1.7.4 containing TLC 2.19 |
| TLAPS proof manager and library | 1,183 | Candidate revision tagged `2024_06_24_UTC_06_19` |

To regenerate the tab-separated file from the repository root, use Node with network access to the public GitHub API. This is a planning tool. The Rust build and verifier do not invoke it.

```sh
mkdir -p target/parity-inventory
node docs/parity/sources.mjs > target/parity-inventory/files.tmp &&
  mv target/parity-inventory/files.tmp target/parity-inventory/files.tsv
```

Filter the path column, for example by `tests/elab_fail/`, `Mathlib/Tactic/`, `test-suite/bugs/`, `tests/grade/` or `test-model/`. The generator rejects a different revision, a truncated tree, a duplicate path or an unexpected file count. A failed download leaves the prior TSV intact when using the commands above.

## What still needs to be enumerated

- Parse the individual declarations, commands, grammar rules, flags, generated tests and expected failures inside those files. Collect runtime registrations from built tools as well. Compare the inventories to released binaries, manuals and release notes.
- Review dependencies beyond the pinned trees, including build tools, native libraries, external provers, editor clients, drivers and package services. Confirm the candidate revisions build together. Record all supported OS, architecture, ABI, compiler and device combinations.
- Split each row into cases with a source path and symbol, parent ID, version, mode, owner, expected result, invalid edit, budget, command and evidence. Give compatibility with original source, live binaries, translated behavior, automation and replay separate IDs.
- Compare the generated case list to an independent inventory. Classify duplicates and files with no observable behavior. Keep unmapped entries, missing tests and unavailable platforms visible. Do not compute a coverage percentage until this reconciliation is complete.

The plan targets the behavior of named releases. No finite list establishes compatibility with every future plugin, or a decision procedure for every possible theorem. A failed search must leave the claim open. A known-answer test that times out blocks sign-off.
