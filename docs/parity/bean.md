# Shared Bean work list

[All work](README.md) · [Release rules](../parity-plan.md) · [Existing comparisons](../parity.md)

These are additional requirements for Bean itself. Use one case per relevant language, proof mode, target, tool version and platform. A passing Rust test cannot certify Go or TypeScript.

## Establish the baseline and measure real coverage

| ID | Deliverable | Acceptance check |
| --- | --- | --- |
| A01 | Version the reviewed source, examples, tests, documentation, lockfiles, scripts and workflows | A second checkout builds without any files from the original worktree. Exclude local caches and credentials. |
| A02 | Lock tools, releases, source revisions, package manifests, build flags, toolchains, OS images and devices | Reproduce each version and hash. Refuse an unrecorded substitution. |
| A03 | Record upstream file paths, declarations, grammar productions, commands, flags, options, plugins and tests | Enumerate the sources twice and compare exact IDs. Investigate any missing entry. |
| A04 | Classify every file and map its behaviors to the work lists | Map each source and test both ways. Record why a duplicate or non-behavioral file adds no cases. |
| A05 | Resolve all imports, build dependencies and separately shipped tools | A fresh environment can build the reference projects from the recorded inputs. |
| A06 | Enumerate supported combinations, including platform, interface, runtime, backend and configuration | Removing an applicable platform must fail review even when no test ran there. |
| A07 | Assign an implementer, independent reviewer, effort estimate, dependencies and next action per case | Every open case has a named owner and observable completion condition. |
| A08 | Freeze expected outcomes, time, memory, success and failure behavior before the port | Record original runs on the same hardware. Preserve failed attempts. |
| A09 | Select unseen projects and inputs independently | Record hashes before implementation. Rotate disclosed cases into the regression suite. |
| A10 | Track language interactions and adversarial inputs | Combine dependent indices, generic aliases, recursion, ownership, imports and effects. Save minimized failures. |

## Plain English and small diffs

| ID | Deliverable | Acceptance check |
| --- | --- | --- |
| U01 | A consistent vocabulary for programs, theories, models, assumptions, proofs and transitions | A new reader can tell what must hold, when it applies and what changes. |
| U02 | Document grammar, whitespace, comments, Unicode, precedence, quoting and ambiguous names | Parse, print and parse again. Compare bindings and meaning, including shadowed names. |
| U03 | One input, clause, action or proof step per line where useful | Add a condition to a real example. The diff leaves unrelated declarations and comments untouched. |
| U04 | Stable formatting and deterministic generated artifacts | Format twice and rebuild in two directories. Explain or remove path, timestamp and ordering differences. |
| U05 | Preserve existing short and plain-English syntax where they mean the same thing | Compare both forms on valid and invalid examples. Flag migrations that change behavior. |
| U06 | Diagnostics with file, line, column, original phrase, reason, expected type and repair guidance | Trace an imported failure to the original source instead of generated code. |
| U07 | Explain proof goals, hypotheses, chosen witnesses and counterexample steps | A reader can reproduce the failing step and distinguish a witness from an assumption. |
| U08 | CLI, editor, formatting, completion, hover, navigation, diagnostics and machine-readable output | Use the same file and compare the reported location and behavior across entry points. |
| U09 | Beginner tutorials, reference pages, examples and migration guides for each system and target | Have a junior or intern predict the result, run it, break one rule, locate it and repair it without coaching. Record where they needed help. |
| U10 | Stable package layout, imports, version selection and offline usage | Rename a module, detect stale imports and demonstrate an offline build on a clean machine. |

## Proof checking and discovery

| ID | Deliverable | Acceptance check |
| --- | --- | --- |
| P01 | Specify the trusted rules and dependencies of every parser, elaborator, kernel, solver, checker and exporter | Trace one verdict through every stage. Identify exactly which code can make a false claim pass. |
| P02 | Keep the reference logics and assumptions distinct | Reject importing a rule from another system without a justified translation, especially Bend live evidence and proof irrelevance. |
| P03 | Machine-checked soundness of trusted rules and their implementation | Verify the correspondence in an independent checker and publish its assumptions and revision. |
| P04 | Typed proof objects, stable serialization, declaration hashes, dependency closure and independent replay | Alter a premise, type, scope, dependency or proof step. Reject stale or forged evidence. |
| P05 | Faithful translation in both directions for every claim and proof | Export only from checked objects. Have the original system recheck the result against the original claim. |
| P06 | Explicit axiom audit, theorem dependencies, termination and positivity checks | Detect circular proofs, hidden admissions, newly added axioms and a nondecreasing recursive branch. |
| P07 | Higher-order inference, implicit parameters, scope, unification and delayed constraints | Infer reordered callback arguments without capturing a variable or assuming a missing equation. |
| P08 | Typed witness construction, nested values, multiple dependent witnesses and higher-order callbacks | Check the type, all preconditions and original predicate for each witness. Change one nested field. |
| P09 | Interactive proof editing, tactic composition, rollback, automation and search budgets | Test the same claim in automatic, guided, provided-proof and replay modes independently. |
| P10 | Definitional reduction, congruence, rewriting, induction and algebraic normalization | Replay every step against checked premises. Reject a rewrite in the wrong direction or context. |
| P11 | Arithmetic reasoning, divisibility, ordered structures, polynomial identities, nonlinear and bit-vector procedures | Check side conditions and certificates. Reject a rational answer to an integer-only witness request. |
| P12 | Native and external solver evidence, including model generation and unsupported fragments | Independently check proofs and replay assignments. Reject an incorrect, malformed or timed-out solver response. |
| P13 | Counterexample generation and minimization for functions, protocols, populations and infinite traces | Replay from original inputs, including contracts, initial states, guards and fairness. |
| P14 | Resource exhaustion, cancellation, interruption, unresolved goals and resumption | Keep open claims out of verified exports. Continue unrelated work without marking dependent claims proved. |
| P15 | Gate every public path that consumes a verification result | Try a broken imported law through CLI, replay, build, library use and every exporter. Check no stale verified artifact is returned. |
| P16 | Test the checker against upstream failures and generated mutations | Cover unknown constructors, invalid binders, capture, forged terms, arithmetic overflow and invalid traces. |

## Generated targets and interfaces

| ID | Deliverable | Acceptance check |
| --- | --- | --- |
| G01 | Define the public contract and supported output for every source feature | A valid feature rejected by a target remains open. Record executable and proof-only definitions separately. |
| G02 | Preserve values, generics, recursive data, closures, pattern matches and equality | Round-trip nested values and callbacks through each public API. |
| G03 | Exact integer semantics, range proofs, overflow, division, remainder and casts | Compare intermediate and final values around zero, ±2³¹, ±2⁵³, ±2⁶³ and beyond. |
| G04 | Text, byte strings, floating-point, fixed-width arithmetic and collection order | Check Unicode, exceptional floats, empty values and large inputs against the source semantics. |
| G05 | Preserve input refinements, output guarantees, callback preconditions and imported contracts | Attempt to bypass a checked wrapper through another public function or invalid nested input. |
| G06 | Single-use values, ownership transfer, aliasing, opaque handles and destruction | Copy or race a ticket or closure. At most one consumption may succeed. |
| G07 | Evaluation order, effects, failure propagation, cancellation and parallel joins | Compare event traces, cleanup and exactly-once behavior on failed and successful schedules. |
| G08 | Rust modules, crates, visibility, borrowing, moves, traits and threaded execution | Compile a downstream crate in debug and release. Require a second move to fail. |
| G09 | Go packages, typed constructors, interfaces, nil, goroutines and channels | Run a downstream module, invalid inputs and competing consumers under the race detector. |
| G10 | Strict TypeScript declarations, JavaScript runtime checks, module formats and worker execution | Compile a strict client and invoke it from plain JS. Exercise copied values and numbers beyond safe precision. |
| G11 | Generated model APIs, initial states, available actions, snapshots and successor functions | Compare all three targets to the native model, including disabled actions and queue ordering. |
| G12 | WGSL and device output, validation, workgroup boundaries, dispatch, synchronization and readback | Compare empty, odd, boundary-length and multi-pass inputs on actual devices. |
| G13 | Native shared libraries, loading, calling conventions, data layout and architecture | Test each applicable OS and CPU combination, including Linux x86-64 and ARM64, macOS and Windows. |
| G14 | Integer and float widths, pointers, buffers, structures, ownership, errors and callbacks | Compare a live implementation with the reference ABI for return values, state and cleanup. |
| G15 | Live Lean and Rocq extensions, startup, runtime services, registration and unload behavior | Run original plugins on unseen inputs without their original host. A translated helper is a separate result. |
| G16 | Python, Node, WebAssembly, executable helpers, hosted adapters and offline replay | Remove each host in turn and check the claimed mode. Reject malformed output and incomplete callbacks. |
| G17 | Standard Rust build with no external crates, network, reference tools or precomputed answers | Build with a locked empty dependency cache. Run a fresh input in an environment without reference binaries or libraries. |
| G18 | Installation, package consumers, generated documentation, API compatibility and upgrade paths | Build a new project from distributed files and repeat with a previous version's inputs. |

## Evidence and release

| ID | Deliverable | Acceptance check |
| --- | --- | --- |
| V01 | Versioned case registry with immutable IDs and parent links | Detect deleted, duplicated, optionalized and unmapped cases. |
| V02 | Machine-readable results and logs for every command and environment | Include expected and actual output, status, revision, inputs, tool hashes, attempts, timing and memory. |
| V03 | Mandatory local, reference, platform and physical-device runs | A green script with a skipped branch leaves its corresponding case blocked. |
| V04 | Repeatable performance and reliability comparisons | Match hardware, build mode, workload and concurrency. Check output first and report variation and failures. |
| V05 | Independent builds and full project migrations for all four systems | Port the projects with their tests and dependencies. Record each workaround as an unresolved difference. |
| V06 | Failure tests for the release check itself | Apply each mutation in the [release plan](../parity-plan.md) separately, then restore the passing fixture. |
| V07 | Public report and reviewer sign-off on one release candidate | Reconcile every expected result, review new-reader evidence and publish the remaining trust assumptions. |
| V08 | Ongoing change tracking and regression policy | Diff upstream releases and reopen affected cases. A newly discovered omission suspends the claim. |

Start testing from [CLI cases](../../tests/cli.rs), [target compilation](../../tests/generated.sh), [native interfaces](../../tests/native.sh), [WebAssembly](../../tests/wasm.sh) and the [current comparison script](../../tests/parity.sh). Record the cases each actually runs. A script name provides no evidence about branch coverage.
