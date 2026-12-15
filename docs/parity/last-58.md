# What changed for the last 58 requirements

At `1ac97fe`, 58 rows had no local check. The [map](map.md) now points to a starting check for each one. The rows below describe the scope of those checks. Each original acceptance rule still applies. Source inspection, running a reference tool and accepting a proof inside Bean answer different questions.

## Try the changes

Run these commands from the repository root after `cargo build --offline --locked`.

```sh
target/debug/bean emit bean examples/instances.bean
target/debug/bean verdict examples/notation.bean
target/debug/bean verdict examples/coercions.bean
target/debug/bean refine examples/receipt_history.bean examples/receipt_audit.bean --hide method
target/debug/bean effects examples/effects/file_offsets.bean
```

- **L16, R16**. Register a proved law with `instance ship_by_weight priority 2000`. Use `find instance` to try local facts and registered laws. A failed premise rolls back the proposed steps. Remove a rule with `remove instance ship_by_weight`. The output contains replayable applications. Search has depth and effort limits. Lean output parameters and Rocq modes need more work.
- **L17**. Declare a single-argument function with `coercion cents_of_number`. Write `5 converted to Price` to follow a chain. A cycle or two possible routes fail. This applies to named types with explicit conversion sites. Dependent, function and sort coercions remain separate work.
- **L33, R01**. Define `notation affordable price means within 100 price`. Bean expands prefix notation and rejects capture. It has no general mixfix parser. The reference checks also exercise Lean macros and Rocq notation scopes.
- **T20**. Hiding keeps all possible abstract histories for each visible prefix. It covers finite safety traces. Bean refuses to combine hiding with a liveness check.
- **T30**. Run `bean check examples/raft_election.bean --checkpoint run.bfs --pause-after 2` with a new filename. The pause exits without a verdict. Run `bean check examples/raft_election.bean --resume run.bfs --graph` to reproduce the graph. Bean rechecks each complete saved layer and discards a torn final record. This protects verdicts from forged journals and costs a repeat traversal. Use the same Bean build.
- **T45**. Send an increasing revision number and a newline to `bean editor examples/checkout_process.bean` after saving. Model reports include graph counts or a counterexample with source lines. This checks editor navigation through the protocol.
- **B29–B31, L55**. Only `bean effects` runs the [local scripts](../../examples/effects). They create temporary files and loopback endpoints for that invocation. Filenames are byte keys. Bean maps them to private numbered files so names work even on filesystems that reject non-UTF-8 bytes. Operations cover offsets, close errors, short writes, EOF, empty datagrams, sender identity and HTTP cancellation. No general OS, remote endpoint or signal support is implied. Run trusted scripts only.
- **B42**. The [local package test](../../tests/packages.mjs) shows how to initialize a registry, publish under an allowed name, install a transitive dependency, update an exact version by SHA-256 and run the installed Bean code. Run `node tests/packages.mjs`. Use one writer on trusted local directories. The actor is supplied by the caller. This does not authenticate users or contact a remote service.

## Reproduce the reference checks

Use the [pinned inventory](README.md#upstream-file-inventory), the reference compilers and a built debug CLI. Run `node tests/reference/projects.mjs fetch` to populate the local source cache with GitHub CLI. The scripts use Node 26 and Bash 5 on Linux. No crates are added to Bean.

| Rows | What the comparison covers |
| --- | --- |
| A05, L36–L38, R31, R34 | `node tests/reference/projects.mjs audit` checks 17 source trees against the reviewed Git blob hashes and checks the eight Mathlib package pins. It writes module import candidates and plugin registration sites to `modules.tsv` and `plugins.tsv`. These text scans need review. The linked spreadsheet runs this audit only. |
| L54, L59, L60 | `node tests/reference/projects.mjs test` runs the Lake builds and tests for CLI, Plausible, Qq, LeanSearchClient, import-graph, Batteries and Aesop. It builds two Mathlib translation modules and checks generated declarations after an import. Full Mathlib, Archive, Counterexamples, interactive widgets, continuity and measurability remain outside this run. |
| L21, L22, L29, L50, L57, L58 | `bash tests/reference/tariffs.sh` runs a Lean pricing project via Lake and leanc, checks a JSON round trip, local attributes and warning locations, then breaks deriving, monotonicity and a quantified premise. Only the pricing laws and totals have Bean counterparts in this project. |
| L47, R30, R37 | The same script loads a Lean-produced scalar shared library on Linux and uses an extracted OCaml quote function in a separate process. Replay runs with an empty PATH. It needs OCaml 5.4.1 and an ELF linker. The OCaml host, Lean compile-time macro expansion and translation to the Bean helper interface are explicit dependencies. Arbitrary plugin state and undo remain untested. |
| R14, R29, R40, R41, R46 | The pricing checks cover sealed functors, SSReflect views, an interrupted parallel build followed by recovery and an incremental build, generated HTML, profiling and an Ltac2 choice. Extra backends, documentation formats and complete tactic libraries still need comparisons. |
| R13, R44 | `bash tests/reference/sorts.sh` compiles the original Rocq sort fixtures, checks forbidden elimination and tests a rewrite rule with and without the required flag. This establishes reference behavior only. |
| R36, R47, R48, T52 | `node tests/reference/projects.mjs rocq` builds Zenon from TLAPM, compares a propositional proof and a missing premise, builds Hierarchy Builder and MathComp and runs a MathComp Elpi tactic. Requires Rocq, Stdlib, the micromega and Elpi plugins and OCaml on the search paths. Use a clean environment without other HB or MathComp versions. Bean tests the unbounded counter separately. No general proof translation from Isabelle or LS4 is established. |
| B20, B36, B43, V04 | `bash tests/reference/workloads.sh` runs pinned float, tree and allocation cases in Bend native and JS. It compares a shared tree traversal with Bean-generated Rust, alternating five process runs per build including startup and checking results and peak memory. Float cases only exercise Bend. The timing is a sample on the current host. |
| B32–B34, B46 | `bash tests/reference/handlers.sh` uses headless window and audio handlers and a controlled clock for the original Bend C and JS sleep handlers. It tests a Bean event fold compiled to TypeScript. It does not open a window or play audio on a device. |
| T35, T46, T47, T49 | `bash tests/reference/operators.sh` loads a Java operator JAR in TLC and a Bean witness helper. The script checks lookup, arity, changed results, recursion, labels and a SANY error. Live execution needs a JVM. `bash tests/reference/typeset.sh` typesets this module with TLA2TeX and LaTeX. Toolbox UI and other overrides remain untested. |

## Independent evidence

For **A07, A09, V05 and V07**, run the following to prepare a blank record for the current candidate.

```sh
node docs/parity/review.mjs template > target/candidate.json
node docs/parity/review.mjs check target/candidate.json
```

The blank record must fail. Record real assignments, dated independent project selections, input hashes, migration evidence and reviews. The checker validates required fields and rejects mismatched revisions, omissions, reused hashes and listed workarounds. The `test` command uses synthetic data. A person still needs to authenticate the records, review all cases, verify the artifacts, rotate disclosed holdouts and sign the release.
