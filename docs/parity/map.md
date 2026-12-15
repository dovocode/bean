# Bean parity map

**Reproduce A01** with `bash tests/checkout.sh`. Commit `5094b59` added the missing baseline. The script clones the current commit without local object sharing, builds with an empty Cargo cache, runs the Rust suite and checks a new claim and a broken version with an empty `PATH`. It excludes uncommitted changes.

The [270 requirements](README.md) describe what to check. The [dependency table](links.tsv) connects each ID to earlier work, a source and any local starting examples. These are proposed planning dependencies. Teams can investigate any branch now. Only [the release rules](../parity-plan.md) decide sign-off.

## How the work fits together

Arrows show the main paths. Each numbered requirement has its own links in the interactive map.

```mermaid
flowchart TD
  A01["A01 · Reproduce the checkout"] --> A02["A02 · Pin versions"]
  A02 --> A03["A03–A04 · Inventory and classify"]
  A02 --> A05["A05–A06 · Dependencies and platforms"]
  A03 --> A07["A07–A10 · Owners, budgets and unseen cases"]
  A05 --> A07
  A03 --> P["P01–P16 · Trust, evidence and search"]
  A03 --> U["U01–U10 · Readability, diffs and tools"]
  A05 --> G["G01–G18 · Targets, runtimes and plugins"]
  P --> L["L01–L60 · Lean"]
  P --> R["R01–R48 · Rocq"]
  P --> B["B01–B48 · Bend"]
  P --> T["T01–T52 · TLA+"]
  G --> L
  G --> R
  G --> B
  G --> T
  A07 --> V["V01–V06 and V08 · Evidence and independent review"]
  U --> V
  L --> V
  R --> V
  B --> V
  T --> V
  V --> V07["V07 · All other 269 requirements on one revision"]
```

## Open and use the map

Run `node docs/parity/map.mjs` from the repository root. It reads the [pinned file inventory](README.md#upstream-file-inventory) locally. If the inventory is missing, generate it first using the linked commands. No reference compiler or server is needed to browse the map.

Open the following files under `target/parity-inventory/`. They are generated locally and excluded from Git.

| File | How to use it |
| --- | --- |
| `map.html` | Search by ID, feature, upstream path or test. Select a requirement to see its prerequisites, consumers, acceptance example and links. Clicking a dependency clears filters to reveal that entry. |
| `map.tsv` | Filter the same requirements by area, wave or evidence in a spreadsheet. An empty `bean_leads` cell means no local example has been identified. |
| `review.tsv` | Look up a file by repository, revision and path. Blank `candidate_ids` go to A04 for classification. Multiple IDs mean several rules may depend on the same file. |

Wave 1 contains the starting point. Each later wave is one above its latest prerequisite. A wave measures dependency depth. It makes no prediction about time, priority or current implementation. V07 collects the entire map and stays open while any entry lacks sign-off.

## An example to follow

Search for **T48**. Its job is to preserve more than one initial state, more than one successor for an action and distinct actions with the same endpoints.

1. **T31** needs a labeled graph from the checker. A dump that drops self-loops loses information.
2. **T36** compares the native graph and all generated graphs. Follow **G11** to see why Rust, Go and TypeScript each need a working state API.
3. Use a fixture with initial states `a` and `b`. From `a`, action `choose` can reach either `a` or `b`. Action `stay` reaches `a`. From `b`, action `reset` reaches `a`. Expect two roots and four explicit labeled transitions. Implicit temporal stuttering is separate.
4. Remove `stay` from only one target. The set of reachable states and unlabeled edges stays the same. The comparison must fail and name the missing action and target.

Run `TLA2TOOLS_JAR=/path/to/tla2tools.jar node tests/reference/compare_choices.mjs`. The [comparison](../../tests/reference/compare_choices.mjs) uses `shut` for `a` and `open` for `b`. It tests the missing `stay` action in TypeScript. It also compares labeled TLC, Bean, Rust, Go and TypeScript graphs for fruit bags, the FIFO broker, two-phase commit and Raft. See the [witness counting and replay rules](../parity.md#tla-and-tlc).

## What remains open

| Question | Current answer | Required next evidence |
| --- | --- | --- |
| Does each requirement have a place in the map? | All 270 have an ID, a path to V07, a source and an example check. | Review the proposed dependencies and split combined behaviors into individual cases. |
| Which have local starting points? | All 270 have starting points. See the [scope of the last 58](last-58.md) for what each one measures. | Check what each test actually exercises. Find or add a comparison for every remaining case. |
| Which upstream files have a candidate? | 37,626 paths match a file or directory reference. 3,639 are unassigned. | Review all 41,265 paths. A directory match gives a place to start. It never certifies a declaration or test. |
| Who signs off? | A07 is open. No individual assignments are assumed. | Record a named implementer and independent reviewer, versions, budget, inputs, commands and evidence per case. |

For each behavior record separate cases for syntax, meaning, proof checking, automatic discovery, live execution, replay and generated targets where applicable. Publish the evidence for each case. Record an upstream justification for any mode that cannot apply. A known-answer timeout, unsupported feature, missing device or unreviewed assumption keeps its case open.

The directory links include Lean's stage 0 bootstrap sources under A05, Toolbox icons under T45, and documentation tools under R41. A04 still needs to distinguish executable behavior from generated copies and assets.

## Compare two upstream versions

Keep the original inventory and generate a candidate in a different file. Run the following from the repository root.

```sh
node docs/parity/changes.mjs target/parity-inventory/files.tsv target/candidate.tsv > target/changes.tsv
```

The [comparison](changes.mjs) checks file paths and Git blob IDs. Identical content at the same path passes even if the repository revision changed. A change returns exit code 1. The table shows added, removed and modified paths with their direct IDs. A move appears as a removal and an addition. Unclassified files go to A04. The terminal lists the IDs to reopen, including downstream requirements. This command leaves the reviewed inventory and sign-off unchanged. Review those IDs before accepting a new inventory digest. Run `node docs/parity/changes.mjs test` to check the comparison on small fixtures.

## Record linked Rust tests

On Linux with rustup, Node and GNU time, run `node tests/evidence.mjs run` from a clean checkout. Use `node tests/evidence.mjs check target/evidence/run-XXXXXX` with the printed directory to recheck the result. Each run creates a new directory. Its `run.json` records the commit, source tree, registry and tool hashes, machine, commands, test outcomes, exit codes, log hashes, elapsed time and peak memory per test binary. The checker compares the report to the logs and current revision. These local hashes detect mismatches. They do not authenticate the machine or reviewer.

Open `requirements.tsv` beside `run.json` in a spreadsheet. Each of the 270 rows shows the revision, the linked Rust tests that passed, the example check and the test or example pointers. Filter for an empty `bean_leads` cell to see the remaining gaps. A test can exercise more than one requirement. A passing test leaves `sign_off` open. The `check` command rebuilds the table from the checked results and rejects a changed spreadsheet.

The [registry](rust-cases.tsv) expands Rust test pointers from [links.tsv](links.tsv). A file pointer links every test in the file to the same parent requirements. A named pointer selects one case. A link indicates related behavior only. Every registered test must pass exactly once. Run `node tests/evidence.mjs test` to exercise missing, duplicate, skipped and changed results. Use `node tests/evidence.mjs list > target/proposed.tsv` and `diff -u docs/parity/rust-cases.tsv target/proposed.tsv` to review additions or removals. The comparison suite rejects unreviewed changes to that list.

The registry covers linked Rust integration tests. Unit tests, unlinked cases, external reference runs, hardware and human reviews require separate evidence. An empty row in the spreadsheet still needs a case.

## Check the linked requirements

Use the directory printed by `node tests/evidence.mjs run` as the first argument below. The [command runner](../../tests/linked.mjs) needs the [comparison tools](../parity.md), GNU time and the runtimes named in the linked scripts. It runs offline and writes a new directory for each attempt.

```sh
node tests/linked.mjs run target/evidence/run-XXXXXX
node tests/linked.mjs check target/evidence/run-XXXXXX target/evidence/run-XXXXXX/commands-YYYYYY
```

Open `linked.tsv` in the command directory. Each row keeps the original acceptance check beside the passing Rust cases and command names. A passing command records what its script ran. It cannot certify every branch, platform or behavior in the requirement. The suite emits a completion line after each comparison. The checker verifies their order and rejects missing or repeated lines. It also checks the command list, exit records, output hashes and spreadsheet against the Rust revision.

Exit 1 indicates a failure. Exit 2 means the runnable checks passed with missing hardware or reference inputs. See [the reference setup](last-58.md#reproduce-the-reference-checks) for source archives and separate library builds. For instance, an x86-64 host cannot supply a native ARM64 run. A software adapter can test shader results but leaves device verification open. A matching report keeps every sign-off open for independent review.

## Updating the map

Edit behavior and acceptance text in the five work lists. Edit links in [links.tsv](links.tsv). Each row has four tab-separated fields.

| Field | Meaning |
| --- | --- |
| `id` | Stable requirement ID from a work list. |
| `after` | Comma-separated earlier IDs. Only A01 uses `-`. Only V07 uses `ALL`. |
| `sources` | Repository-relative files or `repo:path` at a pinned upstream revision. A trailing slash selects a directory. An empty upstream path selects the entire repository. |
| `bean` | Comma-separated local tests or examples, optionally with `#test_name`. A dash means no pointer identified. |

Run the generator again. It checks the reviewed ID ranges, source inventory digest, prerequisite graph, upstream paths and local references before writing the outputs. A change to the inventory or ID ranges requires review before updating the corresponding values in [map.mjs](map.mjs). The generator never awards a passing verdict.
