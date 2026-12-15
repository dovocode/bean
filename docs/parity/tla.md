# TLA+, PlusCal, TLC and TLAPS work list

[All work](README.md) · [Tools 1.7.4](https://github.com/tlaplus/tlaplus/tree/v1.7.4) · [PlusCal](https://github.com/tlaplus/tlaplus/tree/v1.7.4/tlatools/org.lamport.tlatools/src/pcal) · [Proof manager](https://github.com/tlaplus/tlapm/tree/c26e34795928f107bd208768e0b9df4d9659e53d)

Start with [the native checker](../../src/check.rs), [temporal checks](../../src/liveness.rs), [symbolic proofs](../../src/prove/mod.rs) and [distributed comparisons](../../tests/reference/compare_distributed.mjs). First compare one queue of records across the original spec, native checker and each target. Include an explicit self-loop and break FIFO order and fairness independently.

## Language, values and modules

| ID | Support required | One check that distinguishes it |
| --- | --- | --- |
| T01 | Module layout, comments, operator notation, precedence, aliases and source spans | Compare parser acceptance and diagnostics on ambiguous expressions. |
| T02 | Constants, variables, declarations, definitions, parameters and operator arguments | Reject a higher-order operator with the wrong arity. |
| T03 | `EXTENDS`, `INSTANCE`, `WITH`, named instances, local definitions and nested modules | Instantiate a module twice with different substitutions and preserve scope. |
| T04 | `LET IN`, recursion, local functions, shadowing and capture avoidance | Substitute under a binder with the same name as a module variable. |
| T05 | Constant, state, action and temporal levels, substitution restrictions and priming | Reject illegal double priming and state operators used at the wrong level. |
| T06 | Mathematical values, Booleans, equality, strings, model values and distinctness | Test two configured model values and a value with the same printed text. |
| T07 | Sets, membership, comprehensions, images, union, intersection, difference, products and powersets | Build a set of sets. Check empty products and duplicate elimination. |
| T08 | Bounded and unbounded quantifiers, tuple binders, negation, implication and equivalence | Distinguish a finite enumeration from a theorem over all naturals. |
| T09 | `CHOOSE`, `IF`, `CASE` and `OTHER` | Check uniqueness only when specified. Allow different valid witnesses while preserving consistent choice. |
| T10 | Functions, domains, application, function sets and extensional equality | Compare functions constructed in different orders on equal domains. |
| T11 | Tuples, sequences, records, record sets, field selection and nested combinations | Preserve one-based indexing, empty sequences and records containing functions. |
| T12 | `EXCEPT`, nested updates, multiple updates and previous-value `@` | Change a nested record in a sequence and check untouched fields and old values. |
| T13 | Undefined and non-enumerable expressions, evaluation order and tool limitations | Separate a TLC evaluation error from a mathematical counterexample. |

## Actions, time and refinement

| ID | Support required | One check that distinguishes it |
| --- | --- | --- |
| T14 | Multiple initial states, nondeterministic next values, guards and simultaneous assignment | Compare all initial states and both outcomes of a nondeterministic swap. |
| T15 | `UNCHANGED`, stuttering and non-stuttering action formulas, subscript tuples and expression projections | Distinguish an explicit no-op, an implicit stutter and a hidden variable change. |
| T16 | `ENABLED`, existentially hidden next values and action composition | Test an enabled action whose intermediate state is hidden. |
| T17 | Invariants, action properties, deadlock, termination and infinite stuttering | A terminating model and an accidental deadlock must get the intended verdicts. |
| T18 | Arbitrary legal nesting of always, eventually, leads-to, Boolean combinations and action formulas | Test two branches whose witnesses cannot belong to one execution. |
| T19 | Weak and strong fairness on actions, quantified families and subscripted actions | An action enabled intermittently distinguishes strong from weak fairness. |
| T20 | Temporal quantification, hiding, history, prophecy and auxiliary variables | Relate two models where a direct state projection is insufficient. |
| T21 | Temporal assumptions, guarantees, implication, composition and vacuity | Make the assumptions inconsistent and report why the implication holds. |
| T22 | Refinement mappings, initial inclusion, enabled steps and stuttering | Reject an extra observable concrete step even if all state invariants hold. |
| T23 | Liveness refinement, fair divergence and projected infinite behaviors | Add an infinite internal loop that prevents required abstract progress. |
| T24 | Unbounded integer, sequence and process families, inductive invariants, ranking and proof decomposition | Check a parameterized theorem and invalidate one induction step. A finite cutoff needs its own proof. |

## TLC and standard modules

| ID | Support required | One check that distinguishes it |
| --- | --- | --- |
| T25 | Configuration files, specification selection, constants, overrides, constraints, assumptions and properties | Switch one override and compare the resulting transition relation. |
| T26 | Breadth-first exploration, depth-first iterative deepening, workers and distributed exploration | Compare full reachable graphs at equal bounds and record each search guarantee. |
| T27 | Symmetry, views, state constraints, action constraints and fingerprint storage | Compare reduced and unreduced runs using the mapping. Check unsupported fairness combinations. |
| T28 | Liveness search, accepting cycles, deadlock traces, trace minimization and replay | Replay prefix and cycle in both systems, including fairness at the loop boundary. |
| T29 | Seeded simulation, depth, trace count, replay and coverage | Replay one failing schedule. A sampled success cannot certify exhaustive safety. |
| T30 | Checkpoint and recovery, state directories, limits, cancellation and parallel isolation | Resume an interrupted run and compare its final graph with a fresh run. |
| T31 | CLI flags, exit statuses, structured tool messages, graph dumps, diagnostics and trace exploration | Read a dump with action labels. Detect a removed self-loop even with equal node counts. |
| T32 | Naturals, Integers, Reals and RealTime | Compare intervals, negative division, remainder, exponents, timers and time bounds in the applicable tool. |
| T33 | Sequences and FiniteSets | Check `Seq`, length, concatenation, append, head, tail, subsequence, selection, finiteness and cardinality. |
| T34 | Bags | Check set conversion, membership, copies, sum, difference, union, subbags, mapping and cardinality. |
| T35 | TLC, Randomization and Toolbox modules, Java overrides and operator extensions | Check printing, assertions, local storage, function combination, permutation, sorting, random choice and trace positions. |
| T36 | Native and generated state explorers for Rust, Go and TypeScript | Compare labeled successors, disabled actions and state values independently for every reachable state. |

## PlusCal, proofs and tools

| ID | Support required | One check that distinguishes it |
| --- | --- | --- |
| T37 | Both PlusCal syntaxes, translation, checksums and source maps | Translate equivalent algorithms in both syntaxes. Detect a stale translation. |
| T38 | Processes, process sets, local variables, labels, atomic steps, program counters and fairness labels | Move a label across two assignments and detect the new interleaving. |
| T39 | Procedures, macros, stacks, return, jumps, loops, conditionals and parallel assignments | Compare recursive calls and returns including saved locals. |
| T40 | `either`, `with`, await, assertions, skip and printing | Enumerate all choices. Map a failing assertion back to the original algorithm. |
| T41 | Theorems, lemmas, assumptions, proofs, hierarchical steps, names and scopes | Reject a reference to a fact outside its proof level. |
| T42 | `ASSUME PROVE`, `NEW`, `SUFFICES`, `TAKE`, `WITNESS`, `PICK`, `HAVE`, `CASE` and `QED` | Drop one branch and compare unresolved obligations. |
| T43 | `BY`, `DEF`, `USE`, `HIDE`, `ONLY`, omitted proofs, backend selection and obligation generation | Exclude a needed fact and ensure no hidden fact or unchecked step closes the proof. |
| T44 | Proof manager backends, library theorems, fingerprints, replay and dependency invalidation | Change a definition and reject a stale success from the previous obligation. |
| T45 | Toolbox projects, model editor, launch settings, error navigation, trace evaluation and proof status | Reopen a saved model and step from a counterexample to its source. |
| T46 | SANY parsing and semantic analysis, TLA2TeX, documentation, build tools and distribution | Compare semantic diagnostics and typeset an operator-rich module. |
| T47 | `LAMBDA`, `RECURSIVE`, labeled subexpressions and positional references | Select a subexpression under an operator argument and reject an out-of-scope reference. |
| T48 | Multiple roots, actions with several successors and distinct actions with identical endpoints | Start from two states. Compare every labeled edge, including parallel edges, in the native graph and each target. |
| T49 | TLC Java overrides and live `@TLAPlusOperator` extensions | Load an unchanged operator JAR on new inputs and compare lookup, arity, error and result handling. Track JVM requirements. |
| T50 | `CHECK_DEADLOCK`, coverage reports and versioned configuration keywords | Toggle the deadlock check. Compare counts per action and source expression and reject unknown settings. |
| T51 | PlusCal `define` blocks and translation options | Compare generated labels, termination obligations and config output under `-label`, `-termination` and `-nocfg`. |
| T52 | `OBVIOUS`, level-qualified `NEW`, Zenon, Isabelle, SMT and LS4 temporal reasoning | Compare individual backend obligations, including non-arithmetic proofs. Reject a bounded substitute for an unbounded claim. |

The Tools jar contains ten standard modules. The TLAPS library is a separate inventory. Compare an operator under the language semantics, TLC and proof tools separately. A failure to enumerate an infinite set in TLC cannot decide the corresponding theorem.
