# Rocq and Coq work list

[All work](README.md) · [Rocq 9.2 manual sources](https://github.com/rocq-prover/rocq/tree/V9.2.0/doc/sphinx) · [Stdlib](https://github.com/rocq-prover/stdlib/tree/V9.2.0) · [MathComp](https://github.com/math-comp/math-comp/tree/mathcomp-2.6.0)

Start with [the exporter](../../src/certify/rocq.rs) and [proof comparisons](../../tests/reference/compare_proofs.sh). First import a Rocq relation indexed by a value. Prove a result by dependent elimination and reject a changed motive. A successful export alone leaves import and automation open.

## Kernel and Gallina

| ID | Support required | One check that distinguishes it |
| --- | --- | --- |
| R01 | Vernacular commands, Gallina terms, scopes, notation, grammar extensions and parsing precedence | Reuse a symbol in two scopes and verify which interpretation survives import. |
| R02 | `SProp`, `Prop`, `Set`, `Type`, relevance and elimination restrictions | Exercise strict proof irrelevance and reject forbidden elimination into data. |
| R03 | Universe constraints, cumulativity, polymorphic definitions, variance and template universes | Reuse a polymorphic definition at larger levels and reject a strict cycle. |
| R04 | Products, dependent functions, lets, substitution, conversion and reduction strategies | Compare convertible terms under nested binders and an opaque constant. |
| R05 | Equality, dependent transport, heterogeneous equality and dependent sums | Move a dependent pair along an equality without assuming uniqueness of equality proofs. |
| R06 | Parameters, indices, mutual and nested inductives, positivity and generated schemes | Accept a nested inductive accepted upstream and reject a disguised negative occurrence. |
| R07 | Pattern compilation, return clauses, impossible cases and dependent elimination | A changed return clause must fail at the dependent branch. |
| R08 | Coinductives, cofixpoints, guardedness, observations and bisimulation | Observe finite prefixes of a stream. Reject an unguarded recursive call. |
| R09 | Fixpoints, structural arguments, mutual recursion and guard reduction | Reject a call on an unchanged argument hidden behind a helper. |
| R10 | `Program`, obligations, well-founded functions, measures and functional induction | Generate all termination obligations and fail when one remains unsolved. |
| R11 | Records, primitive projections, eta rules and record updates through definitions | Compare projection reduction on a variable and a constructor. |
| R12 | Primitive integers, arrays, floats, strings and their reductions | Compare out-of-bounds array defaults and floating-point edge cases. |
| R13 | Kernel rewrite rules, enabled flags, matching and conversion | Check rule admission and resulting trust assumptions in each supported mode. |
| R14 | Sections, variables, contexts, generalization, modules, functors, sealing and substitution | Instantiate a functor twice. Reject access to a hidden component. |
| R15 | Implicit arguments, `Arguments`, coercions, canonical structures and packed classes | Recover a carrier through a projection and reject an ambiguous instance. |
| R16 | Typeclasses, priorities, modes, hint locality and backtracking | Remove a section-local instance and repeat resolution after module import. |
| R17 | Evars, higher-order unification, delayed constraints, holes and implicit generalization | Reject an escaping local and a cyclic evar assignment. |
| R44 | Sort polymorphism, sort quality variables and constraints on elimination | Check the upstream `SortQuality.v` and `sort_poly_elim_error.v` cases separately. |

## Interactive proofs, automation and plugins

| ID | Support required | One check that distinguishes it |
| --- | --- | --- |
| R18 | Proof state, bullets, braces, focus, shelving, undo, `Qed`, `Defined` and abort | A hidden goal prevents completion. Transparent and opaque bodies reduce differently. |
| R19 | `intros`, `apply`, `eapply`, `exact`, `refine`, `assert`, `pose`, `specialize` and context changes | Compare unresolved evars and named hypotheses after each step. |
| R20 | `destruct`, `induction`, `inversion`, `injection`, `discriminate`, `dependent destruction` and custom schemes | Recover the correct index equality after inverting a constructor. |
| R21 | `rewrite`, `replace`, `subst`, `autorewrite`, setoids, morphisms and generalized rewriting | Require a properness lemma before rewriting under a relation. |
| R22 | `cbn`, `cbv`, `lazy`, `simpl`, `unfold`, `vm_compute` and `native_compute` | Match normal forms and opacity settings under each engine. |
| R23 | `auto`, `eauto`, `trivial`, databases, priorities, depth bounds and custom hints | Make the proof depend on one imported hint and one exact depth. |
| R24 | `tauto`, `intuition`, `firstorder`, `rtauto`, `btauto` and `congruence` | Compare constructive, Boolean and first-order goals separately. |
| R25 | Micromega, `zify`, `lia`, `nia`, `lra` and `nra` | Check integer divisibility and rational bounds. Corrupt the arithmetic certificate. |
| R26 | `ring`, `field`, `nsatz` and algebraic reflection | A missing nonzero denominator condition keeps a field goal open. |
| R27 | Ltac1 syntax, evaluation, patterns, tactical composition, failure levels, recursion and quotation | A nested failure must backtrack to exactly the right enclosing tactic. |
| R28 | Ltac2 typed values, exceptions, control, quotations, external calls and Ltac1 bridges | Pass a goal between the two languages and restore state after failure. |
| R29 | SSReflect views, actions, occurrence selectors, intro patterns, reflection and small-scale proof scripts | Run the same view sequence with one premise removed. |
| R30 | OCaml plugins, grammar preprocessing, registration, command extensions, proof-state access and undo | Run a compiled extension on a new goal without Rocq installed. Undo its state change. |
| R31 | Plugin inventory, loads, syntax, number and string notation, derivation and `decide equality` | Map every `plugins/` entry to its commands. Link functional induction to R10 and extraction to R37. |
| R32 | Independent theorem checking, dependency closure and axiom accounting | Run `rocq check` and compare `Print Assumptions`. Reject hidden admissions or a stronger premise. |
| R33 | Functional extensionality, excluded middle, proof irrelevance and dependent equality assumptions | Recheck every affected law with additional axioms disabled. Keep conditional variants separate. |
| R45 | `Search`, `Print`, `Locate`, `About`, evaluation, inspection and option queries | Compare visible results before and after a section closes. |
| R46 | Ltac profiling and the Ltac2 standard library | Compare the tactic call tree and run the original Ltac2 modules. |
| R47 | Hierarchy Builder factories, builders, structures, instances and generated declarations | Build a new packed class and inspect the resulting canonical instances. |
| R48 | Rocq-Elpi and Elpi, logic variables, unification, quotations, commands and tactics | Execute a MathComp Elpi tactic against a new goal and audit its generated proof. |

## Projects and distribution

| ID | Support required | One check that distinguishes it |
| --- | --- | --- |
| R34 | Core theories, logical foundations, arithmetic hierarchies, real numbers, floats and modular numbers | Build each module and compare imported theorem statements under the original assumptions. |
| R35 | Lists, vectors, arrays, sets, finite maps, streams, relations, orders, sorting and well-founded libraries | Instantiate a generic library functor on a fresh ordered type. |
| R36 | MathComp boot, order, SSReflect, algebra, finite groups, fields, solvable groups and representation theory | Build every package including Hierarchy Builder and Elpi dependencies. Run its tests. |
| R37 | Extraction to each supported language, erasure, mappings, module boundaries and separate compilation | Compile and run extracted programs. Check erased proofs cannot affect results. |
| R38 | `Require`, `Import`, `Export`, logical paths, load paths, project files and compatibility aliases | Move a project and resolve its transitive dependencies without the old build tree. |
| R39 | `.vo`, `.vos`, `.vok`, native artifacts and dependency validation | Invalidate one dependency. A quick build cannot certify a deferred proof. |
| R40 | Compilation, REPL, checking, native precompilation, makefiles, dependency output and worker management | Compare a clean parallel build, an incremental build and an interrupted build. |
| R41 | Documentation, grammar preprocessing, timing, word counts, inspection and TeX commands | Run each original command and compare the produced artifact and warnings. |
| R42 | IDE protocol, interactive navigation, document state, asynchronous checking and error recovery | Edit a completed proof while a later proof is running. Discard its stale result. |
| R43 | Historical soundness failures, complexity tests, expected errors and compatibility flags | Run the original success, failure, bug, checker and output suites with their options. |

Use the [plugin tree](https://github.com/rocq-prover/rocq/tree/V9.2.0/plugins) and [test suite](https://github.com/rocq-prover/rocq/tree/V9.2.0/test-suite) to split these families into version-specific cases. Record older Coq compatibility modes separately from the pinned Rocq release.
