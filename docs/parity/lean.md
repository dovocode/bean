# Lean 4 work list

[All work](README.md) · [Lean 4.34 reference](https://lean-lang.org/doc/reference/4.34.0/) · [Compiler and tests](https://github.com/leanprover/lean4/tree/v4.34.0) · [Mathlib](https://github.com/leanprover-community/mathlib4/tree/v4.34.0)

Start with [dependent values](../../tests/dependent_equality.rs), [theories](../../src/certify/theory.rs), [the kernel](../../src/lean/kernel.rs) and [Lean exports](../../tests/certified.sh). The first missing comparison is a Lean-originated indexed family that survives import, case analysis and export with its original type. Each row needs its own positive and negative cases.

## Terms and kernel

| ID | Support required | One check that distinguishes it |
| --- | --- | --- |
| L01 | Source modules, imports, visibility, namespaces, sections, variables and scoped opens | A private definition stays hidden in a downstream module. |
| L02 | Unicode, layout, syntax categories, precedence, notation and source positions | Import two conflicting notations. Resolve only the scoped one. |
| L03 | `Sort`, `Prop`, `Type`, universe parameters, successor, `max` and `imax` | Instantiate one definition at different levels. Reject a cyclic level equation. |
| L04 | Dependent functions, lambdas, lets, applications and substitution | A returned type depends on the argument even under shadowing. |
| L05 | Definitional equality, reduction under binders, unfolding, projections and eta rules | Compare convertible terms across a module boundary and test an opaque definition. |
| L06 | Impredicative propositions, proof irrelevance and allowed elimination | Accept a permitted singleton elimination and reject extracting forbidden data from a proof. |
| L07 | Equality, heterogeneous equality, congruence, transport and dependent pairs | Rewrite a vector length inside a second field. Reject an unrelated equality. |
| L08 | Inductives, parameters, indices, strict positivity, nesting and mutual families | Derive recursors for a nested family. Reject a negative occurrence. |
| L09 | Constructor disjointness, injectivity, no-confusion and recursor computation | Rule out an impossible constructor without discarding a reachable case. |
| L10 | Structures, inheritance, field notation, defaults, updates and extensionality | Update an inherited field and recheck all dependent fields. |
| L11 | Quotients, equivalence relations, lifts, induction and soundness | Reject a lift that distinguishes equivalent representatives. |
| L12 | Axioms, classical choice, propositional and functional extensionality | Compare transitive axioms of constructive and classical variants. |
| L13 | Trusted declarations, opacity, noncomputable, unsafe and partial definitions | An unsafe implementation cannot introduce a logical proof. |

## Elaboration and recursion

| ID | Support required | One check that distinguishes it |
| --- | --- | --- |
| L14 | Expected types, implicit, strict implicit, named, optional, instance and explicit arguments | Resolve a dependent argument from the result alone. Diagnose ambiguity. |
| L15 | Metavariables, delayed constraints, higher-order patterns, occurs and scope checks | Infer a reordered callback. Reject a solution referring to a local outside its scope. |
| L16 | Typeclass search, priorities, local instances, output parameters and diamonds | Backtrack to the second instance without leaking assignments from the first. |
| L17 | Coercion chains, dependent coercions, functions, sorts and overloaded literals | Insert the correct coercion for a numeral and reject a coercion cycle. |
| L18 | Dependent pattern matching, inaccessible patterns, guards, nested matches and equation compilation | Refine the motive by constructor and report a missing feasible branch. |
| L19 | Structural and mutual recursion, nested calls and generated equations | Prove equations across a mutual cycle and reject one edge that breaks descent. |
| L20 | Well-founded recursion, measures, lexicographic tuples, termination hints and decreasing goals | Show descent in a later component with earlier ones unchanged. Reject a reset. |
| L21 | Partial fixpoints and domain-specific recursion | Require the reference monotonicity obligations and compare unfolding laws. |
| L22 | Attributes, derivation, reducibility, options, open goals and error recovery | Derive instances in one file and check local settings do not leak into another. |
| L49 | Coinductive predicates, monotone operators and generated coinduction principles | Check a greatest fixed point and reject a non-monotone predicate. |
| L50 | Derived equality, decidability, hashing, ordering, display, reflection and JSON codecs | Generate instances for a recursive type. Detect a field missing a required instance. |

## Proof construction and extension

| ID | Support required | One check that distinguishes it |
| --- | --- | --- |
| L23 | Term proofs, `by`, `exact`, `refine`, `apply`, `intro`, `have`, `show` and placeholders | Compare the types and order of remaining goals after refinement. |
| L24 | `cases`, `induction`, `generalizing`, `rcases`, `obtain`, `constructor` and custom eliminators | Generalize a dependent hypothesis before the induction step. |
| L25 | `rw`, `rewrite`, `calc`, `conv`, `change`, `subst`, `congr`, `ext` and location controls | Rewrite only a selected occurrence under a binder. |
| L26 | `simp`, `simpa`, `dsimp`, simp sets, congruence rules, conditional rules and simprocs | Remove a local rewrite and show that the same goal now remains open. |
| L27 | `decide`, `native_decide`, reflection, `bv_decide` and certificate checking | Change one input bit and audit any native trust assumption. |
| L28 | `omega`, arithmetic simplification, casts and divisibility | Check integer and natural subtraction separately at zero. |
| L29 | `grind`, congruence closure, instantiation, arithmetic, case splits and limits | Require quantified instantiation and detect an inconsistent branch. |
| L30 | `mvcgen`, program specifications, invariant and verification condition generation | Weaken a loop invariant and identify the remaining obligation. |
| L31 | Search, `solve_by_elim`, library suggestions, `exact?`, `apply?` and suggested scripts | Replay each suggestion after removing all search state. |
| L32 | Goal selection, focus, sequencing, alternatives, repetition, rollback and failure | A failed first tactic must restore all goals for a fallback. |
| L33 | Syntax quotations, antiquotations, macros, hygiene and custom parsers | Expand a macro around a same-named local without capture. |
| L34 | Command, term and tactic elaborators, reflection, environment extensions and persistent attributes | Import a user-defined tactic in a clean downstream build and run it on new goals. |
| L35 | Mathlib arithmetic, including `ring`, `linarith`, `nlinarith`, `norm_num`, `positivity`, `field_simp`, `abel` and `linear_combination` | Exercise each registered tactic with its original hints and a missing side condition. |
| L51 | Call-by-value reduction, `cbv` simprocs and the Sym symbolic evaluation framework | Compare normal forms with a custom evaluation rule enabled and disabled. |
| L52 | `split`, `injection`, `unfold`, `delta`, `generalize`, `norm_cast`, `symm` and `rfl` | Check selected hypotheses, generated equalities and proof term dependencies. |
| L53 | Mathlib order, bounds, monotonicity, `gcongr`, `interval_cases`, `fin_cases`, `tauto` and `itauto` | Compare cases for an empty interval and endpoints included on one side only. |
| L54 | `fun_prop`, continuity, measurability, `simps`, `to_additive`, `to_dual` and generated lemmas | Compare names, types, attributes and automation after a downstream import. |

## Libraries, runtime and developer tools

| ID | Support required | One check that distinguishes it |
| --- | --- | --- |
| L36 | Init, Std, Lean and Lake modules, declarations, notation and initialization order | Rebuild from source and compare exported signatures and imports per module. |
| L37 | Mathlib, Archive, Counterexamples, tests and the pinned Lake dependency graph | Build every target. Run downstream imports including Aesop, Batteries, Qq and ProofWidgets. |
| L38 | Algebra, number theory, order, linear algebra, geometry, analysis, measure, probability, topology, categories, logic and all remaining Mathlib directories | Compare declarations by module, including theorem universes, assumptions and executable definitions. |
| L39 | Basic types, big integers, fixed-width words, strings, arrays, maps, sets, iterators and byte arrays | Compare signed overflow, Unicode indexing, iterator exhaustion and empty inputs. |
| L40 | Functors, applicatives, monads, transformers, `do`, exceptions, mutation and loops | Preserve state, early returns and exception order in a nested loop. |
| L41 | IO, tasks, synchronization, cancellation, processes, files and foreign functions | Compare cleanup and results when a worker fails. |
| L42 | Interpreter, compiler, native code, external declarations, reference counting and initialization | Compare evaluation, compiled execution and foreign callbacks for the same module. |
| L43 | `.olean` and `.ilean` artifacts, trust settings, imported proof checking and incremental snapshots | Reject a stale dependency and a modified declaration during clean import. |
| L44 | Lake projects, configuration, workspaces, packages, manifests, build facets, scripts, caching, lint, test and distribution | Change a transitive dependency and compare rebuilds with a clean build. |
| L45 | Lean CLI, REPL-style commands, diagnostics, profiling, dependency reporting and resource options | Compare machine-readable error ranges and cancellation with a bounded run. |
| L46 | Language server, completions, goals, widgets, RPC, hover, navigation, refactors and incremental edits | Edit an imported theorem. Confirm stale goals disappear without restarting. |
| L47 | Shared libraries, plugin registration, macro execution and metaprogram runtime | Load the unchanged plugin and solve an unseen goal with Lean absent. |
| L48 | LeanChecker, proof replay, theorem imports, statements and axiom dependencies | Weaken only Bean's checked statement and require the round trip to fail. |
| L55 | Std time, networking, DNS, HTTP, TCP, UDP, signals, timers, selection and asynchronous IO | Use controlled local endpoints and race a cancelled request with a timeout. |
| L56 | Std SAT, Boolean circuits, CNF conversion and satisfiability evidence | Change a gate and require the original certificate to fail. |
| L57 | Linters, docstrings, examples, explanations and generated documentation | Trigger each warning and compare source locations and local suppressions. |
| L58 | LeanIR, Leanc, code generation and linking | Build the same mixed project through both the command line and Lake. |
| L59 | Aesop rule sets, Batteries, Qq quotation and Plausible test generation | Run each package's tests and reuse its extensions from a fresh project. |
| L60 | LeanSearchClient, import-graph, ProofWidgets4 and lean4-cli | Test offline errors, graph output, interactive components and argument parsing separately. |

Expand each family using the [reference manual](https://lean-lang.org/doc/reference/4.34.0/), `src/Lean`, `tests`, `MathlibTest` and `lake-manifest.json`. Include every tactic form, configuration, diagnostic and upstream failure test. Keep source loading, proof replay and automatic proof search separate.
