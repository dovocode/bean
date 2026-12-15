# Bend 2 work list

[All work](README.md) · [Guide](https://github.com/BendLang/Bend/blob/v2.0.40/guide/GUIDE.md) · [Base](https://github.com/BendLang/Bend/blob/v2.0.40/bend2/base.bend) · [BendTT](https://github.com/BendLang/Bend/blob/v2.0.40/bend2/bendtt.lean) · [Tests](https://github.com/BendLang/Bend/tree/v2.0.40/tests)

Start with [single-use callbacks](../../tests/single_use_callbacks.rs), [templates](../../tests/templates.rs), [the evaluator](../../src/bend/eval.rs) and [scalar GPU computation](../../tests/reference/compare_gpu.sh). First pass a resource through a helper into competing branches. Compare the original Bend program and the Bean port. Rebuilding the resource changes the test.

## Language and proofs

| ID | Support required | One check that distinguishes it |
| --- | --- | --- |
| B01 | Layout, comments, identifiers, annotations, numeric and text literals, lists, tuples and operators | Check precedence and the required type annotation for overloaded arithmetic. |
| B02 | Local files, Base imports, aliases, namespaced definitions and package resolution | Distinguish two same-named definitions and reject a missing import. |
| B03 | Types, constructors, recursive data, parameters, indexed fields and kind annotations | Construct a type whose second field depends on the first. Reject the wrong index. |
| B04 | `Type`, `Data`, `Kind(q)`, `Quant`, erased, affine and reusable arguments and quantity minimum | Instantiate a generic reusable container with a handle and reject duplication. |
| B05 | Dependent and erased functions, pairs, sums, existentials and constructor matching | Recover a witness and use the proof specific to that witness. |
| B06 | Live versus dead checking, universe behavior and recursive occurrences | An erased derivation cannot produce live evidence of `Empty`. Test this in the Bend rules separately from Lean and Rocq. |
| B07 | Affine values, explicit reuse, aliasing, nested storage, discards and exclusive branches | Accept consumption on alternate branches. Reject consumption twice on one path. |
| B08 | Capturing closures, first-class functions and partial application where accepted | Return a closure over a file handle and reject invoking two aliases. |
| B09 | Destructuring lets, nested patterns, parallel matches, wildcard and natural offsets | Distinguish uncovered, unreachable and overlapping cases. |
| B10 | Compile-time templates, specialization, nested templates and capture restrictions | Forward a template through recursion and reject capture of a runtime-only argument. |
| B11 | Recursion, mutual calls, structural descent, runtime recursion and proof termination | Check terminating and looping variants from the upstream halt and stuck suites. |
| B12 | `@unsafe`, `?` definitions, foreign dependencies and proof isolation | An indirect unsafe dependency must not pass a trusted verdict. |
| B13 | `law`, matching definitions, `for`, `where`, `exs`, named goals and TODOs | Check a witness under its original premises and reject a missing proof. |
| B14 | Typed equality, inequality, reflexivity, rewriting and named rewrite motives | Rewrite a dependent field. Reject a proof for a different endpoint. |
| B15 | BendTT emission, independent verdicts, trusted definitions and dependency closure | Change only the checked term. Verify the re-export against the original law. |
| B16 | Pure normalization, compile-time evaluation, term display and diagnostics | Compare printed values and error positions on the parser, show and evaluation suites. |
| B17 | `do` blocks, parameterized monads, bind, let, return and short-circuiting | Run a custom non-IO monad with a failing intermediate operation. |

## Base library and effects

| ID | Support required | One check that distinguishes it |
| --- | --- | --- |
| B18 | Empty, Unit, Bool, Cmp, Either, Sigma, Pair, Maybe, Result, Poll, logic and equality helpers | Exercise every constructor and short-circuit failure path. |
| B19 | Nat, Word, U32, conversions, shifts, masks, division and bit operations | Compare zero, literal lowering, large naturals and word boundaries. |
| B20 | F32, casts, rounding, numeric functions and formatting | Compare signed zero, non-finite results and rounding boundaries under each backend. |
| B21 | Char, String, text parsing, formatting, Unicode and byte-preserving APIs | Round-trip a multi-byte character and a raw path that is invalid UTF-8. |
| B22 | Lists, searching, mapping, folding, sorting, maps and sets | Check short-circuit predicates, repeated keys, deletion and order of traversal. |
| B23 | Arrays by length and depth, defaults, indexing, writes, swaps, clone, map and ownership | Compare a non-power-of-two length with a depth allocation. Test boundary indices. |
| B24 | Shared array fork and join, atomic add, min, max, bitwise operations, exchange, compare-and-swap and floating add | Race two writers and check the permitted outcomes and return values. |
| B25 | IO composition, normal and error output, arguments, environment, exit, clocks, randomness and sleep | Capture stdout, stderr and status independently. Check missing variables and byte arguments. |
| B26 | Process execution, argument passing, input, output and failures | Pass a literal argument containing spaces. Handle a missing program. |
| B27 | Spawn, fork, join, timeouts, worker count and cleanup | Compare completion order constraints when a child fails or loses a timeout. |
| B28 | Channel capacity, blocking, nonblocking operations, closure and draining | Close a full channel. Recover an unsent value and drain the existing item once. |
| B29 | File modes, byte paths, reads, lines, writes, offsets, size, partial failures and close | Read at an offset without moving the stream position. Reject reuse after close. |
| B30 | TCP listeners and sockets, connect, accept, send, receive, bytes, polling, EOF and close | Use loopback to distinguish a short write, no data yet and a closed peer. |
| B31 | UDP bind, addressed send and receive, byte modes, polling and closure | Preserve the sender and a zero-length datagram. |
| B32 | Images, events, pointer and key input, text input, windows, fullscreen and frame lifecycle | Compare scripted frames and focus loss, including released inputs. |
| B33 | Audio streams, writes, close, app state, event folding, frame rendering and quit | Replay an event sequence and compare the final frame and cleanup. |
| B34 | Foreign C and JavaScript effect imports, registration, continuations and errors | Rebuild one effect for the pinned compiler. Check both implementations and missing handlers. |

## Compiler, runtime and tools

| ID | Support required | One check that distinguishes it |
| --- | --- | --- |
| B35 | Parallel bindings, recursive splitting, task scheduling, joins and thread controls | Compare single-thread and multithread results and confirm independent work ran concurrently. |
| B36 | Allocation, sharing, reclamation, stack behavior, heap limits and exhaustion | Run deep calls and repeated large tree workloads within a measured memory budget. |
| B37 | Native binary, C, JavaScript, ES module and web bundle output | Build, import and execute each product including non-IO exports and a bundled page. |
| B38 | Explicit device calls, CPU fallback, device selection, heap budget and paired GPU artifact | Remove the device artifact. Ensure fallback is reported and cannot satisfy device evidence. |
| B39 | Metal on Apple hardware and CUDA on supported Linux hardware | Run original parallel workloads on each backend. Record driver, device, memory, output and timings. |
| B40 | Shaders, tree-shaped data, reductions, atomic arrays, device transfers and display | Compare actual frame data and device results on uneven workloads, beyond scalar map and reduce. |
| B41 | Check-only mode, main normalization, compiled IO main, exit codes, guide, Base lookup and version | A file without main must check without executing unrelated effects. |
| B42 | Package naming, content hashes, linking, publishing, login and update workflows | Test against an isolated registry. Reject a wrong hash or unauthorized name without touching a live account. |
| B43 | Upstream tests, demos, evaluations, benchmarks, compiler safety and performance checks | Reproduce the upstream commands, measuring correctness first and recording failures and resource use. |
| B44 | Independent BendTT negative cases and trust boundaries | Run the grade, proof, halt and stuck suites. Corrupt a rewrite, erased witness or quantity and check the rejection stage. |
| B45 | Base declaration coverage | Index each type, law, definition and constructor. Verify every signature and compare every executable operation on boundary inputs. |
| B46 | Original C and JS effect handlers, blocking, deadlines and continuations | Build the unchanged effect source for this compiler. Race readiness with a timeout. Resume once and release the handle once. |
| B47 | In-place reuse and sharing of constructor storage | Compare unique and shared inputs under allocation tracing. Detect accidental copying, alias mutation or a second release. |
| B48 | Device eligibility and separate Bean WebGPU support | Reject illegal device code. Record an explicit CPU fallback separately. Compile and execute WGSL for G12 without crediting it as a CUDA or Metal run. |

Split every declaration in [Base](https://github.com/BendLang/Bend/blob/v2.0.40/bend2/base.bend) by kind, name and line. The installed 2.0.40 file has 24 top-level `type`, 76 `law` and 432 `def` lines. A law and its implementation can share a name. Compare the [effect implementations](https://github.com/BendLang/Bend/tree/v2.0.40/bend2/effs) and [shader guidance](https://github.com/BendLang/Bend/blob/v2.0.40/guide/SHADERS.md) separately. Recheck foreign interfaces on each compiler version.
