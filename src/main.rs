mod bend;
mod certify;
mod check;
#[cfg(not(feature = "wasm"))]
mod editor;
#[cfg(not(feature = "wasm"))]
mod effects;
mod generate;
mod imports;
mod lean;
#[cfg(any(unix, windows))]
mod library;
mod liveness;
mod model;
mod parser;
mod plugin_library;
mod prove;
mod text;
#[cfg(feature = "wasm")]
mod wasm;

use bend::gpu::{Backend, Mode};
use generate::Target;
use model::ClaimKind;
use std::collections::HashMap;
use std::path::Path;
use std::time::Instant;
use std::{env, fs, process::ExitCode};

const USAGE: &str = "Usage:
  bean --version
  bean list <program.bean>
  bean simulate <model.bean> [--seed N] [--depth N] [--traces N] [--check-deadlock] [--param NAME=INT]...
  bean check   <file.bean> [--graph | --coverage] [--check-deadlock] [--max-states N] [--param NAME=INT]...
  bean prove   <file.bean> [--max-k N] [--max-states N] [--show-proof] [--verdict] [--emit-proof-terms]
  bean verdict <file.bean> [--show-proof] [--emit-proof-terms | --all [--json]]
  bean format  <file.bean> [--check]
  bean refine  <concrete.bean> <abstract.bean> [--map \"ABS_FIELD = CONC_EXPR\"]... [--hide FIELD]... [--check-liveness] [--max-states N] [--param NAME=INT]...
  bean gpu <program.bean> <map|reduce> <function> [--backend egl|opencl]  (integers from stdin)
  bean interact <theory.bean>
  bean editor <theory.bean|model.bean>  (send increasing revision numbers on stdin)
  bean effects <script.bean>
  bean check <model.bean> [--resume FILE] [--checkpoint NEW_FILE [--pause-after LAYERS]]
  bean type <theory.bean> <term>
  bean emit bean <theory.bean> [--plugin NAME=PATH]...
  bean emit helper <theory.bean> [--offline] [--plugin NAME=PATH]...
  bean replay <theory.bean> <saved.bean>
  bean emit lean <file.bean>
  bean emit rocq <file.bean> [--no-funext | --funext-premise]
  bean run     <file.bean> <expr> [--verify-parallel]
  bean emit    <rust|go|typescript|wgsl|metal|cuda> <file.bean> [--max-states N] [--param NAME=INT]... [--prove] [--max-k N]

Start with a working example:
  bean verdict examples/booking.bean
  bean check examples/booking_window.bean

Verification limits:
  Bean covers parts of Lean 4, Coq/Rocq, Bend 2 and TLA+.
  Native plugins need a compatible execution environment.
  No search can decide every claim. 'inconclusive' means Bean found neither
  a proof nor a verified counterexample. Bean exits with an error and blocks export.

Programs ('program', 'laws', 'proofs'):
  check / prove checks the functions and tries to prove every claim.
  verdict also rechecks the proofs and fails if there is nothing to prove.
  run checks the program and evaluates an expression.
  emit lean / emit rocq write source without running external checkers.
  Try bean emit lean examples/orders.bean or bean emit rocq examples/orders.bean.
  gpu uses EGL on Linux and OpenCL on macOS and Windows. Bean checks the result on the CPU.

Theories and populations:
  verdict checks each proof. Use --show-proof to see the proof goals.
  On a theory, verdict --all checks later laws even if a proof fails.
  Exit 0 means all verified, 2 means unverified, 3 means at least one disproved.
  Exit 1 means the command could not complete.
  type checks a term and prints its type. run reduces the term.
  interact tries proof steps on an unfinished final law.
  For theories, --search-budget N sets attempts per search or inference (default 4096).
  --search-budget unlimited tries deeper proofs without an attempt limit.
  --timeout-ms N limits each search or helper (default 30000). Use unlimited for no deadline.
  --no-funext exports a theory to Rocq without functional extensionality.
  --funext-premise makes functional extensionality an explicit theorem argument in Rocq.
  --offline tries Bean proof search for missing helpers and rejects executables.
  --plugin NAME=PATH registers a .bean helper, trusted executable or Bean shared library.
  Shared libraries use bean_prove_v1 from include/bean_plugin.h by default.
  --plugin-entry NAME=SYMBOL:TYPE selects a trusted C function (bean, text, callback, u64 or f64).
  On x86-64, prefix the symbol with sysv64/ or win64/ to select the calling convention.
  NAME=hypot(f64,f64):f64 runs directly. Mixed signatures use libffi on x86-64 or ARM64 Linux.
  --plugin-worker NAME=BEAN_PATH selects a compatible Bean binary for a native library.
  With --plugin-worker, --plugin-host runs the worker through a host such as QEMU.
  --plugin-protocol NAME=python calls prove(goal) in a trusted Python module or extension.
  --plugin-protocol NAME=node calls prove(goal) in a trusted Node module or addon.
  --plugin-protocol NAME=z3|cvc5|smtlib asks an SMT-LIB solver for natural numbers.
  The optional WebAssembly build runs .wasm helpers as WASI Preview 1 commands.
  --plugin-host NAME=PROGRAM runs the plugin through a trusted host.
  --host-arg NAME=VALUE adds one host argument before the plugin path. Repeat in order.
  emit bean saves a standalone theory with the proof steps filled in.
  emit helper turns checked suggestions into reusable Bean search rules.
  replay checks those proofs against the current declarations without plugins.
  emit lean writes Lean source for optional independent checking.
  emit rocq exports a checked theory, including replayed helper steps.
  For populations, prove checks every size. Use --max-states to limit the search.
  --max-k limits the steps in a population progress counterexample (default 8).
  check --param GROUP=SIZE explores one size. emit rust, go or typescript checks all sizes.

Signals ('temporal'):
  verdict checks each claim over all infinite signal sequences satisfying the assumptions.
  Use --max-states to limit the search and --show-proof to see each result.

Models ('model'):
  check explores reachable states and tests safety and progress, including 'on every run'.
  prove checks safety and supported progress claims for all valid parameter values.
  refine checks that each concrete step is allowed by the abstract model.

emit verifies the model or program and writes a compiled module to stdout.";

const DEFAULT_LIMIT: usize = 100_000;
const DEFAULT_MAX_K: usize = 8;

enum Command {
    Check,
    List,
    Prove,
    Verdict,
    Refine(String),
    Run(String),
    Emit(Target),
    Bean,
    Helper,
    Replay(String),
    Lean,
    Rocq,
    Interact,
    Type(String),
    Gpu(Mode, String, Backend),
}

struct Options {
    theory: certify::TheoryOptions,
    limit: usize,
    max_k: usize,
    use_prove: bool,
    verify_parallel: bool,
    show_proof: bool,
    all: bool,
    verdict: bool,
    emit_proof_terms: bool,
    check_liveness: bool,
    graph: bool,
    coverage: bool,
    deadlock: bool,
    sample: Option<check::simulation::Sample>,
    json: bool,
    params: HashMap<String, i32>,
    refine_maps: Vec<(String, String)>,
    hidden: Vec<String>,
    checkpoint: check::checkpoint::Options,
}

fn parse_args(args: &[String]) -> Result<(Command, String, Options), String> {
    let mut theory = certify::TheoryOptions::default();
    let mut entries = Vec::new();
    let mut workers = Vec::new();
    let mut protocols = Vec::new();
    let mut hosts = Vec::new();
    let mut host_args = Vec::new();
    let mut offline = false;
    let mut backend = None;
    let mut positional: Vec<&str> = Vec::new();
    let mut limit = DEFAULT_LIMIT;
    let mut max_k = DEFAULT_MAX_K;
    let mut use_prove = false;
    let mut verify_parallel = false;
    let mut show_proof = false;
    let mut all = false;
    let mut verdict = false;
    let mut emit_proof_terms = false;
    let mut check_liveness = false;
    let mut graph = false;
    let mut coverage = false;
    let mut deadlock = false;
    let mut sample = (args.first().map(String::as_str) == Some("simulate")).then_some(
        check::simulation::Sample { seed: 0, depth: 100, traces: 1 }
    );
    let mut json = false;
    let mut params: HashMap<String, i32> = HashMap::new();
    let mut refine_maps: Vec<(String, String)> = Vec::new();
    let mut hidden = Vec::new();
    let mut checkpoint = check::checkpoint::Options::default();

    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        if sample.is_some() && arg.starts_with('-')
            && !matches!(arg, "--param" | "--seed" | "--traces" | "--depth" | "--check-deadlock")
        {
            return Err(format!("unsupported simulation option '{arg}'"));
        }
        match arg {
            "--checkpoint" | "--resume" | "--pause-after" => {
                let value = args.get(i + 1).ok_or_else(|| format!("{arg} needs a value"))?;
                checkpoint.set(arg, value)?;
                i += 2;
            }
            "--coverage" => { coverage = true; i += 1; }
            "--check-deadlock" => { deadlock = true; i += 1; }
            "--seed" | "--depth" | "--traces" => {
                let opts = sample.as_mut().ok_or_else(|| format!("{arg} requires 'bean simulate'"))?;
                let invalid = || format!("expected a nonnegative integer after {arg}");
                let value = args.get(i + 1).ok_or_else(invalid)?;
                match arg {
                    "--seed" => opts.seed = value.parse().map_err(|_| invalid())?,
                    "--depth" => opts.depth = value.parse().map_err(|_| invalid())?,
                    _ => opts.traces = value.parse().ok().filter(|n| *n > 0)
                        .ok_or("--traces needs a positive integer")?,
                }
                i += 2;
            }
            "--search-budget" => {
                let value = args.get(i + 1).ok_or("--search-budget needs N or unlimited")?;
                theory.set_budget(value)?;
                i += 2;
            }
            "--timeout-ms" => {
                theory.set_timeout(
                    args.get(i + 1)
                        .ok_or("--timeout-ms needs a positive integer or unlimited")?,
                )?;
                i += 2;
            }
            flag @ ("--no-funext" | "--funext-premise") => {
                if theory.funext != certify::Funext::Axiom {
                    return Err("give only one of --no-funext and --funext-premise".into());
                }
                theory.funext = if flag == "--no-funext" {
                    certify::Funext::Disabled
                } else {
                    certify::Funext::Premise
                };
                i += 1;
            }
            "--offline" => {
                offline = true;
                i += 1;
            }
            "--plugin" => {
                theory.register(args.get(i + 1).ok_or("--plugin needs NAME=PATH")?)?;
                i += 2;
            }
            "--plugin-protocol" => {
                protocols.push(
                    args.get(i + 1)
                        .ok_or("--plugin-protocol needs NAME=PROTOCOL")?
                        .as_str(),
                );
                i += 2;
            }
            "--plugin-worker" => {
                workers.push(
                    args.get(i + 1)
                        .ok_or("--plugin-worker needs NAME=BEAN_PATH")?
                        .as_str(),
                );
                i += 2;
            }
            "--plugin-entry" => {
                entries.push(
                    args.get(i + 1)
                        .ok_or("--plugin-entry needs NAME=SYMBOL:TYPE")?
                        .as_str(),
                );
                i += 2;
            }
            "--plugin-host" => {
                hosts.push(
                    args.get(i + 1)
                        .ok_or("--plugin-host needs NAME=PROGRAM")?
                        .as_str(),
                );
                i += 2;
            }
            "--host-arg" => {
                host_args.push(
                    args.get(i + 1)
                        .ok_or("--host-arg needs NAME=VALUE")?
                        .as_str(),
                );
                i += 2;
            }
            "--backend" => {
                if backend.is_some() {
                    return Err("give --backend only once".into());
                }
                let value = args.get(i + 1).ok_or("--backend needs egl or opencl")?;
                backend = Some(value.as_str());
                i += 2;
            }
            "--max-states" => {
                let count = args
                    .get(i + 1)
                    .ok_or_else(|| "--max-states needs a positive integer".to_string())?;
                limit = count
                    .parse::<usize>()
                    .ok()
                    .filter(|&n| n > 0)
                    .ok_or_else(|| {
                        format!("--max-states needs a positive integer, got '{count}'")
                    })?;
                i += 2;
            }
            "--max-k" => {
                let count = args
                    .get(i + 1)
                    .ok_or_else(|| "--max-k needs a positive integer".to_string())?;
                max_k = count
                    .parse::<usize>()
                    .ok()
                    .filter(|&n| n > 0)
                    .ok_or_else(|| format!("--max-k needs a positive integer, got '{count}'"))?;
                i += 2;
            }
            "--prove" => {
                use_prove = true;
                i += 1;
            }
            "--verify-parallel" => {
                verify_parallel = true;
                i += 1;
            }
            "--all" => {
                all = true;
                i += 1;
            }
            "--show-proof" => {
                show_proof = true;
                i += 1;
            }
            "--verdict" => {
                verdict = true;
                i += 1;
            }
            "--emit-proof-terms" => {
                emit_proof_terms = true;
                i += 1;
            }
            "--json" => {
                json = true;
                i += 1;
            }
            "--graph" => {
                graph = true;
                i += 1;
            }
            "--check-liveness" => {
                check_liveness = true;
                i += 1;
            }
            "--param" => {
                let spec = args
                    .get(i + 1)
                    .ok_or_else(|| "--param needs NAME=INT".to_string())?;
                let Some((name, val_str)) = spec.split_once('=') else {
                    return Err(format!("--param expects NAME=INT, got '{spec}'"));
                };
                let norm_name = name.split_whitespace().collect::<Vec<_>>().join(" ");
                let val = val_str.trim().parse::<i32>().map_err(|_| {
                    format!("--param '{norm_name}' needs a 32-bit integer, got '{val_str}'")
                })?;
                params.insert(norm_name, val);
                i += 2;
            }
            "--hide" => {
                let name = args.get(i + 1).ok_or("--hide needs an abstract field")?;
                if hidden.contains(name) {
                    return Err(format!("duplicate --hide '{name}'"));
                }
                hidden.push(name.clone());
                i += 2;
            }
            "--map" => {
                let spec = args
                    .get(i + 1)
                    .ok_or_else(|| "--map needs \"ABS_FIELD = CONC_EXPR\"".to_string())?;
                let Some((lhs, rhs)) = spec.split_once('=') else {
                    return Err(format!(
                        "--map expects \"ABS_FIELD = CONC_EXPR\", got '{spec}'"
                    ));
                };
                let norm_lhs = lhs.split_whitespace().collect::<Vec<_>>().join(" ");
                if norm_lhs.is_empty() || rhs.trim().is_empty() {
                    return Err(format!(
                        "--map expects non-empty \"ABS_FIELD = CONC_EXPR\", got '{spec}'"
                    ));
                }
                refine_maps.push((norm_lhs, rhs.trim().to_string()));
                i += 2;
            }
            other if other.starts_with('-') => {
                return Err(format!("Unknown option '{other}'.\n{USAGE}"));
            }
            pos => {
                positional.push(pos);
                i += 1;
            }
        }
    }

    theory.configure_plugins(&hosts, &host_args, &workers, &entries, &protocols)?;
    if offline {
        theory.use_offline_search()?;
    }
    if backend.is_some() && positional.first() != Some(&"gpu") {
        return Err("--backend applies only to bean gpu".into());
    }
    let (command, path) = match positional.as_slice() {
        ["simulate", path] if sample.is_some() => (Command::Check, (*path).to_string()),
        ["list", path] if args.len() == 2 => (Command::List, (*path).to_string()),
        ["check", path] => (Command::Check, (*path).to_string()),
        ["prove", path] => (Command::Prove, (*path).to_string()),
        ["verdict", path] => (Command::Verdict, (*path).to_string()),
        ["refine", concrete, abstract_path] => {
            (Command::Refine((*abstract_path).to_string()), (*concrete).to_string())
        }
        ["run", path, expr] => (Command::Run((*expr).to_string()), (*path).to_string()),
        ["emit", "helper", path] => (Command::Helper, (*path).to_string()),
        ["emit", "bean", path] => (Command::Bean, (*path).to_string()),
        ["replay", path, proof] => (Command::Replay((*proof).into()), (*path).to_string()),
        ["emit", "rocq", path] => (Command::Rocq, (*path).to_string()),
        ["emit", "lean", path] => (Command::Lean, (*path).to_string()),
        ["gpu", path, mode, name] => {
            let mode = match *mode {
                "map" => Mode::Map,
                "reduce" => Mode::Reduce,
                _ => return Err("choose 'map' or 'reduce' for GPU compute".into()),
            };
            (
                Command::Gpu(mode, (*name).into(), Backend::select(backend)?),
                (*path).into(),
            )
        }
        ["type", path, term] => (Command::Type((*term).into()), (*path).into()),
        ["interact", path] => (Command::Interact, (*path).to_string()),
        ["emit", target, path] => {
            let target = match *target {
                "rust" => Target::Rust,
                "go" => Target::Go,
                "typescript" => Target::TypeScript,
                "wgsl" => Target::Wgsl,
                "metal" => Target::Metal,
                "cuda" => Target::Cuda,
                _ => {
                    return Err(format!(
                        "Unknown target '{target}'. Choose rust, go, typescript, wgsl, metal, cuda, bean, helper, lean or rocq."
                    ));
                }
            };
            (Command::Emit(target), (*path).to_string())
        }
        _ => return Err(USAGE.to_owned()),
    };

    if !hidden.is_empty() && (!matches!(command, Command::Refine(_)) || check_liveness) {
        return Err("--hide requires safety refinement without --check-liveness".into());
    }
    if theory.funext != certify::Funext::Axiom && !matches!(command, Command::Rocq) {
        return Err("--no-funext and --funext-premise require 'bean emit rocq' on a theory".into());
    }
    Ok((
        command,
        path,
        Options {
            theory,
            limit,
            max_k,
            use_prove,
            verify_parallel,
            show_proof,
            all,
            verdict,
            emit_proof_terms,
            check_liveness,
            graph,
            deadlock,
            coverage,
            sample,
            json,
            params,
            refine_maps,
            hidden,
            checkpoint,
        },
    ))
}

fn resolve_params(
    model: &model::Model,
    supplied: &HashMap<String, i32>,
) -> Result<Vec<i32>, String> {
    for key in supplied.keys() {
        if !model.params.iter().any(|p| &p.name == key) {
            return Err(format!("{}: unknown parameter '{key}'", model.name));
        }
    }
    let mut values = Vec::with_capacity(model.params.len());
    for param in &model.params {
        let Some(&v) = supplied.get(&param.name) else {
            return Err(format!(
                "{}: missing --param '{}'=INT (or use 'bean prove' for an unbounded proof)",
                model.name, param.name
            ));
        };
        values.push(v);
    }
    Ok(values)
}

fn format_claim_line(claim: &model::Claim) -> String {
    match claim.kind {
        ClaimKind::Invariant(_) | ClaimKind::Transition(_) | ClaimKind::LeadsTo { .. } => {
            if claim.label.starts_with("never ")
                || claim.label.starts_with("line ")
                || claim.label.starts_with("once ")
                || claim.label.starts_with("whenever ")
                || claim.label.starts_with("for every ")
                || claim.label.starts_with('[')
            {
                format!("  {}", claim.label)
            } else {
                format!("  always {}", claim.label)
            }
        }
        ClaimKind::EveryRun(_)
        | ClaimKind::Eventually { .. }
        | ClaimKind::AlwaysEventually(_)
        | ClaimKind::EventuallyAlways(_)
        | ClaimKind::LeadsToAlways { .. }
        | ClaimKind::NoDeadlock { .. } => format!("  {}", claim.label),
    }
}

fn run_program(command: Command, path: &str, opts: Options) -> Result<(), String> {
    let is_verdict = matches!(command, Command::Verdict) || opts.verdict;
    let mut program = lean::parser::parse_program_from_path(Path::new(path)).map_err(|e| {
        if is_verdict {
            format!("SOME PROOFS FAIL\n{path}: {e}")
        } else {
            format!("{path}: {e}")
        }
    })?;
    if is_verdict && program.theorems.is_empty() {
        return Err(format!("SOME PROOFS FAIL\n{path}: no laws or theorems to verify"));
    }
    let verified = lean::prover::verify_program(&program).map_err(|e| {
        if is_verdict {
            format!("SOME PROOFS FAIL\n{}: {e}", program.name)
        } else {
            format!("{}: {e}", program.name)
        }
    })?;

    // Every program command must agree on which proofs are valid.
    lean::kernel::verify_program_proofs(&program, &verified.proof_terms)
        .map_err(|e| format!("SOME PROOFS FAIL\n{}: {e}", program.name))?;

    if matches!(command, Command::Lean | Command::Rocq) {
        for proof in &verified.proof_terms {
            proof.require_exportable()?;
        }
    }
    match command {
        Command::List => print!("{}", lean::list::declarations(&program)),
        Command::Check | Command::Prove | Command::Verdict => {
            if is_verdict {
                let laws_count = program.theorems.iter().filter(|t| t.is_law).count();
                println!(
                    "ALL PROOFS CHECK (kernel verified: {} — {} laws, {} total theorems across {} proof cases).",
                    program.name,
                    laws_count,
                    verified.theorems_proved,
                    verified.cases_discharged,
                );
            } else {
                println!(
                    "Proved {} ({} data types, {} functions, {} theorems across {} proof cases).",
                    program.name,
                    program.types.len(),
                    program.functions.len(),
                    verified.theorems_proved,
                    verified.cases_discharged,
                );
            }
            for cert in &verified.certificates {
                if opts.show_proof {
                    let lemmas = if cert.lemmas_used.is_empty() {
                        String::new()
                    } else {
                        format!("; using {}", cert.lemmas_used.join(", "))
                    };
                    println!(
                        "  theorem {}  [{}{}; cases: {}]",
                        cert.theorem,
                        cert.strategy,
                        lemmas,
                        cert.cases.join(", ")
                    );
                } else {
                    println!("  theorem {}", cert.theorem);
                }
            }
            if opts.emit_proof_terms {
                println!("\n--- Proof Terms (kernel-checked) ---");
                for (thm, term) in program.theorems.iter().zip(verified.proof_terms.iter()) {
                    print!("{}", term.render(&program, thm));
                }
            }
        }
        Command::Gpu(mode, name, backend) => {
            lean::parser::specialize(&mut program, None)?;
            bend::gpu::run(&program, mode, &name, backend)?;
        }
        Command::Run(expr_str) => {
            let (mut expr, ty) = lean::parser::parse_standalone_expr(&mut program, &expr_str)
                .map_err(|e| format!("expression error: {e}"))?;
            // Compare specialized execution against the original callback semantics.
            let reference = (opts.verify_parallel && program.functions.iter().any(|f| f.template_count() > 0))
                .then(|| (program.clone(), expr.clone()));
            lean::parser::specialize(&mut program, Some(&mut expr))?;
            let env = HashMap::new();
            let started = Instant::now();
            let res = bend::eval::eval_parallel(&program, &expr, &env)?;
            let elapsed = started.elapsed();

            if opts.verify_parallel {
                let seq = match &reference {
                    Some((source, entry)) => bend::eval::eval_sequential(source, entry, &env)?,
                    None => bend::eval::eval_sequential(&program, &expr, &env)?,
                };
                if seq != res.value {
                    return Err(format!(
                        "parallel confluence mismatch: parallel={} vs sequential={}",
                        res.value.format(&program),
                        seq.format(&program)
                    ));
                }
            }
            println!(
                "{} : {} ({} parallel tasks, {:.2}ms{})",
                res.value.format(&program),
                program.type_name(ty),
                res.parallel_tasks,
                elapsed.as_secs_f64() * 1000.0,
                if opts.verify_parallel {
                    ", sequential==parallel verified"
                } else {
                    ""
                }
            );
        }
        Command::Rocq => certify::emit_rocq(&program, &verified.proof_terms)?,
        Command::Lean => certify::emit_program(&program, &verified.proof_terms)?,
        Command::Bean | Command::Helper | Command::Replay(_) | Command::Interact | Command::Type(_) => unreachable!(),
        Command::Refine(_) => {
            return Err(format!(
                "{path}: 'bean refine' expects two TLA+ 'model NAME' files"
            ));
        }
        Command::Emit(target) => {
            lean::parser::specialize(&mut program, None)?;
            print!("{}", lean::codegen::generate_program(&program, target)?);
        }
    }
    Ok(())
}

fn check_model(mut model: model::Model, opts: &Options) -> Result<(), String> {
    if opts.deadlock {
        model.claims.push(model::Claim {
            label: "never deadlocks".into(),
            kind: ClaimKind::NoDeadlock { unless: None },
        });
    }
    let model = &model;
    let param_vals = resolve_params(model, &opts.params)?;
    if let Some(sample) = &opts.sample {
        return check::simulation::simulate(model, &param_vals, sample);
    }
    let graph = check::verify_with_checkpoint(model, opts.limit, &param_vals, &opts.checkpoint)
        .map_err(|error| format!("{}: {error}", model.name))?;
    if opts.graph {
        use std::io::{self, Write};
        return match io::stdout().lock().write_all(generate::dot(model, &graph).as_bytes()) {
            Ok(()) => Ok(()),
            Err(error) if error.kind() == io::ErrorKind::BrokenPipe => Ok(()),
            Err(error) => Err(format!("cannot write graph: {error}")),
        };
    }
    if opts.coverage {
        let mut counts = vec![0; model.actions.len()];
        for &(id, _) in graph.edges.iter().flatten() {
            counts[id] += 1;
        }
        print!("{}", check::simulation::coverage(model, &counts));
    }
    let transitions: usize = graph.edges.iter().map(Vec::len).sum();
    let sym_note = if model.symmetric_groups.is_empty() {
        ""
    } else if model.claims.iter().any(model::Claim::is_temporal) {
        " (member identities kept for temporal checks)"
    } else {
        " (symmetry-reduced)"
    };
    println!(
        "Verified {} across {} reachable states{sym_note} and {transitions} enabled transitions.",
        model.name,
        graph.states.len()
    );
    for claim in &model.claims {
        println!("{}", format_claim_line(claim));
    }
    Ok(())
}

fn with_imports<T>(
    path: &str,
    source: &str,
    check: impl FnOnce(&str, &dyn Fn(usize) -> crate::imports::SourceLine) -> Result<T, String>,
) -> Result<T, String> {
    if certify::has_imports(source) {
        imports::with_locations(Path::new(path), imports::Kind::Theory, check)
    } else {
        check(source, &imports::SourceLine::local)
    }
    .map_err(|error| format!("{path}: {error}"))
}

// Only normalize whitespace that every Bean parser discards. Keep line numbers stable.
fn format_file(args: &[String]) -> Result<ExitCode, String> {
    let (path, check) = match args {
        [path] => (path, false),
        [path, flag] if flag == "--check" => (path, true),
        [flag, path] if flag == "--check" => (path, true),
        _ => return Err("Usage: bean format <file.bean> [--check]".into()),
    };
    let source = fs::read_to_string(path).map_err(|error| format!("{path}: {error}"))?;
    let mut formatted = String::with_capacity(source.len());
    for line in source.lines() {
        formatted.push_str(line.trim_end_matches([' ', '\t']));
        formatted.push('\n');
    }
    if check {
        if formatted != source {
            return Err(format!("{path}: run 'bean format {path}' to see the formatted file"));
        }
    } else {
        use std::io::{self, Write};
        io::stdout().lock().write_all(formatted.as_bytes()).map_err(|error| error.to_string())?;
    }
    Ok(ExitCode::SUCCESS)
}

fn run(args: &[String]) -> Result<ExitCode, String> {
    if let Some(result) = plugin_library::worker(args) {
        return result.map(|()| ExitCode::SUCCESS);
    }
    #[cfg(feature = "wasm")]
    if let Some(result) = wasm::worker(args) {
        return result.map(|()| ExitCode::SUCCESS);
    }
    if matches!(args, [flag] if flag == "--version" || flag == "-V") {
        println!("bean {}", env!("CARGO_PKG_VERSION"));
        return Ok(ExitCode::SUCCESS);
    }
    if matches!(args, [flag] if flag == "-h" || flag == "--help") {
        println!("{USAGE}");
        return Ok(ExitCode::SUCCESS);
    }

    #[cfg(not(feature = "wasm"))]
    if let [command, path] = args {
        if command == "effects" {
            return effects::run(path).map(|()| ExitCode::SUCCESS);
        }
        if command == "editor" {
            return editor::serve(path).map(|()| ExitCode::SUCCESS);
        }
    }
    if args.first().is_some_and(|s| s == "format") {
        return format_file(&args[1..]);
    }
    let (command, path, opts) = parse_args(args)?;
    if opts.json && !opts.all {
        return Err("--json requires 'bean verdict --all' on a theory".into());
    }
    let source = fs::read_to_string(&path).map_err(|error| format!("{path}: {error}"))?;

    if opts.checkpoint.active() && (!matches!(command, Command::Check) || opts.sample.is_some()
        || lean::parser::is_program_source(&source) || certify::recognizes(&source)) {
        return Err("checkpoints require a finite 'bean check' on a model".into());
    }

    if opts.coverage && opts.graph {
        return Err("choose --coverage or --graph".into());
    }
    if (opts.graph || opts.coverage || opts.deadlock || opts.sample.is_some())
        && (!matches!(command, Command::Check)
            || lean::parser::is_program_source(&source)
            || (certify::recognizes(&source) && opts.params.is_empty()))
    {
        if opts.graph {
            return Err("--graph requires a finite model check or a population with --param".into());
        }
        return Err("simulation, coverage and deadlock checks require a model or a population with --param".into());
    }
    if opts.all {
        if !matches!(command, Command::Verdict) || !certify::is_theory(&source) {
            return Err("--all requires 'bean verdict' on a theory".into());
        }
        if opts.emit_proof_terms || !opts.params.is_empty() {
            return Err("--all cannot be combined with --emit-proof-terms or --param".into());
        }
        let report = with_imports(&path, &source, |text, locate| {
            certify::report(text, opts.show_proof, &opts.theory, locate)
        })?;
        let exit = if report.disproved > 0 { 3 } else if report.unverified > 0 { 2 } else { 0 };
        if opts.json {
            println!("{}", report.json(&path));
        } else {
            let summary = format!(
                "{} verified, {} unverified, {} disproved",
                report.verified, report.unverified, report.disproved
            );
            let details = report.text();
            if exit != 0 {
                eprintln!("{path}\n{details}\n{summary}");
            } else {
                println!("{details}\nALL PROOFS CHECK ({summary})");
            }
        }
        return Ok(ExitCode::from(exit));
    }
    run_file(command, path, source, opts).map(|()| ExitCode::SUCCESS)
}

fn run_file(command: Command, path: String, source: String, opts: Options) -> Result<(), String> {
    if matches!(command, Command::Bean | Command::Helper | Command::Replay(_)) && !certify::is_theory(&source) {
        return Err("emit bean, emit helper and replay require a theory".into());
    }
    if opts.theory.configured() && !certify::is_theory(&source) {
        return Err("--search-budget, --timeout-ms, --no-funext, --funext-premise, --offline and --plugin require a theory".into());
    }
    if matches!(command, Command::Rocq)
        && !lean::parser::is_program_source(&source)
        && !certify::is_theory(&source)
    {
        return Err("Rocq export requires a program or theory".into());
    }
    if certify::recognizes(&source) || matches!(command, Command::Type(_)) {
        if !opts.params.is_empty() && (!matches!(command, Command::Check) || opts.verdict || opts.emit_proof_terms) {
            return Err("use 'check --param GROUP=SIZE' to check a single population size".into());
        }
        let check_source = |source: &str| match command {
            Command::Rocq => certify::emit_rocq_theory(source, &opts.theory),
            Command::Helper => certify::emit_helper(source, &opts.theory),
            Command::Bean => certify::portable(source, None, &opts.theory),
            Command::Replay(ref saved) => {
                let proof = fs::read_to_string(saved).map_err(|e| format!("{saved}: {e}"))?;
                certify::portable(source, Some(&proof), &opts.theory)
            }
            Command::Type(term) => certify::query(source, &term, true, &opts.theory),
            Command::Check if !opts.params.is_empty() => {
                let model = certify::population_model(source, None)?;
                check_model(model, &opts)
            }
            Command::Check | Command::Prove | Command::Verdict | Command::Lean => {
                certify::verify(
                    source,
                    matches!(command, Command::Lean) || opts.emit_proof_terms,
                    opts.show_proof,
                    opts.limit,
                    opts.max_k,
                    &opts.theory,
                )
            }
            Command::Run(term) if !opts.verify_parallel => {
                certify::query(source, &term, false, &opts.theory)
            }
            Command::Run(_) => Err("--verify-parallel applies only to programs".into()),
            Command::Interact => certify::interact(source, &opts.theory),
            Command::Emit(target) if !target.is_shader() => {
                let model = certify::population_model(source, Some((opts.limit, opts.max_k)))?;
                print!("{}", generate::generate(&model, target));
                Ok(())
            }
            _ => Err("use verdict, prove, check or emit lean for this file".into()),
        };
        return with_imports(&path, &source, |text, _| check_source(text));
    }
    if matches!(command, Command::Interact) {
        return Err("interact needs a theory".into());
    }

    if lean::parser::is_program_source(&source) {
        return run_program(command, &path, opts);
    }

    if matches!(command, Command::List | Command::Gpu(..) | Command::Run(_) | Command::Verdict) {
        return Err(format!(
            "{path}: this command expects a Bean 'program', 'laws', or 'proofs' file"
        ));
    }

    if matches!(command, Command::Lean) {
        return Err("Lean export requires a theory, population or program".into());
    }
    let model = parser::parse(&source).map_err(|error| format!("{path}: {error}"))?;
    match command {
        Command::Check => return check_model(model, &opts),
        Command::Prove => {
            let summary = prove::prove(&model, opts.max_k, opts.limit)
                .map_err(|error| format!("{}: {error}", model.name))?;
            println!(
                "Proved {} for all valid parameters (unbounded, k-induction k={}; {} invariants, {} transition claims, {} deadlock checks).",
                model.name,
                summary.k,
                summary.proved_invariants,
                summary.proved_transitions,
                summary.proved_no_deadlock,
            );
            if opts.show_proof {
                for fact in &summary.inferred {
                    println!("  proved supporting fact: {fact}");
                }
            }
            let mut progress = summary.progress.iter();
            for claim in &model.claims {
                println!("{}", format_claim_line(claim));
                if opts.show_proof && claim.is_temporal() {
                    if let Some(proof) = progress.next() {
                        println!("    {proof}");
                    }
                }
            }
        }
        Command::Emit(target) => {
            if target.is_shader() {
                return Err(format!(
                    "{path}: GPU shader output is only supported for Bean 'program' files (not TLA+ 'model' files)"
                ));
            }
            let run_symbolic =
                opts.use_prove || (!model.params.is_empty() && opts.params.is_empty());
            if run_symbolic {
                prove::prove(&model, opts.max_k, opts.limit)
                    .map_err(|error| format!("{}: {error}", model.name))?;
            } else {
                let param_vals = if model.params.is_empty() && opts.params.is_empty() {
                    Vec::new()
                } else {
                    resolve_params(&model, &opts.params)?
                };
                check::verify_with_params(&model, opts.limit, &param_vals)
                    .map_err(|error| format!("{}: {error}", model.name))?;
            }
            print!("{}", generate::generate(&model, target));
        }
        Command::Refine(abs_path) => {
            let abs_source = fs::read_to_string(&abs_path)
                .map_err(|error| format!("{abs_path}: {error}"))?;
            let abs_model =
                parser::parse(&abs_source).map_err(|error| format!("{abs_path}: {error}"))?;
            let (conc_model, custom_maps) = if opts.refine_maps.is_empty() {
                (model, HashMap::new())
            } else {
                parser::parse_with_refinement_maps(&source, &abs_model, &opts.refine_maps)
                    .map_err(|error| format!("{path}: {error}"))?
            };
            let conc_params = if conc_model.params.is_empty() && opts.params.is_empty() {
                Vec::new()
            } else {
                resolve_params(&conc_model, &opts.params)?
            };
            let abs_params = if abs_model.params.is_empty() && opts.params.is_empty() {
                Vec::new()
            } else {
                resolve_params(&abs_model, &opts.params)?
            };
            let summary = check::verify_refinement(
                &conc_model,
                &conc_params,
                &abs_model,
                &abs_params,
                &custom_maps,
                &opts.hidden,
                opts.check_liveness,
                opts.limit,
            )?;
            if !opts.hidden.is_empty() {
                println!("Visible safety traces verified after hiding {} across {} history states and {} transitions.",
                    opts.hidden.join(", "), summary.concrete_states, summary.concrete_transitions);
                return Ok(());
            }
            let live_note = if opts.check_liveness {
                ", liveness preserved"
            } else {
                ""
            };
            println!(
                "Refinement verified: '{}' refines '{}' across {} concrete states and {} transitions ({} abstract steps, {} stuttering steps{live_note}).",
                conc_model.name,
                abs_model.name,
                summary.concrete_states,
                summary.concrete_transitions,
                summary.abstract_steps,
                summary.stuttering_steps,
            );
        }
        Command::List | Command::Gpu(..) | Command::Run(_) | Command::Verdict | Command::Lean | Command::Rocq | Command::Bean | Command::Helper | Command::Replay(_) | Command::Interact | Command::Type(_) => unreachable!(),
    }
    Ok(())
}

fn main() -> ExitCode {
    let args: Vec<_> = env::args().skip(1).collect();
    match run(&args) {
        Ok(status) => status,
        Err(message) => {
            eprintln!("{message}");
            ExitCode::FAILURE
        }
    }
}
