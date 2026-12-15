//! Native verification and optional proof source exporters.
mod coercion;
mod integer;
mod native;
mod notation;
mod population;
mod rocq;
mod signals;
mod structural;
mod tactics;
mod theory;

use crate::lean::kernel::ProofTerm;
use std::io::{self, BufRead, Write};
use std::time::{Duration, Instant};

pub(crate) const MAX_PLUGIN_REPLY: usize = 1024 * 1024;

#[derive(Clone)]
enum Plugin {
    Bean(std::sync::Arc<str>),
    Executable {
        file: std::path::PathBuf,
        runner: Runner,
    },
}

#[derive(Clone)]
struct Host {
    program: std::path::PathBuf,
    args: Vec<std::ffi::OsString>,
}

impl Host {
    fn command(&self) -> std::process::Command {
        let mut command = std::process::Command::new(&self.program);
        command.args(&self.args);
        command
    }
}

#[derive(Clone)]
enum Runner {
    Auto,
    Host(Host),
    Library {
        worker: Option<Host>,
        entry: Option<crate::plugin_library::Entry>,
    },
    Solver(Solver),
}

#[derive(Clone, Copy)]
enum Solver {
    Z3,
    Cvc5,
    SmtLib,
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub enum Funext {
    #[default]
    Axiom,
    Disabled,
    Premise,
}

#[derive(Clone, Default)]
pub struct TheoryOptions {
    pub funext: Funext,
    offline: bool,
    attempts: Option<Attempts>,
    timeout: Timeout,
    plugins: std::collections::BTreeMap<String, Plugin>,
}

impl TheoryOptions {
    pub fn set_budget(&mut self, value: &str) -> Result<(), String> {
        if self.attempts.is_some() {
            return Err("give --search-budget only once".into());
        }
        let attempts = match value {
            "unlimited" => Attempts::Unlimited,
            _ => value
                .parse()
                .ok()
                .filter(|&n| n > 0)
                .map(Attempts::Limited)
                .ok_or("--search-budget needs a positive integer or unlimited")?,
        };
        self.attempts = Some(attempts);
        Ok(())
    }

    pub fn set_timeout(&mut self, value: &str) -> Result<(), String> {
        if !matches!(self.timeout, Timeout::Default) {
            return Err("give --timeout-ms only once".into());
        }
        self.timeout = match value {
            "unlimited" => Timeout::Unlimited,
            _ => Timeout::Limited(Duration::from_millis(
                value
                    .parse()
                    .ok()
                    .filter(|&n| n > 0)
                    .ok_or("--timeout-ms needs a positive integer or unlimited")?,
            )),
        };
        Ok(())
    }

    pub fn register(&mut self, binding: &str) -> Result<(), String> {
        let (id, path) = binding.split_once('=').ok_or("--plugin needs NAME=PATH")?;
        let file = std::fs::canonicalize(path).map_err(|e| format!("{path}: {e}"))?;
        if !file.is_file() {
            return Err(format!("expected a plugin file at '{path}'"));
        }
        let plugin = if path.ends_with(".bean") {
            let source = std::fs::read_to_string(&file).map_err(|e| format!("{path}: {e}"))?;
            Plugin::Bean(source.into())
        } else {
            Plugin::Executable {
                file,
                runner: Runner::Auto,
            }
        };
        self.add_plugin(id, plugin)
            .map_err(|e| format!("{path}: {e}"))
    }

    pub fn configure_plugins(
        &mut self,
        hosts: &[&str],
        args: &[&str],
        workers: &[&str],
        entries: &[&str],
        protocols: &[&str],
    ) -> Result<(), String> {
        for binding in hosts {
            let (id, program) = binding
                .split_once('=')
                .filter(|(_, program)| !program.is_empty())
                .ok_or("--plugin-host needs NAME=PROGRAM")?;
            match self.plugins.get_mut(id) {
                Some(Plugin::Executable {
                    runner: runner @ Runner::Auto,
                    ..
                }) => {
                    *runner = Runner::Host(Host {
                        program: program.into(),
                        args: Vec::new(),
                    });
                }
                Some(Plugin::Executable { .. }) => {
                    return Err(format!("duplicate host for '{id}'"))
                }
                Some(Plugin::Bean(_)) => {
                    return Err(format!("Bean helper '{id}' cannot use a host"))
                }
                None => return Err(format!("--plugin-host requires --plugin {id}=PATH")),
            }
        }
        for binding in args {
            let (id, arg) = binding
                .split_once('=')
                .ok_or("--host-arg needs NAME=VALUE")?;
            let Some(Plugin::Executable {
                runner: Runner::Host(Host { args, .. }),
                ..
            }) = self.plugins.get_mut(id)
            else {
                return Err(format!("--host-arg requires --plugin-host {id}=PROGRAM"));
            };
            args.push(arg.into());
        }
        for binding in workers {
            let (id, path) = binding
                .split_once('=')
                .filter(|(_, path)| !path.is_empty())
                .ok_or("--plugin-worker needs NAME=BEAN_PATH")?;
            let Some(Plugin::Executable { runner, .. }) = self.plugins.get_mut(id) else {
                return Err(format!("--plugin-worker requires a native --plugin {id}=PATH"));
            };
            let path = std::fs::canonicalize(path).map_err(|e| format!("{path}: {e}"))?;
            if !path.is_file() {
                return Err(format!("expected a Bean worker at '{}'", path.display()));
            }
            let worker = match runner {
                Runner::Auto => Host { program: path, args: Vec::new() },
                Runner::Host(host) => {
                    let mut worker = host.clone();
                    worker.args.push(path.into_os_string());
                    worker
                }
                _ => return Err(format!("duplicate worker for '{id}'")),
            };
            *runner = Runner::Library {
                worker: Some(worker),
                entry: None,
            };
        }
        for binding in entries {
            let (id, spec) = binding
                .split_once('=')
                .ok_or("--plugin-entry needs NAME=SYMBOL:TYPE")?;
            match self.plugins.get_mut(id) {
                Some(Plugin::Executable { runner, .. }) => match runner {
                    Runner::Auto => {
                        *runner = Runner::Library {
                            worker: None,
                            entry: Some(crate::plugin_library::Entry::parse(spec)?),
                        }
                    }
                    Runner::Library { entry, .. } if entry.is_none() => {
                        *entry = Some(crate::plugin_library::Entry::parse(spec)?);
                    }
                    Runner::Library { .. } => return Err(format!("duplicate entry for '{id}'")),
                    Runner::Host(_) => {
                        return Err(format!(
                            "'{id}' cannot use both --plugin-host and --plugin-entry without --plugin-worker"
                        ))
                    }
                    Runner::Solver(_) => return Err(format!("'{id}' already uses a solver")),
                },
                Some(Plugin::Bean(_)) => {
                    return Err(format!("Bean helper '{id}' cannot use a native entry"))
                }
                None => return Err(format!("--plugin-entry requires --plugin {id}=PATH")),
            }
        }
        for binding in protocols {
            let (id, kind) = binding
                .split_once('=')
                .ok_or("--plugin-protocol needs NAME=PROTOCOL")?;
            let protocol = match kind {
                "z3" => Runner::Solver(Solver::Z3),
                "cvc5" => Runner::Solver(Solver::Cvc5),
                "smtlib" => Runner::Solver(Solver::SmtLib),
                "node" => Runner::Host(Host {
                    program: "node".into(),
                    args: ["--input-type=commonjs", "-e", include_str!("node.cjs"), "--"]
                        .map(Into::into)
                        .into(),
                }),
                "python" => Runner::Host(Host {
                    program: "python3".into(),
                    args: ["-I", "-B", "-c", include_str!("python.py")]
                        .map(Into::into)
                        .into(),
                }),
                _ => return Err("expected python, node, z3, cvc5 or smtlib for --plugin-protocol".into()),
            };
            let Some(Plugin::Executable { runner, .. }) = self.plugins.get_mut(id) else {
                return Err(format!(
                    "--plugin-protocol requires an executable --plugin {id}=PATH"
                ));
            };
            if !matches!(runner, Runner::Auto) {
                return Err(format!("'{id}' already has a host, entry or protocol"));
            }
            *runner = protocol;
        }
        Ok(())
    }

    fn add_plugin(&mut self, id: &str, plugin: Plugin) -> Result<(), String> {
        identifier(id)?;
        if self.plugins.contains_key(id) {
            return Err(format!("duplicate plugin '{id}'"));
        }
        if let Plugin::Bean(source) = &plugin {
            tactics::helper(source, id)?;
        }
        self.plugins.insert(id.into(), plugin);
        Ok(())
    }

    pub fn use_offline_search(&mut self) -> Result<(), String> {
        if self
            .plugins
            .values()
            .any(|p| matches!(p, Plugin::Executable { .. }))
        {
            return Err("--offline cannot run executable plugins".into());
        }
        self.offline = true;
        Ok(())
    }

    pub fn configured(&self) -> bool {
        self.offline
            || self.funext != Funext::Axiom
            || self.attempts.is_some()
            || !matches!(self.timeout, Timeout::Default)
            || !self.plugins.is_empty()
    }

    fn budget(&self) -> Budget {
        Budget {
            attempts: self.attempts.unwrap_or(Attempts::Limited(4096)),
            started: Instant::now(),
            timeout: self.timeout(),
        }
    }

    fn timeout(&self) -> Option<Duration> {
        match self.timeout {
            Timeout::Default => Some(Duration::from_secs(30)),
            Timeout::Limited(duration) => Some(duration),
            Timeout::Unlimited => None,
        }
    }
}

#[derive(Clone, Copy, Default)]
enum Timeout {
    #[default]
    Default,
    Limited(Duration),
    Unlimited,
}

#[derive(Clone, Copy)]
enum Attempts {
    Limited(usize),
    Unlimited,
}

struct Budget {
    attempts: Attempts,
    started: Instant,
    timeout: Option<Duration>,
}

impl Budget {
    fn check_time(&self, task: &str) -> Result<(), String> {
        if let Some(limit) = self.timeout {
            if self.started.elapsed() >= limit {
                return Err(format!(
                    "inconclusive: {task} timed out after {} ms",
                    limit.as_millis()
                ));
            }
        }
        Ok(())
    }

    fn attempt(&mut self, task: &str) -> Result<(), String> {
        self.check_time(task)?;
        if let Attempts::Limited(left) = &mut self.attempts {
            *left = left.checked_sub(1).ok_or_else(|| {
                format!("inconclusive: {task} budget exhausted. Raise --search-budget")
            })?;
        }
        Ok(())
    }
}

pub fn is_theory(source: &str) -> bool {
    lines(source)
        .next()
        .is_some_and(|l| l.text.starts_with("theory "))
}

struct Line<'a> {
    text: &'a str,
    indent: usize,
    number: usize,
    index: usize,
}

impl<'a> Line<'a> {
    fn after(&self, indent: usize, prefix: &str) -> Result<&'a str, String> {
        if self.indent != indent {
            return Err(format!("line {}: expected {indent} spaces", self.number));
        }
        self.text
            .strip_prefix(prefix)
            .filter(|s| !s.is_empty())
            .ok_or_else(|| {
                format!(
                    "line {}: expected '{prefix}' followed by a value",
                    self.number
                )
            })
    }
}

fn starts_proof_block(text: &str) -> bool {
    matches!(
        text,
        "all goals" | "search" | "first that works" | "first that applies" | "if possible" | "try"
    )
        || ["case ", "have ", "suffices "]
            .iter()
            .any(|prefix| text.starts_with(prefix))
}

fn pattern_parts(pattern: &str) -> Result<(&str, std::str::SplitWhitespace<'_>), String> {
    if let Some(previous) = pattern.strip_prefix("one more than ") {
        return Ok(("succ", previous.split_whitespace()));
    }
    let mut fields = pattern.split_whitespace();
    let tag = fields.next().ok_or("missing constructor")?;
    Ok((tag, fields))
}

fn identifier(name: &str) -> Result<(), String> {
    if name.starts_with(|c: char| c.is_ascii_alphabetic())
        && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
    {
        Ok(())
    } else {
        Err(format!("expected a name, got '{name}'"))
    }
}

struct Certificate {
    lean: String,
    laws: Vec<String>,
    summary: String,
    details: Vec<String>,
}

fn lines(source: &str) -> impl Iterator<Item = Line<'_>> {
    source.lines().enumerate().filter_map(|(i, raw)| {
        let line = raw.split('#').next()?.trim_end();
        let text = line.trim_start_matches(' ');
        (!text.is_empty()).then_some(Line {
            indent: line.len() - text.len(),
            text,
            number: i + 1,
            index: i,
        })
    })
}

pub fn has_imports(source: &str) -> bool {
    let mut input = lines(source);
    input.next().is_some_and(|l| l.text.starts_with("theory "))
        && input.any(|l| l.text.starts_with("import "))
}

pub fn recognizes(source: &str) -> bool {
    lines(source).next().is_some_and(|l| {
        l.text.starts_with("theory ")
            || l.text.starts_with("population ")
            || l.text.starts_with("temporal ")
    })
}

pub fn population_model(
    source: &str,
    limits: Option<(usize, usize)>,
) -> Result<crate::model::Model, String> {
    let mut input = lines(source);
    let name = input
        .next()
        .ok_or("missing population")?
        .after(0, "population ")?;
    let population = population::parse(&input.collect::<Vec<_>>())?;
    if let Some((budget, max_k)) = limits {
        population.certificate(budget, max_k)?;
    }
    population.model(name)
}

pub fn emit_rocq_theory(source: &str, options: &TheoryOptions) -> Result<(), String> {
    let mut input = lines(source);
    input.next().ok_or("missing theory")?.after(0, "theory ")?;
    let expanded = tactics::expand(&input.collect::<Vec<_>>())?;
    let checker = native::Checker::load(&expanded.lines(), true, false, options).map_err(|why| {
        if options.funext == Funext::Disabled && why.contains("inconclusive:") {
            format!("{why}\n--no-funext disables 'compare at'. To compare outputs, state 'for every x: T, f x is g x'.")
        } else {
            why
        }
    })?;
    if checker.used_descent {
        return Err(crate::prove::descent::NO_EXPORT.into());
    }
    let replay = expanded.replay(&checker.searches);
    let mut lines = replay.lines();
    if options.funext == Funext::Disabled {
        // Unused alternatives also appear in the export. Disable the rule
        // there just as in the checker, so Rocq cannot select that branch.
        for line in &mut lines {
            if line.text.starts_with("compare at ") {
                line.text = "fail";
            }
        }
    }
    print!("{}", checker.rocq(&lines)?);
    Ok(())
}

pub fn emit_rocq(program: &crate::lean::ast::Program, proofs: &[ProofTerm]) -> Result<(), String> {
    rocq::emit(program, proofs)
}

pub fn emit_program(
    program: &crate::lean::ast::Program,
    proofs: &[ProofTerm],
) -> Result<(), String> {
    emit_lean(integer::compile(program, proofs)?)
}

fn emit_lean(mut cert: Certificate) -> Result<(), String> {
    for law in cert.laws {
        cert.lean.push_str(&format!("\n#print axioms {law}"));
    }
    println!("{}", cert.lean);
    Ok(())
}

/// Learn search rules only from calls that contributed to a checked proof.
/// Re-run the same calls with no executable registered before emitting them.
pub fn emit_helper(source: &str, options: &TheoryOptions) -> Result<(), String> {
    let mut input = lines(source);
    input.next().ok_or("missing theory")?.after(0, "theory ")?;
    let expanded = tactics::expand(&input.collect::<Vec<_>>())?;
    let body = expanded.lines();
    let checked = native::Checker::load(&body, true, false, options)?;
    let local: std::collections::BTreeSet<_> = body
        .iter()
        .filter_map(|line| line.text.strip_prefix("helper "))
        .collect();
    let external = |i: usize| {
        body[i]
            .text
            .strip_prefix("ask ")
            .filter(|id| !local.contains(id))
    };
    let calls = |checker: &native::Checker| {
        checker
            .searches
            .iter()
            .filter_map(|(i, _)| external(*i).map(|_| *i))
            .collect::<Vec<_>>()
    };
    let expected = calls(&checked);
    let mut helpers = std::collections::BTreeMap::<_, Vec<_>>::new();
    let mut seen = std::collections::BTreeSet::new();
    for (i, steps) in &checked.searches {
        let Some(id) = external(*i) else { continue };
        let rules = helpers.entry(id).or_default();
        for step in steps {
            let rule = checked.reusable_rule(step);
            if seen.insert((id, rule)) {
                rules.push(rule);
            }
        }
    }
    for id in options.plugins.keys() {
        if !helpers.contains_key(id.as_str()) {
            return Err(format!("no checked proof used 'ask {id}'"));
        }
    }
    if helpers.is_empty() {
        return Err(
            "emit helper needs a checked 'ask NAME' with --plugin NAME=PATH or --offline".into(),
        );
    }

    // Prefer a rule that recomputes each witness. Some external proofs
    // supply a constant that cannot be inferred. Retain those steps if needed.
    let mut general = helpers.clone();
    for rules in general.values_mut() {
        for rule in rules.iter_mut() {
            if rule.starts_with("choose ") {
                *rule = "choose any value";
            }
        }
        let mut unique = std::collections::BTreeSet::new();
        rules.retain(|rule| unique.insert(*rule));
    }
    let recheck = |rules| {
        let (text, replay) = helper_bundle(rules, options)?;
        let verified = native::Checker::load(&body, true, false, &replay)?;
        if calls(&verified) != expected {
            return Err("inconclusive: the new rules did not solve the same helper calls".into());
        }
        Ok::<_, String>(text)
    };
    let text = if general != helpers {
        recheck(general).or_else(|_| recheck(helpers))?
    } else {
        recheck(helpers)?
    };
    print!("{text}");
    Ok(())
}

fn helper_bundle(
    helpers: std::collections::BTreeMap<&str, Vec<&str>>,
    options: &TheoryOptions,
) -> Result<(String, TheoryOptions), String> {
    // Recheck with discovery disabled and no executable registrations.
    let mut replay = TheoryOptions {
        attempts: options.attempts,
        timeout: options.timeout,
        ..TheoryOptions::default()
    };
    let bundle = helpers.len() > 1;
    let mut text = if bundle {
        "theory Offline helpers\n".to_owned()
    } else {
        String::new()
    };
    for (id, rules) in helpers {
        let helper = format!(
            "helper {id}\n  for any goal\n    {}\n",
            rules.join("\n    ")
        );
        if bundle {
            for line in helper.lines() {
                text.push_str(&format!("  {line}\n"));
            }
        } else {
            text.push_str(&helper);
        }
        replay.add_plugin(id, Plugin::Bean(helper.into()))?;
    }
    Ok((text, replay))
}

/// Check the exact text that will be distributed, using a fresh checker
/// without access to any registered proof helpers.
pub fn portable(source: &str, saved: Option<&str>, options: &TheoryOptions) -> Result<(), String> {
    let mut input = lines(source);
    let header = input.next().ok_or("missing theory")?;
    header.after(0, "theory ")?;
    let original = tactics::expand(&input.collect::<Vec<_>>())?;
    let generated;
    let text = if let Some(text) = saved {
        if !options.plugins.is_empty() {
            return Err("replay does not use plugins".into());
        }
        text
    } else {
        let checker = native::Checker::load(&original.lines(), true, false, options)?;
        generated = original.replay(&checker.searches).source(header.text);
        &generated
    };
    let mut input = lines(text);
    let title = input.next().ok_or("missing saved theory")?;
    if title.indent != 0 || title.text != header.text {
        return Err("saved theory name does not match".into());
    }
    let body = input.collect::<Vec<_>>();
    for line in &body {
        if line.text == "search" || tactics::needs_expansion(line.text)
            || ["using ", "import ", "tactic ", "helper ", "instance ", "remove instance ", "notation ", "remove notation ", "coercion ", "remove coercion "]
                .iter()
                .any(|p| line.text.starts_with(p))
        {
            return Err(format!(
                "line {}: expected a standalone proof with explicit steps",
                line.number
            ));
        }
    }
    let replay = tactics::expand(&body)?;
    if original.declarations().ne(replay.declarations()) {
        return Err(
            "the saved proof does not match the current definitions or law statements".into(),
        );
    }
    let defaults = TheoryOptions::default();
    let limits = if saved.is_some() { options } else { &defaults };
    let checker = native::Checker::load(&replay.lines(), true, false, limits)?;
    if saved.is_some() {
        println!(
            "ALL PROOFS CHECK (replayed {} {})",
            checker.laws.len(),
            if checker.laws.len() == 1 {
                "law"
            } else {
                "laws"
            }
        );
    } else {
        print!("{text}");
    }
    Ok(())
}

pub fn report(
    source: &str,
    show: bool,
    options: &TheoryOptions,
    locate: &dyn Fn(usize) -> crate::imports::SourceLine,
) -> Result<native::LawReport, String> {
    let mut input = lines(source);
    input.next().ok_or("missing theory")?.after(0, "theory ")?;
    let expanded = tactics::expand(&input.collect::<Vec<_>>())?;
    native::Checker::report(&expanded.lines(), show, options, locate)
}

pub fn verify(
    source: &str,
    emit: bool,
    show: bool,
    budget: usize,
    max_k: usize,
    options: &TheoryOptions,
) -> Result<(), String> {
    let mut input = lines(source);
    let header = input.next().ok_or("missing theory or population")?;
    let body = input.collect::<Vec<_>>();
    if header.text.starts_with("temporal ") {
        header.after(0, "temporal ")?;
        if emit {
            return Err("temporal signal checks do not export proof terms".into());
        }
        return signals::verify(&body, budget, show);
    }
    let cert = if header.text.starts_with("population ") {
        header.after(0, "population ")?;
        population::parse(&body)?.certificate(budget, max_k)?
    } else {
        header.after(0, "theory ")?;
        let expanded = tactics::expand(&body)?;
        let body = expanded.lines();
        let checker = native::Checker::load(&body, true, show, options)?;
        if emit {
            if checker.used_descent {
                return Err(crate::prove::descent::NO_EXPORT.into());
            }
            let replay = expanded.replay(&checker.searches);
            return emit_lean(theory::compile(&replay.lines(), &checker)?);
        }
        println!(
            "ALL PROOFS CHECK (Bean verified {} {})",
            checker.laws.len(),
            if checker.laws.len() == 1 {
                "law"
            } else {
                "laws"
            }
        );
        for line in checker.trace {
            println!("{line}")
        }
        return Ok(());
    };
    if emit {
        return emit_lean(cert);
    }
    println!("ALL PROOFS CHECK (Bean verified {})", cert.summary);
    if show {
        for line in cert.details {
            println!("  {line}")
        }
    }
    Ok(())
}

pub fn query(source: &str, term: &str, types: bool, options: &TheoryOptions) -> Result<(), String> {
    let mut input = lines(source);
    input.next().ok_or("missing theory")?.after(0, "theory ")?;
    let body = input.collect::<Vec<_>>();
    let expanded = tactics::expand(&body)?;
    let checker = native::Checker::load(&expanded.lines(), !types, false, options)?;
    println!("{}", checker.query(term, types)?);
    Ok(())
}

pub fn interact(source: &str, options: &TheoryOptions) -> Result<(), String> {
    if !is_theory(source) {
        return Err("interact needs a theory with an unfinished final law".into());
    }
    let mut steps = Vec::new();
    let mut input = io::stdin().lock().lines();
    loop {
        let mut script = format!("{source}\n{}", steps.join("\n"));
        let mut open_case = lines(&script)
            .last()
            .filter(|line| starts_proof_block(line.text))
            .map(|line| line.indent + 2);
        if let Some(indent) = open_case {
            // Ask Bean for this branch's goal without adding a step to the file.
            let probe = if lines(&script).last().is_some_and(|line| line.text == "search") {
                "fail"
            } else {
                "?"
            };
            script.push_str(&format!("\n{}{probe}", " ".repeat(indent)));
        }
        let checked = tactics::expand(&lines(&script).skip(1).collect::<Vec<_>>())
            .and_then(|expanded| native::Checker::load(&expanded.lines(), true, false, options));
        match checked {
            Ok(_) => {
                println!("ALL PROOFS CHECK. Steps to append:\n{}", steps.join("\n"));
                return Ok(());
            }
            Err(error) => {
                if let Some((_, state)) = error.split_once("unsolved goals\n") {
                    println!("{state}");
                } else if let Some((_, state)) = error.split_once("no proof found with these rules\n") {
                    // A failed saved tactic is one step. Only a search being
                    // written directly at the prompt can accept another rule.
                    let mut search = None;
                    for line in lines(&script) {
                        if search.is_some_and(|depth| line.indent <= depth) {
                            search = None;
                        }
                        if line.text == "search" {
                            search = Some(line.indent);
                        }
                    }
                    if let Some(indent) = search {
                        open_case = Some(indent + 2);
                        println!("{state}\nAdd another search rule.");
                    } else if steps.pop().is_some() {
                        println!("{error}");
                        continue;
                    } else {
                        return Err(error);
                    }
                } else if steps.pop().is_some() {
                    println!("{error}");
                    continue;
                } else {
                    return Err(error);
                }
            }
        }
        print!("step (undo or quit)> ");
        io::stdout().flush().map_err(|e| e.to_string())?;
        let next = input
            .next()
            .transpose()
            .map_err(|e| e.to_string())?
            .ok_or("proof unfinished")?;
        match next.trim() {
            "quit" => return Err("proof unfinished".into()),
            "undo" => {
                steps.pop();
            }
            "" => {}
            text => {
                let indent =
                    open_case.unwrap_or_else(|| 4 + next.chars().take_while(|c| *c == ' ').count());
                steps.push(format!("{}{text}", " ".repeat(indent)));
            }
        }
    }
}
