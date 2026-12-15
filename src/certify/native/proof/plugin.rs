//! A theory names a helper. Only the CLI can supply the executable.
//! Output has no authority beyond ordinary, checked, flat proof steps.
use super::*;
use crate::certify::tactics::{search_rules, SearchRule};
use crate::certify::{tactics, Plugin, Runner};
use std::io::{self, Read, Write};
use std::process::{Command, Stdio};
use std::sync::mpsc;
use std::time::{Duration, Instant};

impl Checker {
    // A reference to a local fact can be found by type in another law.
    // A checked law can likewise be replaced by another law with a matching conclusion.
    pub(in crate::certify) fn reusable_rule<'a>(&self, step: &'a str) -> &'a str {
        if tactics::induction_step(step).is_some() {
            return "try induction";
        }
        if let Some((fact, _)) = step
            .strip_prefix("take apart ")
            .and_then(|s| s.split_once(" as "))
        {
            if identifier(fact).is_ok() && !self.types.contains_key(fact) {
                return "take apart any fact";
            }
        }
        let Some((verb, arg)) = step.split_once(' ') else {
            return step;
        };
        let x = arg.strip_prefix("backwards ").unwrap_or(arg);
        if verb == "apply" && self.laws.iter().any(|law| law == arg) {
            return "apply any law";
        }
        if identifier(x).is_err() || self.types.contains_key(x) || Self::builtin(x).is_some() {
            return step;
        }
        match verb {
            "introduce" => "introduce",
            "use" => "assumption",
            "apply" => "apply any fact",
            "choose" => "choose any value",
            "rewrite" => "rewrite any equality",
            _ => step,
        }
    }

    pub(super) fn ask(&mut self, goal: Goal, line: &Line<'_>, id: &str) -> ProofResult<()> {
        identifier(id)?;
        let proof = match self.options.plugins.get(id) {
            Some(Plugin::Executable { file, runner }) => {
                let mut input = goal.describe();
                let mut solver_variables = None;
                let command = match runner {
                    Runner::Solver(solver) => {
                        let (query, count) = smtlib::query(&self.normal(&goal.target)?)?;
                        input = query;
                        solver_variables = Some(count);
                        let mut command = Command::new(file);
                        command.args(solver.args());
                        command
                    }
                    Runner::Host(host) => {
                        let mut command = host.command();
                        command.arg(file);
                        command
                    }
                    Runner::Library { worker, entry } => {
                        if let Some(arity) = entry.as_ref().and_then(|e| e.numeric_arity()) {
                            input = numeric_input(&goal.target, arity)?;
                        }
                        crate::plugin_library::command(file, entry.as_ref(), worker.as_ref().map(|host| host.command()))?
                    }
                    Runner::Auto if crate::plugin_library::recognizes(file) => {
                        crate::plugin_library::command(file, None, None)?
                    }
                    Runner::Auto if file.extension().is_some_and(|ext| ext == "wasm") => {
                        #[cfg(feature = "wasm")]
                        {
                            crate::wasm::command(file)?
                        }
                        #[cfg(not(feature = "wasm"))]
                        return Err(
                            "build Bean with 'cargo build --manifest-path wasm/Cargo.toml' or supply --plugin-host".into(),
                        );
                    }
                    Runner::Auto => Command::new(file),
                };
                let output = request(command, input, self.options.timeout())?;
                let steps = match solver_variables {
                    Some(count) => solver_steps(output, count)?,
                    None => executable_steps(&successful_reply(output)?, line)?,
                };
                if steps.is_empty() {
                    return Err(self.search_failure(&goal.law, "plugin returned no proof steps"));
                }
                steps
            }
            Some(Plugin::Bean(source)) => self.find_steps(&goal, &tactics::helper(source, id)?)?,
            None if self.options.offline => return self.automatic(goal, line),
            None => return Err(format!(
                "plugin '{id}' is not registered. Import a Bean helper, use --plugin {id}=PATH or try --offline"
            ).into()),
        };
        self.replay(goal, line, proof)
    }
}

fn numeric_input(target: &Term, arity: usize) -> Result<String> {
    let invalid =
        "numeric plugin needs an equation such as 'there is side: Nat, side * side is 289'";
    let Bind(Exists, x, domain, body) = target else {
        return Err(invalid.into());
    };
    let Op('=', a, b) = &**body else {
        return Err(invalid.into());
    };
    if **domain != name("Nat") {
        return Err(invalid.into());
    }
    for (expr, value) in [(a, b), (b, a)] {
        if !expr.contains(x) || value.contains(x) {
            continue;
        }
        let args = match &**value {
            Num(_) => vec![value.as_ref()],
            App(..) => value.args().1,
            _ => continue,
        };
        if args.len() != arity {
            return Err(format!(
                "numeric plugin input count: expected {arity}, got {}",
                args.len()
            ));
        }
        let inputs = args
            .into_iter()
            .map(|arg| match arg {
                Num(n) => Ok(n.to_string()),
                _ => Err("numeric plugin inputs must be natural number literals"),
            })
            .collect::<std::result::Result<Vec<_>, _>>()?;
        return Ok(inputs.join(" "));
    }
    Err(invalid.into())
}

fn solver_steps(output: std::process::Output, count: usize) -> Result<Vec<String>> {
    // Z3 can exit with an error after get-value on an unsatisfiable query.
    // Only Bean's own check may turn a missing model into a refutation.
    let status = output
        .stdout
        .split(|b| b.is_ascii_whitespace())
        .find(|s| !s.is_empty());
    if matches!(status, Some(b"unsat" | b"unknown")) {
        return Ok(Vec::new());
    }
    let reply = successful_reply(output)?;
    smtlib::steps(&reply, count)
        .ok_or_else(|| "inconclusive: expected a complete SMT-LIB assignment".into())
}

fn successful_reply(output: std::process::Output) -> Result<String> {
    if !output.status.success() {
        // Some hosts (including Lean) write compiler errors to stdout.
        let message = if output.stderr.is_empty() {
            &output.stdout
        } else {
            &output.stderr
        };
        return Err(format!(
            "{}: {}",
            output.status,
            String::from_utf8_lossy(message).trim()
        ));
    }
    String::from_utf8(output.stdout).map_err(|_| "expected UTF-8 proof steps".into())
}

fn executable_steps(reply: &str, line: &Line<'_>) -> Result<Vec<String>> {
    let steps: Vec<_> = reply
        .lines()
        .map(|text| Line {
            text,
            number: line.number,
            indent: 0,
            index: line.index,
        })
        .collect();
    search_rules(&steps, 0)?
        .into_iter()
        .map(|rule| match rule {
            SearchRule::Step(text) => Ok(text.to_owned()),
            _ => Err("expected concrete proof steps from plugin".to_string()),
        })
        .collect()
}

// Keep pipe I/O off the waiting thread. A helper can stall before reading
// the request, while producing output, or after closing its pipes.
fn request(
    mut command: Command,
    goal: String,
    timeout: Option<Duration>,
) -> Result<std::process::Output> {
    // Without a deadline keep the helper in the foreground group so
    // interrupting Bean in the terminal interrupts the helper as well.
    #[cfg(unix)]
    if timeout.is_some() {
        use std::os::unix::process::CommandExt;
        command.process_group(0);
    }
    let started = Instant::now();
    let mut child = command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| {
            format!(
                "cannot start {}: {e}\n  \
                 Check the program and permissions or select a compatible host with --plugin-host NAME=PROGRAM.\n  \
                 To try Bean's own search, remove the executable plugin options and use --offline.",
                command.get_program().to_string_lossy()
            )
        })?;
    let mut input = child.stdin.take().unwrap();
    let out = child.stdout.take().unwrap();
    let err = child.stderr.take().unwrap();
    let (sender, receiver) = mpsc::channel();
    std::thread::spawn(move || {
        let writer = std::thread::spawn(move || writeln!(input, "{goal}"));
        let errors = std::thread::spawn(move || read_reply(err));
        let reply = read_reply(out);
        let _ = sender.send((writer.join().unwrap(), reply, errors.join().unwrap()));
    });
    let remaining = || timeout.map(|limit| limit.saturating_sub(started.elapsed()));
    let output = match remaining() {
        Some(duration) => receiver.recv_timeout(duration).ok(),
        None => receiver.recv().ok(),
    };
    if let Some((sent, stdout, stderr)) = output {
        loop {
            let status = match remaining() {
                None => child.wait().map_err(|e| e.to_string())?,
                Some(duration) if duration.is_zero() => break,
                Some(duration) => match child.try_wait().map_err(|e| e.to_string())? {
                    Some(status) => status,
                    None => {
                        std::thread::sleep(duration.min(Duration::from_millis(2)));
                        continue;
                    }
                },
            };
            if status.success() {
                sent.map_err(|e| format!("could not send the goal: {e}"))?;
            }
            return Ok(std::process::Output {
                status,
                stdout: stdout.map_err(|e| e.to_string())?,
                stderr: stderr.map_err(|e| e.to_string())?,
            });
        }
    }

    #[cfg(unix)]
    if timeout.is_some() {
        unsafe extern "C" {
            fn killpg(group: i32, signal: i32) -> i32;
        }
        // SAFETY: the unreaped child leads a private process group. Its ID
        // cannot be reused until we wait. SIGKILL also stops wrapper children.
        unsafe {
            killpg(child.id() as i32, 9);
        }
    }
    let _ = child.kill();
    let _ = child.wait();
    match timeout {
        Some(limit) if started.elapsed() >= limit => Err(format!(
            "inconclusive: plugin timed out after {} ms",
            limit.as_millis()
        )),
        _ => Err("inconclusive: plugin I/O failed".into()),
    }
}

fn read_reply(stream: impl Read) -> io::Result<Vec<u8>> {
    const LIMIT: u64 = crate::certify::MAX_PLUGIN_REPLY as u64;
    let mut data = Vec::new();
    stream.take(LIMIT + 1).read_to_end(&mut data)?;
    if data.len() as u64 > LIMIT {
        return Err(io::Error::other("plugin output exceeded 1 MiB"));
    }
    Ok(data)
}
