//! Expand proof scripts only after a law's claim. Tactics can refer to
//! earlier tactics. They cannot change a declaration or add assumptions.
use super::{identifier, Line};
use std::collections::BTreeMap;

pub(super) const COMBINATIONS: &str = "check every combination of ";

pub(super) const FIND_INSTANCE: &str = "find instance";
const DEFAULT_PRIORITY: u32 = 1000;

struct Instance<'a> {
    law: &'a str,
    priority: u32,
}

// Resolution reads only this list, so a law sees exactly the instances
// declared above it. Names after 'using' are tried before declared ones.
fn scoped_instances(
    step: &str,
    line: usize,
    instances: &[Instance<'_>],
    laws: &[&str],
) -> Result<String, String> {
    let named = match step.strip_prefix(FIND_INSTANCE) {
        Some("") => "",
        Some(rest) => rest.strip_prefix(" using ").ok_or_else(|| {
            format!("line {line}: expected 'find instance' or 'find instance using LAWS'")
        })?,
        None => return Ok(step.into()),
    };
    let mut candidates = vec![];
    for law in named.split_whitespace() {
        // A tactic parameter is checked when the tactic is used.
        if !law.starts_with('$') && !laws.contains(&law) {
            return Err(format!("line {line}: 'find instance using' needs an earlier law, not '{law}'"));
        }
        candidates.push(law);
    }
    // Stable sort: among equal priorities the newest declaration comes first.
    let mut declared: Vec<_> = instances.iter().rev().collect();
    declared.sort_by_key(|instance| std::cmp::Reverse(instance.priority));
    candidates.extend(declared.iter().map(|instance| instance.law));
    Ok(format!("{FIND_INSTANCE} among {}", candidates.join(" ")).trim_end().into())
}

pub(super) fn needs_expansion(step: &str) -> bool {
    matches!(step, "prove automatically" | "tautology")
        || step.starts_with(COMBINATIONS)
        || step.starts_with(FIND_INSTANCE)
        || step.starts_with("ask ")
}

struct Tactic<'a> {
    parameters: Vec<&'a str>,
    steps: Vec<(usize, String)>,
}

pub(super) struct Script(Vec<(usize, usize, String)>);

impl Script {
    pub(super) fn lines(&self) -> Vec<Line<'_>> {
        self.0
            .iter()
            .enumerate()
            .map(|(index, (number, indent, text))| Line {
                index,
                text,
                number: *number,
                indent: *indent,
            })
            .collect()
    }
}

// Substitute once. A forwarded parameter belongs to the enclosing tactic.
fn substitute(text: &str, parameters: &[&str], args: &[&str]) -> Result<String, String> {
    let mut result = String::new();
    let mut rest = text;
    while let Some((before, after)) = rest.split_once('$') {
        result.push_str(before);
        let end = after
            .find(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .unwrap_or(after.len());
        let (key, tail) = after.split_at(end);
        let index = parameters
            .iter()
            .position(|p| *p == key)
            .ok_or_else(|| format!("unknown tactic parameter '${key}'"))?;
        result.push_str(args[index]);
        rest = tail;
    }
    result.push_str(rest);
    Ok(result)
}

pub(super) fn expand(lines: &[Line<'_>]) -> Result<Script, String> {
    let mut library = BTreeMap::<&str, Tactic<'_>>::new();
    let mut script = Script(Vec::new());
    let mut remaining = lines;
    let mut budget = 100_000usize;
    let mut instances = Vec::<Instance<'_>>::new();
    let mut notations = super::notation::Notations::default();
    let mut declared = Vec::<&str>::new();
    let mut coercions = super::coercion::Coercions::default();
    let mut laws = Vec::<&str>::new();
    while let Some((header, tail)) = remaining.split_first() {
        let end = tail
            .iter()
            .position(|l| l.indent <= 2)
            .unwrap_or(tail.len());
        let (body, next) = tail.split_at(end);
        remaining = next;
        let declaration = header.after(2, "")?;
        let mut definition = None;
        let rewritten = declaration.starts_with("law ") || declaration.starts_with("function ");
        // Names bound anywhere in this declaration. Notation must not capture them.
        let mut local: Vec<String> = body
            .iter()
            .flat_map(|line| super::notation::local_names(line.text))
            .map(String::from)
            .collect();
        let typed = super::coercion::Coercions::locals(body);
        if let Some(name) = declaration.strip_prefix("remove coercion ") {
            coercions.remove(name, header.number)?;
            continue;
        } else if let Some(name) = declaration.strip_prefix("coercion ") {
            if !body.is_empty() {
                return Err(format!("line {}: a coercion takes one line", header.number));
            }
            coercions.declare(name, header.number)?;
            continue;
        } else if let Some(name) = declaration.strip_prefix("function ") {
            coercions.record_function(name, body);
        }
        if let Some(text) = declaration.strip_prefix("notation ") {
            if !body.is_empty() {
                return Err(format!("line {}: a notation takes one line", header.number));
            }
            notations.declare(text, header.number, &declared)?;
            continue;
        } else if let Some(name) = declaration.strip_prefix("remove notation ") {
            notations.remove(name, header.number)?;
            continue;
        }
        if let Some(name) = declaration.split_whitespace().nth(1) {
            if notations.active(name) {
                return Err(format!(
                    "line {}: '{name}' is a notation. Remove the notation or choose another name",
                    header.number
                ));
            }
            declared.push(name);
        }
        if let Some(law) = declaration.strip_prefix("remove instance ") {
            let before = instances.len();
            instances.retain(|instance| instance.law != law);
            if instances.len() == before || !body.is_empty() {
                return Err(format!(
                    "line {}: 'remove instance' needs the name of a declared instance",
                    header.number
                ));
            }
            continue;
        } else if let Some(text) = declaration.strip_prefix("instance ") {
            let (law, priority) = match text.split_once(" priority ") {
                Some((law, priority)) => (
                    law,
                    priority.parse().map_err(|_| {
                        format!("line {}: expected a priority from 0 to {}", header.number, u32::MAX)
                    })?,
                ),
                None => (text, DEFAULT_PRIORITY),
            };
            if !laws.contains(&law) || !body.is_empty() {
                return Err(format!(
                    "line {}: 'instance' needs the name of an earlier law, then optionally 'priority NUMBER'",
                    header.number
                ));
            }
            if instances.iter().any(|instance| instance.law == law) {
                return Err(format!("line {}: '{law}' is already an instance", header.number));
            }
            instances.push(Instance { law, priority });
            continue;
        } else if let Some(signature) = declaration.strip_prefix("tactic ") {
            let mut names = signature.split_whitespace();
            let id = names.next().ok_or("missing tactic name")?;
            identifier(id)?;
            if library.contains_key(id) {
                return Err(format!("duplicate tactic '{id}'"));
            }
            let mut parameters = vec![];
            for parameter in names {
                identifier(parameter)?;
                if parameters.contains(&parameter) {
                    return Err(format!("duplicate tactic parameter '{parameter}'"));
                }
                parameters.push(parameter);
            }
            if body.first().map(|l| l.indent) != Some(4) {
                return Err(format!("give tactic '{id}' an indented proof"));
            }
            definition = Some((
                id,
                Tactic {
                    parameters,
                    steps: vec![],
                },
            ));
        } else {
            script
                .0
                .push((header.number, header.indent, header.text.into()));
        }

        let mut proof = false;
        for line in body {
            if definition.is_none() && !proof {
                proof = declaration.starts_with("law ")
                    && line.indent == 4
                    && line.text.starts_with("then ");
                let text = if rewritten {
                    let text = notations.expand(line.text, line.number, &local)?;
                    coercions.expand(&text, line.number, &typed)?
                } else {
                    line.text.into()
                };
                script.0.push((line.number, line.indent, text));
                continue;
            }
            if line.indent < 4 {
                return Err(format!("line {}: expected a proof step", line.number));
            }
            let defining = definition.is_some();
            let mut push = |indent: usize, text: String| -> Result<(), String> {
                if let Some((_, tactic)) = &mut definition {
                    scoped_instances(&text, line.number, &instances, &laws)?;
                    substitute(&text, &tactic.parameters, &tactic.parameters)?;
                    tactic.steps.push((indent - 4, text));
                } else {
                    let text = scoped_instances(&text, line.number, &instances, &laws)?;
                    // A tactic can bind names that the law's own lines do not show.
                    local.extend(super::notation::local_names(&text).into_iter().map(String::from));
                    let text = notations.expand(&text, line.number, &local)?;
                    let text = coercions.expand(&text, line.number, &typed)?;
                    script.0.push((line.number, indent, text));
                }
                Ok(())
            };
            if let Some(call) = line.text.strip_prefix("using ") {
                let mut words = call.split_whitespace();
                let id = words.next().ok_or("missing tactic name")?;
                let tactic = library.get(id).ok_or_else(|| {
                    format!(
                        "line {}: unknown tactic '{id}'. Define it before use",
                        line.number
                    )
                })?;
                let args: Vec<_> = words.collect();
                if args.len() != tactic.parameters.len() {
                    return Err(format!(
                        "line {}: tactic '{id}' needs {} names",
                        line.number,
                        tactic.parameters.len()
                    ));
                }
                for arg in &args {
                    identifier(if defining {
                        arg.strip_prefix('$').unwrap_or(arg)
                    } else {
                        arg
                    })?;
                }
                budget = budget
                    .checked_sub(tactic.steps.len())
                    .ok_or("tactic expansion exceeded 100000 steps")?;
                for (offset, template) in &tactic.steps {
                    push(
                        line.indent + offset,
                        substitute(template, &tactic.parameters, &args)?,
                    )?;
                }
            } else if let Some(fields) = line.text.strip_prefix("case one more than ") {
                push(line.indent, format!("case succ {fields}"))?;
            } else {
                push(line.indent, line.text.into())?;
            }
        }
        if let Some((id, tactic)) = definition {
            library.insert(id, tactic);
        }
        // A law is usable as an instance only after its own proof.
        if let Some(law) = declaration.strip_prefix("law ") {
            laws.push(law);
        }
    }
    Ok(script)
}

pub(super) fn attempts<'a, 's>(
    mut lines: &'a [Line<'s>],
    indent: usize,
) -> Result<Vec<&'a [Line<'s>]>, String> {
    let mut attempts = vec![];
    while let Some((header, rest)) = lines.split_first() {
        let end = rest
            .iter()
            .position(|l| l.indent <= indent)
            .unwrap_or(rest.len());
        if header.text != "try" || header.indent != indent || end == 0 {
            return Err(format!(
                "line {}: expected 'try' with an indented proof",
                header.number
            ));
        }
        // Check the syntax even if a previous attempt closes the goal.
        for line in &rest[..end] {
            if let Some(id) = line.text.strip_prefix("ask ") {
                identifier(id)?;
            } else if !needs_expansion(line.text)
                && dynamic_rule(line.text).is_none()
                && !super::starts_proof_block(line.text)
            {
                super::theory::tactic(line.text)
                    .map_err(|error| format!("line {}: {error}", line.number))?;
            }
        }
        attempts.push(&rest[..end]);
        lines = &rest[end..];
    }
    Ok(attempts)
}

#[derive(Clone, Copy)]
pub(super) enum SearchRule<'a> {
    Introduce,
    TakeApart,
    ApplyFact,
    ApplyLaw,
    ChooseValue,
    TryNumbers,
    RewriteEquality,
    FunctionEquality,
    DependentEquality,
    Build,
    Induction,
    Step(&'a str),
}

pub(super) fn induction_step(step: &str) -> Option<(&str, &str)> {
    let (x, f) = step
        .strip_prefix("prove by induction on ")?
        .split_once(" using ")?;
    identifier(x).ok()?;
    identifier(f).ok()?;
    Some((x, f))
}

fn dynamic_rule(step: &str) -> Option<SearchRule<'_>> {
    match step {
        "introduce" => Some(SearchRule::Introduce),
        "try induction" => Some(SearchRule::Induction),
        "take apart any fact" => Some(SearchRule::TakeApart),
        "apply any fact" => Some(SearchRule::ApplyFact),
        "apply any law" => Some(SearchRule::ApplyLaw),
        "choose any value" => Some(SearchRule::ChooseValue),
        "try every number" => Some(SearchRule::TryNumbers),
        "rewrite any equality" => Some(SearchRule::RewriteEquality),
        "compare functions" => Some(SearchRule::FunctionEquality),
        "use equal indices" => Some(SearchRule::DependentEquality),
        "build a value" => Some(SearchRule::Build),
        _ => None,
    }
}

pub(super) fn search_rules<'a>(
    lines: &[Line<'a>],
    indent: usize,
) -> Result<Vec<SearchRule<'a>>, String> {
    lines
        .iter()
        .map(|line| {
            let step = line.after(indent, "")?;
            if let Some(rule) = dynamic_rule(step) {
                return Ok(rule);
            }
            if super::starts_proof_block(step)
                || step == "?"
                || ["induct on ", "split on ", "coinduct with ", "consider "]
                    .iter()
                    .any(|prefix| step.starts_with(prefix))
            {
                return Err(format!(
                    "line {}: search needs individual proof steps",
                    line.number
                ));
            }
            super::theory::tactic(step).map_err(|e| format!("line {}: {e}", line.number))?;
            Ok(SearchRule::Step(step))
        })
        .collect()
}

// A found proof marks nested steps, such as the proof of a 'have', with leading spaces.
fn nested_step(number: usize, indent: usize, step: &str) -> (usize, usize, String) {
    let text = step.trim_start();
    (number, indent + step.len() - text.len(), text.into())
}

impl Script {
    pub(super) fn source(&self, header: &str) -> String {
        let mut text = format!("{header}\n");
        for (_, indent, line) in &self.0 {
            if *indent == 2 {
                text.push('\n');
            }
            text.push_str(&format!("{:indent$}{line}\n", ""));
        }
        text
    }

    // Helpers and proof steps can change. Definitions, assumptions and
    // law statements must still match in order.
    pub(super) fn declarations(&self) -> impl Iterator<Item = (usize, &str)> {
        let mut law = false;
        let mut skip = false;
        self.0.iter().filter_map(move |(_, indent, text)| {
            if *indent <= 2 {
                law = text.starts_with("law ");
                skip = text.starts_with("helper ");
            }
            if skip {
                return None;
            }
            skip = law && *indent == 4 && text.starts_with("then ");
            Some((*indent, text.as_str()))
        })
    }

    // One search under "all goals" may find different proofs for its goals.
    // Export those alternatives so the second checker can replay them.
    pub(super) fn replay(&self, proofs: &[(usize, Vec<String>)]) -> Script {
        let mut output = Vec::new();
        let mut lines = self.0.iter().enumerate().peekable();
        while let Some((index, (number, indent, text))) = lines.next() {
            if *indent == 2 && text.starts_with("helper ") {
                while lines.next_if(|(_, (_, i, _))| i > indent).is_some() {}
                continue;
            }
            let search = text == "search" && lines.peek().is_some_and(|(_, (_, i, _))| i > indent);
            if !search && !needs_expansion(text) {
                output.push((*number, *indent, text.clone()));
                continue;
            }
            while lines.next_if(|(_, (_, i, _))| i > indent).is_some() {}
            let mut found = proofs.iter().filter(|(id, _)| *id == index).peekable();
            if found.peek().is_none() {
                // An unused branch of "first that works" must not close a goal.
                output.push((*number, *indent, "fail".into()));
                continue;
            }
            if found.clone().nth(1).is_none() {
                let (_, steps) = found.next().unwrap();
                output.extend(steps.iter().map(|s| nested_step(*number, *indent, s)));
                continue;
            }
            output.push((*number, *indent, "first that works".into()));
            for (_, steps) in found {
                output.push((*number, indent + 2, "try".into()));
                output.extend(steps.iter().map(|s| nested_step(*number, indent + 4, s)));
            }
        }
        Script(output)
    }
}

#[derive(Clone, Copy)]
pub(super) enum GoalKind {
    Any,
    Equality,
    Both,
    Either,
    Witness,
    Implication,
}

// Parse every branch, even one that no current goal selects. Only ordinary
// search rules can run. A helper cannot introduce a declaration or use I/O.
pub(super) fn helper<'a>(
    source: &'a str,
    id: &str,
) -> Result<Vec<(GoalKind, SearchRule<'a>)>, String> {
    let lines: Vec<_> = super::lines(source).collect();
    let (header, mut rest) = lines.split_first().ok_or("missing helper name")?;
    if header.after(0, "helper ")? != id {
        return Err(format!("expected 'helper {id}'"));
    }
    let mut rules = Vec::new();
    while let Some((line, tail)) = rest.split_first() {
        let kind = match line.after(2, "")? {
            "for any goal" => GoalKind::Any,
            "for an equality" => GoalKind::Equality,
            "for both" => GoalKind::Both,
            "for either" => GoalKind::Either,
            "for a witness" => GoalKind::Witness,
            "for an implication" => GoalKind::Implication,
            _ => return Err(format!("line {}: unknown kind of goal", line.number)),
        };
        let end = tail.iter().take_while(|l| l.indent > 2).count();
        if end == 0 {
            return Err(format!(
                "line {}: give at least one search rule",
                line.number
            ));
        }
        rules.extend(
            search_rules(&tail[..end], 4)?
                .into_iter()
                .map(|rule| (kind, rule)),
        );
        rest = &tail[end..];
    }
    if rules.is_empty() {
        return Err("give the helper at least one rule".into());
    }
    Ok(rules)
}
