//! Declared coercions are written out as ordinary function calls before any checking.
//!
//! 'TERM converted to TYPE' becomes the calls of the one declared chain to
//! TYPE. The checker, replay and both exports only see those calls, so a
//! wrong guess about the type of TERM gives an ill-typed term and is rejected.
use super::Line;

const MARK: &str = " converted ";
const BINDERS: &[&str] = &["for every ", "there is ", "fun "];

struct Function {
    name: String,
    takes: Vec<Option<String>>,
    returns: Option<String>,
}

struct Coercion {
    function: String,
    from: String,
    to: String,
}

#[derive(Default)]
pub(super) struct Coercions {
    functions: Vec<Function>,
    declared: Vec<Coercion>,
}

fn word_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

// A concrete type is one name. Applied and dependent types are not coerced.
fn concrete(text: &str) -> Option<String> {
    let text = text.trim();
    (!text.is_empty() && text.chars().all(word_char)).then(|| text.into())
}

fn leading_word(text: &str) -> &str {
    &text[..text.find(|c| !word_char(c)).unwrap_or(text.len())]
}

fn typed(binding: &str) -> Option<(String, String)> {
    let (name, rest) = binding.split_once(':')?;
    let ty = leading_word(rest.trim_start());
    let after = rest.trim_start()[ty.len()..].trim_start();
    let complete = after.is_empty() || after.starts_with(',') || after.starts_with("=>");
    Some((concrete(name)?, concrete(ty).filter(|_| complete)?))
}

// The whole of `text` when one pair of parentheses encloses it.
fn unwrapped(text: &str) -> Option<&str> {
    let inside = text.strip_prefix('(')?;
    let (group, rest) = super::theory::split_outer(inside, ")")?;
    rest.is_empty().then_some(group)
}

impl Coercions {
    pub(super) fn record_function(&mut self, name: &str, body: &[Line<'_>]) {
        let lines = |prefix: &'static str| {
            body.iter()
                .filter(|line| line.indent == 4)
                .filter_map(move |line| line.text.strip_prefix(prefix))
        };
        self.functions.push(Function {
            name: name.into(),
            takes: lines("takes ").map(|binding| typed(binding).map(|(_, ty)| ty)).collect(),
            returns: lines("returns ").next().and_then(concrete),
        });
    }

    // Names with a concrete type that the lines of one declaration bind.
    pub(super) fn locals(body: &[Line<'_>]) -> Vec<(String, String)> {
        body.iter()
            .filter(|line| line.indent == 4)
            .filter_map(|line| {
                ["for any ", "takes ", "infer "]
                    .iter()
                    .find_map(|prefix| line.text.strip_prefix(prefix))
            })
            .filter_map(typed)
            .collect()
    }

    // Every chain of declared coercions between two types, as function names.
    fn chains(&self, from: &str, to: &str) -> Vec<Vec<&str>> {
        if from == to {
            return vec![vec![]];
        }
        let mut found = vec![];
        for step in self.declared.iter().filter(|c| c.from == from) {
            for mut rest in self.chains(&step.to, to) {
                rest.insert(0, step.function.as_str());
                found.push(rest);
            }
        }
        found
    }

    pub(super) fn declare(&mut self, name: &str, line: usize) -> Result<(), String> {
        let function = self.functions.iter().find(|f| f.name == name);
        let (from, to) = match function.map(|f| (f.takes.as_slice(), &f.returns)) {
            Some(([Some(from)], Some(to))) => (from.clone(), to.clone()),
            _ => {
                return Err(format!(
                    "line {line}: 'coercion' needs an earlier function that takes one value of a named type and returns another named type"
                ))
            }
        };
        if self.declared.iter().any(|c| c.function == name) {
            return Err(format!("line {line}: '{name}' is already a coercion"));
        }
        // The chains are finite only while no type can reach itself.
        if let Some(back) = self.chains(&to, &from).first() {
            let cycle = if back.is_empty() {
                format!("{from} to itself")
            } else {
                format!("{to} back to {from} through {}", back.join(", "))
            };
            return Err(format!("line {line}: coercion '{name}' would make a cycle: {cycle} is already converted"));
        }
        if let Some(other) = self.chains(&from, &to).first() {
            return Err(format!(
                "line {line}: {from} is already converted to {to} through {}",
                other.join(", ")
            ));
        }
        self.declared.push(Coercion { function: name.into(), from, to });
        Ok(())
    }

    pub(super) fn remove(&mut self, name: &str, line: usize) -> Result<(), String> {
        let before = self.declared.len();
        self.declared.retain(|c| c.function != name);
        if self.declared.len() == before {
            return Err(format!("line {line}: 'remove coercion' needs the name of a declared coercion"));
        }
        Ok(())
    }

    // Read the type from the text alone. The checker decides whether it is right.
    fn type_of(&self, term: &str, line: &str, locals: &[(String, String)]) -> Option<String> {
        let mut term = term.trim();
        while let Some(inside) = unwrapped(term) {
            term = inside.trim();
        }
        if !term.is_empty() && term.chars().all(|c| c.is_ascii_digit()) {
            return Some("Nat".into());
        }
        let head = leading_word(term);
        if head.len() == term.len() {
            let inline = BINDERS
                .iter()
                .flat_map(|binder| line.match_indices(binder))
                .filter_map(|(at, binder)| typed(&line[at + binder.len()..]));
            let mut types: Vec<_> = locals
                .iter()
                .cloned()
                .chain(inline)
                .filter(|(name, _)| name == term)
                .map(|(_, ty)| ty)
                .collect();
            types.dedup();
            match types.as_slice() {
                [] => {}
                [ty] => return Some(ty.clone()),
                _ => return None,
            }
        }
        let function = self.functions.iter().find(|f| f.name == head)?;
        let arguments = usize::from(head.len() < term.len());
        (function.takes.len().min(1) == arguments)
            .then(|| function.returns.clone())
            .flatten()
    }

    pub(super) fn expand(&self, text: &str, line: usize, locals: &[(String, String)]) -> Result<String, String> {
        let mut text = text.to_owned();
        loop {
            let marker = text.match_indices(MARK).find(|(at, _)| {
                let rest = &text[at + MARK.len()..];
                rest.starts_with("to ") || rest.starts_with("from ")
            });
            let Some((at, _)) = marker else {
                return Ok(text);
            };
            let before = text[..at].trim_end();
            let start = if before.ends_with(')') {
                let mut depth = 0usize;
                before.char_indices().rev().find_map(|(i, c)| {
                    match c {
                        ')' => depth += 1,
                        '(' => depth -= 1,
                        _ => {}
                    }
                    (depth == 0).then_some(i)
                })
            } else {
                Some(before.rfind(|c| !word_char(c) && c != '.').map_or(0, |i| i + 1))
            };
            let term = start.map(|start| &before[start..]).filter(|term| !term.is_empty()).ok_or_else(|| {
                format!("line {line}: put a name, a number or a term in parentheses before 'converted'")
            })?;
            let rest = &text[at + MARK.len()..];
            let (stated, rest) = match rest.strip_prefix("from ") {
                Some(rest) => {
                    let from = leading_word(rest);
                    let rest = rest[from.len()..].strip_prefix(" to ").ok_or_else(|| {
                        format!("line {line}: expected 'converted from TYPE to TYPE'")
                    })?;
                    (Some(from.to_owned()), rest)
                }
                None => (None, &rest[3..]),
            };
            let to = leading_word(rest);
            if to.is_empty() {
                return Err(format!("line {line}: expected a type name after 'converted to'"));
            }
            let from = stated.or_else(|| self.type_of(term, &text, locals)).ok_or_else(|| {
                format!("line {line}: cannot read the type of '{term}'. Write '{term} converted from TYPE to {to}'")
            })?;
            let chain = match self.chains(&from, to).as_slice() {
                [chain] => chain.clone(),
                [] => return Err(format!("line {line}: no coercion from {from} to {to} is in scope")),
                [first, second, ..] => {
                    return Err(format!(
                        "line {line}: two coercion chains lead from {from} to {to}: {} and {}. Call the functions you mean",
                        first.join(" then "),
                        second.join(" then ")
                    ))
                }
            };
            let converted = chain.iter().fold(term.to_owned(), |term, function| format!("({function} {term})"));
            let term_start = before.len() - term.len();
            let after = &rest[to.len()..];
            text = format!("{}{converted}{after}", &text[..term_start]);
        }
    }
}
