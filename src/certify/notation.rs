//! User notation is rewritten to ordinary expressions before any checking.
//!
//! The checker, replay and both exports only see the rewritten text, so a
//! notation cannot prove anything the plain expression would not.
use super::identifier;

const KEYWORDS: &[&str] = &[
    "and", "or", "implies", "is", "not", "at", "least", "most", "greater", "less", "than", "for",
    "every", "any", "there", "fun", "pair", "pack", "with", "explicit", "over", "time", "then",
    "given", "means", "as", "in", "notation",
];
const BINDERS: &[&str] = &["for every ", "there is ", "fun ", "pair "];

struct Notation<'a> {
    name: &'a str,
    parameters: Vec<&'a str>,
    body: String,
    // Names the body binds itself, and names it takes from the theory.
    bound: Vec<String>,
    free: Vec<String>,
}

#[derive(Default)]
pub(super) struct Notations<'a>(Vec<Notation<'a>>);

fn word_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

// Each word with its start. A word after a dot is a field or constructor name.
fn words(text: &str) -> impl Iterator<Item = (usize, &str)> {
    let mut rest = 0;
    std::iter::from_fn(move || {
        let start = rest + text[rest..].find(word_char)?;
        let end = text[start..]
            .find(|c| !word_char(c))
            .map_or(text.len(), |length| start + length);
        rest = end;
        Some((start, &text[start..end]))
    })
}

fn names(text: &str) -> impl Iterator<Item = &str> {
    words(text)
        .filter(|(start, word)| {
            !text[..*start].ends_with('.') && !word.starts_with(|c: char| c.is_ascii_digit())
        })
        .map(|(_, word)| word)
}

fn binders(text: &str) -> Vec<&str> {
    let mut found = vec![];
    for binder in BINDERS {
        for (at, _) in text.match_indices(binder) {
            if !text[..at].ends_with(word_char) {
                found.extend(names(&text[at + binder.len()..]).next());
            }
        }
    }
    found
}

// Names one proof or declaration line brings into scope for later lines.
pub(super) fn local_names(text: &str) -> Vec<&str> {
    for prefix in ["for any ", "given ", "infer ", "takes ", "have ", "suffices "] {
        if let Some(rest) = text.strip_prefix(prefix) {
            return names(rest.split(':').next().unwrap_or("")).collect();
        }
    }
    for prefix in ["introduce ", "compare at ", "by contradiction as ", "case "] {
        if let Some(rest) = text.strip_prefix(prefix) {
            return names(rest).collect();
        }
    }
    if text.starts_with("take apart ") || text.starts_with("consider ") {
        return text.rsplit_once(" as ").map_or(vec![], |(_, rest)| names(rest).collect());
    }
    if let Some((_, rest)) = text.strip_prefix("coinduct with ").and_then(|t| t.split_once(" keeping ")) {
        return names(rest.split(" where ").next().unwrap_or("")).collect();
    }
    vec![]
}

impl<'a> Notations<'a> {
    pub(super) fn active(&self, name: &str) -> bool {
        self.0.iter().any(|n| n.name == name)
    }

    pub(super) fn declare(&mut self, text: &'a str, line: usize, declared: &[&str]) -> Result<(), String> {
        let usage = || format!("line {line}: expected 'notation NAME PARAMETERS means EXPRESSION'");
        let (signature, body) = text.split_once(" means ").ok_or_else(usage)?;
        let mut parameters: Vec<_> = signature.split_whitespace().collect();
        if parameters.is_empty() || body.trim().is_empty() {
            return Err(usage());
        }
        let name = parameters.remove(0);
        for (i, word) in std::iter::once(&name).chain(&parameters).enumerate() {
            identifier(word).map_err(|why| format!("line {line}: {why}"))?;
            if KEYWORDS.contains(word) || self.active(word) || declared.contains(word) {
                return Err(format!("line {line}: '{word}' already has a meaning"));
            }
            if parameters[..i.saturating_sub(1)].contains(word) || (i > 0 && *word == name) {
                return Err(format!("line {line}: duplicate notation parameter '{word}'"));
            }
        }
        // Earlier notations are rewritten now, so no notation can reach itself.
        let body = self.expand(body.trim(), line, &[])?;
        let bound: Vec<String> = binders(&body).into_iter().map(String::from).collect();
        if let Some(parameter) = parameters.iter().find(|p| bound.iter().any(|b| b == *p)) {
            return Err(format!("line {line}: the notation binds its own parameter '{parameter}'"));
        }
        let free = names(&body)
            .filter(|w| !KEYWORDS.contains(w) && !parameters.contains(w) && !bound.iter().any(|b| b == w))
            .map(String::from)
            .collect();
        self.0.push(Notation { name, parameters, body, bound, free });
        Ok(())
    }

    pub(super) fn remove(&mut self, name: &str, line: usize) -> Result<(), String> {
        let before = self.0.len();
        self.0.retain(|n| n.name != name);
        if self.0.len() == before {
            return Err(format!("line {line}: 'remove notation' needs the name of a declared notation"));
        }
        Ok(())
    }

    // `local` holds the names bound around this line. A notation never
    // captures them and never lets its own binders capture an argument.
    pub(super) fn expand(&self, text: &str, line: usize, local: &[String]) -> Result<String, String> {
        if self.0.is_empty() {
            return Ok(text.into());
        }
        let here = binders(text);
        let mut output = String::new();
        let mut copied = 0;
        let mut found = words(text).peekable();
        while let Some((start, word)) = found.next() {
            let Some(notation) = self.0.iter().find(|n| n.name == word) else {
                continue;
            };
            if start < copied || text[..start].ends_with(['.', '$']) {
                continue;
            }
            let mut end = start + word.len();
            let mut arguments = vec![];
            for _ in &notation.parameters {
                let rest = &text[end..];
                let argument = rest.trim_start();
                let skipped = rest.len() - argument.len();
                let length = if argument.starts_with('(') {
                    super::theory::split_outer(&argument[1..], ")").map(|(inside, _)| inside.len() + 2)
                } else {
                    Some(argument.find(|c| !word_char(c) && c != '.').unwrap_or(argument.len()))
                };
                let length = length.filter(|length| *length > 0 && skipped > 0).ok_or_else(|| {
                    format!(
                        "line {line}: notation '{word}' needs {} arguments. Put each longer argument in parentheses",
                        notation.parameters.len()
                    )
                })?;
                let argument = &argument[..length];
                let inside = argument.strip_prefix('(').map_or(argument, |a| &a[..a.len() - 1]);
                if let Some(captured) = names(inside).find(|w| notation.bound.iter().any(|b| b == w)) {
                    return Err(format!(
                        "line {line}: notation '{word}' binds '{captured}' itself. Rename '{captured}' in its argument"
                    ));
                }
                arguments.push(self.expand(inside, line, local)?);
                end += skipped + length;
            }
            if let Some(captured) = notation.free.iter().find(|f| local.contains(f) || here.contains(&f.as_str())) {
                return Err(format!(
                    "line {line}: notation '{word}' refers to '{captured}' from the theory. Rename the local '{captured}'"
                ));
            }
            output.push_str(&text[copied..start]);
            output.push('(');
            let mut written = 0;
            for (at, part) in words(&notation.body) {
                let index = notation.parameters.iter().position(|p| *p == part);
                let Some(index) = index.filter(|_| !notation.body[..at].ends_with('.')) else {
                    continue;
                };
                output.push_str(&notation.body[written..at]);
                let argument = &arguments[index];
                if argument.chars().all(|c| word_char(c) || c == '.') {
                    output.push_str(argument);
                } else {
                    output.push_str(&format!("({argument})"));
                }
                written = at + part.len();
            }
            output.push_str(&notation.body[written..]);
            output.push(')');
            copied = end;
        }
        output.push_str(&text[copied..]);
        Ok(output)
    }
}
