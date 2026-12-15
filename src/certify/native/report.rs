use super::proof::ProofFailure;
use crate::imports::SourceLine;
use std::fmt::Write;

#[derive(Default)]
pub(crate) struct LawReport {
    pub verified: usize,
    pub unverified: usize,
    pub disproved: usize,
    pub(super) laws: Vec<Law>,
}

pub(super) struct Reporter<'a> {
    pub report: LawReport,
    pub locate: &'a dyn Fn(usize) -> SourceLine,
}

pub(super) struct Law {
    name: String,
    declaration: SourceLine,
    outcome: Result<(), ProofFailure>,
    trace: Vec<String>,
}

impl Law {
    fn status(&self) -> (&'static str, Option<&str>) {
        match &self.outcome {
            Ok(()) => ("verified", None),
            Err(ProofFailure::Unverified(reason)) => ("unverified", Some(reason)),
            Err(ProofFailure::Disproved(reason)) => ("disproved", Some(reason)),
        }
    }
}

impl Reporter<'_> {
    pub(super) fn record(
        &mut self,
        id: &str,
        line: usize,
        mut outcome: Result<(), ProofFailure>,
        trace: Vec<String>,
    ) {
        let declaration = (self.locate)(line);
        let report = &mut self.report;
        match &mut outcome {
            Ok(()) => report.verified += 1,
            Err(error) => {
                let reason = match error {
                    ProofFailure::Disproved(reason) => {
                        report.disproved += 1;
                        reason
                    }
                    ProofFailure::Unverified(reason) => {
                        report.unverified += 1;
                        reason
                    }
                };
                *reason = match SourceLine::split_diagnostic(reason) {
                    Some((n, text)) => (self.locate)(n).diagnostic(text),
                    None => declaration.diagnostic(&format!(": {reason}")),
                };
            }
        }
        report.laws.push(Law {
            name: id.into(),
            declaration,
            outcome,
            trace,
        });
    }
}

impl LawReport {
    pub fn text(&self) -> String {
        let mut lines = Vec::new();
        for law in &self.laws {
            let (status, reason) = law.status();
            lines.push(format!("{status} {}", law.name));
            if let Some(reason) = reason {
                lines.push(format!("  {reason}"));
            }
            lines.extend(law.trace.iter().cloned());
        }
        lines.join("\n")
    }

    pub fn json(&self, root: &str) -> String {
        let mut rows = Vec::new();
        for law in &self.laws {
            let (status, reason) = law.status();
            let file = law.declaration.file.as_deref().unwrap_or(root);
            let trace = law
                .trace
                .iter()
                .map(|line| quote(line))
                .collect::<Vec<_>>()
                .join(",");
            rows.push(format!(
                r#"{{"law":{},"status":"{status}","file":{},"line":{},"reason":{},"trace":[{trace}]}}"#,
                quote(&law.name), quote(file), law.declaration.line,
                reason.map(quote).unwrap_or_else(|| "null".into())
            ));
        }
        format!(
            r#"{{"verified":{},"unverified":{},"disproved":{},"laws":[{}]}}"#,
            self.verified,
            self.unverified,
            self.disproved,
            rows.join(",")
        )
    }
}

fn quote(value: &str) -> String {
    let mut out = String::from("\"");
    for c in value.chars() {
        match c {
            '"' | '\\' => {
                out.push('\\');
                out.push(c);
            }
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\0'..='\u{1f}' => write!(out, "\\u{:04x}", c as u32).unwrap(),
            _ => out.push(c),
        }
    }
    out.push('"');
    out
}
