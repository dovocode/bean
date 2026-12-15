mod model;
mod progress;
mod search;

use super::{identifier, Certificate, Line};
use std::fmt::Write;

struct Rule<'a> {
    name: &'a str,
    fair: bool,
    inputs: Vec<usize>,
    outputs: Vec<usize>,
}

enum Property {
    Bound { states: Vec<usize>, limit: usize },
    Never(Vec<usize>),
}

struct Claim<'a> {
    text: &'a str,
    property: Property,
}

pub(super) struct Population<'a> {
    group: &'a str,
    names: Vec<&'a str>,
    start: Vec<usize>,
    other: usize,
    rules: Vec<Rule<'a>>,
    claims: Vec<Claim<'a>>,
    progress: Option<usize>,
}

pub(super) fn parse<'a>(lines: &[Line<'a>]) -> Result<Population<'a>, String> {
    let [group, states, initial, other, body @ ..] = lines else {
        return Err("expected a group, states, starting agents, rules and a claim".into());
    };
    let group = group
        .after(2, "group ")?
        .strip_suffix(" of any size")
        .ok_or("write 'group NAME of any size'")?;
    identifier(group)?;
    let names: Vec<_> = states
        .after(2, "states ")?
        .split(',')
        .map(str::trim)
        .collect();
    for (i, name) in names.iter().enumerate() {
        identifier(name)?;
        if names[..i].contains(name) {
            return Err(format!("duplicate state '{name}'"));
        }
    }
    let resolve = |text: &str, separator: &str| {
        text.split(separator)
            .map(|name| {
                names.iter().position(|&s| s == name.trim()).ok_or_else(|| {
                    format!(
                        "unknown state '{}', choose from {}",
                        name.trim(),
                        names.join(", ")
                    )
                })
            })
            .collect::<Result<Vec<_>, _>>()
    };
    let start = resolve(initial.after(2, "start with ")?, " and ")?;
    let rest = resolve(other.after(2, "everyone else ")?, ",")?;
    let [other] = rest.as_slice() else {
        return Err("choose one state for everyone else".into());
    };
    let mut rules = Vec::new();
    let mut rule_names = std::collections::HashSet::new();
    let mut claims = Vec::new();
    let mut progress = None;
    let mut lines = body.iter().peekable();
    while let Some(header) = lines.next() {
        let text = header.after(2, "")?;
        if let Some(name) = text.strip_prefix("rule ") {
            if !rule_names.insert(name) {
                return Err(format!("line {}: duplicate rule '{name}'", header.number));
            }
            let fair = lines
                .next_if(|line| line.indent == 4 && line.text == "must run eventually")
                .is_some();
            let change = lines.next().ok_or("missing rule body")?.after(4, "")?;
            let (before, after) = change
                .split_once(" becomes ")
                .or_else(|| change.split_once(" become "))
                .ok_or_else(|| {
                    format!("rule '{name}' needs 'A becomes B' or 'A and B become C and D'")
                })?;
            let inputs = resolve(before, " and ")?;
            let outputs = resolve(after, " and ")?;
            if inputs.len() != outputs.len() {
                return Err(format!("rule '{name}' changes the number of agents"));
            }
            rules.push(Rule {
                name,
                fair,
                inputs,
                outputs,
            });
            continue;
        }
        if let Some(state) = text.strip_prefix("eventually everyone stays ") {
            let goals = resolve(state, ",")?;
            let [goal] = goals.as_slice() else {
                return Err("give one final state".into());
            };
            if progress.replace(*goal).is_some() {
                return Err(format!(
                    "line {}: only one final state can hold for everyone",
                    header.number
                ));
            }
            continue;
        }
        let property = if let Some(bound) = text.strip_prefix("always at most ") {
            let (limit, watched) = bound
                .split_once(" in ")
                .ok_or("write 'always at most N in STATE or STATE'")?;
            let limit = limit
                .parse::<usize>()
                .map_err(|_| "the bound must be a nonnegative integer")?;
            let mut states = resolve(watched, " or ")?;
            states.sort_unstable();
            states.dedup();
            Property::Bound { states, limit }
        } else if let Some(bad) = text
            .strip_prefix("never ")
            .and_then(|s| s.strip_suffix(" together"))
        {
            Property::Never(resolve(bad, " and ")?)
        } else {
            return Err(format!(
                "line {}: expected a rule, 'always at most N in STATE' 'never A and B together' or 'eventually everyone stays STATE'",
                header.number
            ));
        };
        claims.push(Claim { text, property });
    }
    if (claims.is_empty() && progress.is_none()) || rules.is_empty() {
        return Err("a population needs at least one rule and one claim".into());
    }
    Ok(Population {
        group,
        names,
        start,
        other: *other,
        rules,
        claims,
        progress,
    })
}

impl Population<'_> {
    // Preserve the cheap proof when the watched count can never increase.
    fn nonincreasing(&self, watched: &[usize]) -> bool {
        let count = |agents: &[usize]| agents.iter().filter(|s| watched.contains(s)).count();
        self.rules
            .iter()
            .all(|r| count(&r.outputs) <= count(&r.inputs))
    }

    pub(super) fn certificate(&self, budget: usize, max_k: usize) -> Result<Certificate, String> {
        let start = &self.start;
        let other = self.other;
        let transitions = self
            .rules
            .iter()
            .map(|r| (&r.inputs, &r.outputs))
            .collect::<Vec<_>>();
        let mut lean = format!("{}\n-- State indices in declaration order: {}\ndef rules : Population.Rules := {transitions:?}\n",
            include_str!("Population.lean"), self.names.join(", "));
        let direct = self.claims.iter().all(|claim| match &claim.property {
            Property::Bound { states, .. } => self.nonincreasing(states),
            Property::Never(_) => false,
        });
        let mut details = Vec::new();
        if direct && !self.claims.is_empty() {
            details.push("No rule increases the watched count.".into());
        } else if !direct {
            let basis = search::find_basis(self, budget)?;
            writeln!(lean, "def basis : List Population.Need := {basis:?}").unwrap();
            details.push("No reachable group contains any of these combinations.".into());
            for need in &basis {
                let pattern = need
                    .iter()
                    .map(|(state, n)| format!("at least {n} in {}", self.names[*state]))
                    .collect::<Vec<_>>()
                    .join(" and ");
                details.push(format!("  {pattern}"));
            }
        }
        let mut laws = Vec::new();
        for (i, claim) in self.claims.iter().enumerate() {
            let name = if i == 0 {
                "population_bound".into()
            } else {
                format!("population_bound_{}", i + 1)
            };
            writeln!(
                lean,
                "theorem {name} (extra : Nat) (agents : List Population.State)
    (run : Population.Reachable rules ({start:?} ++ List.replicate extra {other}) agents) :"
            )
            .unwrap();
            let total = match &claim.property {
                Property::Bound { states, limit } => {
                    writeln!(
                        lean,
                        "    Population.count {states:?} agents ≤ {limit} := by"
                    )
                    .unwrap();
                    if direct {
                        if states.contains(&other)
                            || start.iter().filter(|s| states.contains(s)).count() > *limit
                        {
                            return Err(
                                "the starting group exceeds the bound for some group size".into()
                            );
                        }
                        writeln!(lean, "  exact Population.sound rules {start:?} {other} {states:?} {limit} (by decide) extra agents run").unwrap();
                        laws.push(name);
                        continue;
                    }
                    format!(
                        "  have total := Population.count_le {states:?} agents\n  simp at total\n"
                    )
                }
                Property::Never(states) => {
                    let mut counts = std::collections::BTreeMap::new();
                    for state in states {
                        *counts.entry(state).or_insert(0usize) += 1;
                    }
                    let entries = counts.into_iter().collect::<Vec<_>>();
                    writeln!(lean, "    ¬ Population.Covers agents {entries:?} := by").unwrap();
                    "  simp only [Population.Covers, List.forall_mem_cons]\n  simp\n".to_string()
                }
            };
            writeln!(lean, "  have excluded := Population.avoids rules {start:?} {other} basis (by decide) extra agents run
  simp only [basis, List.forall_mem_cons, Population.Covers] at excluded
  simp at excluded
{total}  grind").unwrap();
            laws.push(name);
        }
        let mut labels: Vec<_> = self.claims.iter().map(|c| c.text.to_string()).collect();
        if let Some(goal) = self.progress {
            if let Err(why) = self.prove_progress(goal, budget, &mut lean, &mut details) {
                let model = self.model(self.group)?;
                if let Some(trace) = crate::prove::population_failure(&model, max_k)? {
                    return Err(trace);
                }
                return Err(format!(
                    "inconclusive: {why}. No counterexample found through {max_k} steps. Check a specific size with --param {}={}",
                    self.group,
                    self.start.len()
                ));
            }
            laws.push("population_progress".into());
            labels.push(format!("eventually everyone stays {}", self.names[goal]));
        }
        let claims = labels.join(", ");
        Ok(Certificate {
            lean,
            laws,
            details,
            summary: format!(
                "{claims} for all group sizes from {} upwards",
                self.start.len()
            ),
        })
    }
}
