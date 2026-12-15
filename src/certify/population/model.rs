//! Agents in the same local state are interchangeable. Keep one counter per
//! state, including idle agents, and apply the whole rule in a single step.
use super::{Population, Property};
use crate::model::*;
use std::collections::BTreeMap;

pub(super) fn counts(agents: &[usize]) -> BTreeMap<usize, i32> {
    let mut result = BTreeMap::new();
    for &state in agents {
        *result.entry(state).or_default() += 1;
    }
    result
}

fn requires(field: usize, n: i32) -> BoolExpr {
    BoolExpr::Compare {
        left: IntExpr::Field(field),
        op: Comparison::Ge,
        right: IntExpr::Literal(n),
    }
}

impl Population<'_> {
    pub(in crate::certify) fn model(&self, name: &str) -> Result<Model, String> {
        let minimum = i32::try_from(self.start.len()).map_err(|_| "starting group too large")?;
        let initial = counts(&self.start);
        let mut fields = Vec::new();
        for (i, state) in self.names.iter().enumerate() {
            let n = initial.get(&i).copied().unwrap_or(0);
            let initial = if i == self.other {
                IntExpr::Sub(
                    Box::new(IntExpr::Param(0)),
                    Box::new(IntExpr::Literal(minimum - n)),
                )
            } else {
                IntExpr::Literal(n)
            };
            fields.push(Field {
                name: state.to_string(),
                initial,
                ty: FieldType::Int,
            });
        }
        let mut actions = Vec::new();
        for rule in &self.rules {
            let mut delta = counts(&rule.outputs);
            let mut guards = Vec::new();
            for (field, n) in counts(&rule.inputs) {
                guards.push(requires(field, n));
                *delta.entry(field).or_default() -= n;
            }
            let updates = delta
                .into_iter()
                .filter(|(_, n)| *n != 0)
                .map(|(field, n)| Update {
                    field,
                    kind: UpdateKind::Increase,
                    value: IntExpr::Literal(n),
                })
                .collect();
            actions.push(Action {
                name: rule.name.into(),
                fairness: if rule.fair {
                    Fairness::Weak
                } else {
                    Fairness::None
                },
                guards,
                updates,
            });
        }
        let mut claims = Vec::new();
        for claim in &self.claims {
            let predicate = match &claim.property {
                Property::Bound { states, limit } => BoolExpr::Compare {
                    left: states
                        .iter()
                        .copied()
                        .map(IntExpr::Field)
                        .reduce(|a, b| IntExpr::Add(Box::new(a), Box::new(b)))
                        .unwrap(),
                    op: Comparison::Le,
                    right: IntExpr::Literal(i32::try_from(*limit).unwrap_or(i32::MAX)),
                },
                Property::Never(states) => {
                    let forbidden = counts(states)
                        .into_iter()
                        .map(|(s, n)| requires(s, n))
                        .reduce(|a, b| BoolExpr::And(Box::new(a), Box::new(b)))
                        .unwrap();
                    BoolExpr::Not(Box::new(forbidden))
                }
            };
            claims.push(Claim {
                label: claim.text.trim_start_matches("always ").into(),
                kind: ClaimKind::Invariant(predicate),
            });
        }
        if let Some(goal) = self.progress {
            claims.push(Claim {
                label: format!("eventually everyone stays {}", self.names[goal]),
                kind: ClaimKind::EventuallyAlways(BoolExpr::Compare {
                    left: IntExpr::Field(goal),
                    op: Comparison::Eq,
                    right: IntExpr::Param(0),
                }),
            });
        }
        Ok(Model {
            name: name.into(),
            params: vec![Param {
                name: self.group.into(),
            }],
            param_assumptions: vec![BoolExpr::Compare {
                left: IntExpr::Param(0),
                op: Comparison::Ge,
                right: IntExpr::Literal(minimum),
            }],
            fields,
            actions,
            claims,
            enums: Vec::new(),
            additional_starts: Vec::new(),
            symmetric_groups: Vec::new(),
        })
    }
}
