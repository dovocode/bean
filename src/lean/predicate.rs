//! Translate Boolean definitions from either proof graph into integer constraints.
//! Each graph supplies its own equivalence classes and comparison encoding.
use super::ast::{BinOp, GoalOp};
use crate::prove::rat::BigInt;
use crate::prove::smt::{Formula, LinLe};

const MAX_NESTING: usize = 64;

#[derive(Clone, Copy)]
pub(super) enum Predicate {
    Input(usize),
    Literal(bool),
    Compare(usize, GoalOp, usize),
    And(usize, usize),
    Or(usize, usize),
    Not(usize),
}

pub(super) struct Predicates {
    definitions: Vec<Option<Predicate>>,
    premises: Vec<(Predicate, bool)>,
    comparison: fn(usize, GoalOp, usize) -> Formula,
}

impl Predicates {
    pub fn new(count: usize, comparison: fn(usize, GoalOp, usize) -> Formula) -> Self {
        Self {
            definitions: vec![None; count],
            premises: Vec::new(),
            comparison,
        }
    }

    pub fn binary(&mut self, id: usize, op: BinOp, x: usize, y: usize, known: Option<bool>) {
        let predicate = match op {
            BinOp::And => Predicate::And(x, y),
            BinOp::Or => Predicate::Or(x, y),
            _ => match op.comparison(true) {
                Some(rel) => Predicate::Compare(x, rel, y),
                None => return,
            },
        };
        self.define(id, predicate, known);
    }

    pub fn define(&mut self, id: usize, predicate: Predicate, known: Option<bool>) {
        if let Some(value) = known {
            // Several premises may share the same true or false class.
            self.definitions[id] = Some(Predicate::Literal(value));
            if !matches!(predicate, Predicate::Literal(_)) {
                self.premises.push((predicate, value));
            }
        } else {
            self.definitions[id].get_or_insert(predicate);
        }
    }

    fn boolean(&self, id: usize) -> Predicate {
        self.definitions[id].unwrap_or(Predicate::Input(id))
    }

    // Allow a traversal per side. Count repeated uses so cycles and shared
    // subtrees cannot expand into an unbounded formula.
    fn expansion_budget(&self) -> usize {
        (2 * self.definitions.len()).max(256)
    }

    fn lower(&self, predicate: Predicate, remaining: &mut usize, depth: usize) -> Option<Formula> {
        *remaining = remaining.checked_sub(1)?;
        let depth = depth.checked_sub(1)?;
        Some(match predicate {
            // A callback can return either value. Use the same free variable
            // for equal calls. Positive integers mean true, all others false.
            Predicate::Input(id) => Formula::atom(LinLe::from_terms(
                vec![(id, BigInt::from_i64(-1))],
                BigInt::from_i64(-1),
            )),
            Predicate::Literal(true) => Formula::True,
            Predicate::Literal(false) => Formula::False,
            Predicate::Compare(x, op, y) => (self.comparison)(x, op, y),
            Predicate::Not(a) => Formula::not(self.lower(self.boolean(a), remaining, depth)?),
            Predicate::And(a, b) | Predicate::Or(a, b) => {
                // A flat list counts as one level, regardless of how the
                // parser grouped it. Only a change of connective needs recursion.
                let mut pending = vec![b, a];
                let mut terms = Vec::new();
                while let Some(id) = pending.pop() {
                    match (predicate, self.boolean(id)) {
                        (Predicate::And(..), Predicate::And(x, y))
                        | (Predicate::Or(..), Predicate::Or(x, y)) => {
                            *remaining = remaining.checked_sub(1)?;
                            pending.extend([y, x]);
                        }
                        (_, child) => terms.push(self.lower(child, remaining, depth)?),
                    }
                }
                if matches!(predicate, Predicate::And(..)) {
                    Formula::and(terms)
                } else {
                    Formula::or(terms)
                }
            }
        })
    }

    pub fn add_premises(&self, constraints: &mut Vec<Formula>) {
        let mut remaining = self.expansion_budget();
        for &(predicate, value) in &self.premises {
            // Keep atomic guards available even after a large compound premise.
            let formula = match predicate {
                Predicate::Compare(x, op, y) => (self.comparison)(x, op, y),
                _ => match self.lower(predicate, &mut remaining, MAX_NESTING) {
                    Some(f) => f,
                    None => continue,
                },
            };
            constraints.push(if value {
                formula
            } else {
                Formula::not(formula)
            });
        }
    }

    pub fn violation(&self, left: usize, op: GoalOp, right: usize) -> Option<Formula> {
        // Only a known Boolean side establishes the type of the other side.
        if !matches!(op, GoalOp::Eq | GoalOp::Ne)
            || (self.definitions[left].is_none() && self.definitions[right].is_none())
        {
            return None;
        }
        let mut remaining = self.expansion_budget();
        let a = self.lower(self.boolean(left), &mut remaining, MAX_NESTING)?;
        let b = self.lower(self.boolean(right), &mut remaining, MAX_NESTING)?;
        // Refuting equality requires disagreement. Refuting inequality
        // requires agreement, or disagreement with the complement.
        let b = if op == GoalOp::Ne { Formula::not(b) } else { b };
        Some(Formula::or(vec![
            Formula::and(vec![a.clone(), Formula::not(b.clone())]),
            Formula::and(vec![Formula::not(a), b]),
        ]))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cyclic_definitions_cannot_produce_a_partial_formula() {
        let mut graph = Predicates::new(3, |_, _, _| unreachable!());
        graph.define(0, Predicate::Not(1), None);
        graph.define(1, Predicate::And(0, 2), None);
        graph.define(2, Predicate::Literal(true), Some(true));
        assert!(graph.violation(0, GoalOp::Eq, 2).is_none());
    }
}
