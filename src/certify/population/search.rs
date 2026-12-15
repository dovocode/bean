//! Backward coverability. A pattern denotes every population that contains
//! at least the listed agents, regardless of what the other agents do.
use super::{Claim, Population, Property};
use std::collections::BTreeMap;
use std::fmt::Write;

#[derive(Clone, Default)]
struct Pattern(BTreeMap<usize, usize>);

impl Pattern {
    fn add(&mut self, states: &[usize]) -> Result<(), String> {
        for s in states {
            let count = self.0.entry(*s).or_default();
            *count = count
                .checked_add(1)
                .ok_or("inconclusive: population count overflow")?;
        }
        Ok(())
    }

    fn remove(&mut self, state: usize) -> bool {
        let Some(count) = self.0.get_mut(&state) else {
            return false;
        };
        *count -= 1;
        if *count == 0 {
            self.0.remove(&state);
        }
        true
    }

    fn count(&self, state: usize) -> usize {
        self.0.get(&state).copied().unwrap_or(0)
    }

    fn covers(&self, other: &Self) -> bool {
        other.0.iter().all(|(&s, &n)| self.count(s) >= n)
    }

    fn describe(&self, names: &[&str]) -> String {
        self.0
            .iter()
            .map(|(&s, n)| format!("{} = {n}", names[s]))
            .collect::<Vec<_>>()
            .join(", ")
    }

    fn entries(&self) -> Vec<(usize, usize)> {
        self.0.iter().map(|(&s, &n)| (s, n)).collect()
    }
}

enum Next {
    Violation(usize),
    Step { rule: usize, target: usize },
}

struct Node {
    need: Pattern,
    next: Next,
}

struct Search<'a> {
    model: &'a Population<'a>,
    initial: Pattern,
    limit: usize,
    nodes: Vec<Node>,
}

impl Search<'_> {
    fn insert(&mut self, need: Pattern, next: Next) -> Result<(), String> {
        // Every larger requirement is already accounted for, including
        // all of its predecessors, by monotonicity of the rules.
        if self.nodes.iter().any(|node| need.covers(&node.need)) {
            return Ok(());
        }
        if self.nodes.len() >= self.limit {
            return Err(format!(
                "inconclusive: population search exceeded {} patterns. Raise --max-states",
                self.limit
            ));
        }
        let starts_here = need.0.iter().all(|(&state, &count)| {
            state == self.model.other || self.initial.count(state) >= count
        });
        self.nodes.push(Node { need, next });
        if starts_here {
            return Err(self.replay(self.nodes.len() - 1)?);
        }
        Ok(())
    }

    fn replay(&self, mut index: usize) -> Result<String, String> {
        let model = self.model;
        let mut agents = self.initial.clone();
        let other = model.other;
        let extra = self.nodes[index]
            .need
            .count(other)
            .saturating_sub(agents.count(other));
        let size = model
            .start
            .len()
            .checked_add(extra)
            .ok_or("inconclusive: group size overflow")?;
        if extra != 0 {
            *agents.0.entry(other).or_default() += extra;
        }
        let mut trace = format!("  initial: {}", agents.describe(&model.names));
        let mut steps = 0;
        loop {
            match self.nodes[index].next {
                Next::Violation(claim) => {
                    let claim = &model.claims[claim];
                    let failed = match &claim.property {
                        Property::Bound { states, limit } => {
                            states.iter().map(|s| agents.count(*s)).sum::<usize>() > *limit
                        }
                        Property::Never(states) => {
                            let mut forbidden = Pattern::default();
                            forbidden.add(states)?;
                            agents.covers(&forbidden)
                        }
                    };
                    if !failed {
                        return Err("inconclusive: trace did not violate the claim".into());
                    }
                    return Ok(format!(
                        "claim '{}' disproved with {size} {} after {steps} steps\n{trace}",
                        claim.text, model.group
                    ));
                }
                Next::Step { rule, target } => {
                    let rule = &model.rules[rule];
                    for &s in &rule.inputs {
                        if !agents.remove(s) {
                            return Err("inconclusive: trace needs a missing agent".into());
                        }
                    }
                    agents.add(&rule.outputs)?;
                    steps += 1;
                    write!(
                        trace,
                        "\n  step {steps}: {} -> {}",
                        rule.name,
                        agents.describe(&model.names)
                    )
                    .unwrap();
                    index = target;
                }
            }
        }
    }

    fn seed(&mut self, i: usize, claim: &Claim<'_>) -> Result<(), String> {
        match &claim.property {
            Property::Never(states) => {
                let mut need = Pattern::default();
                need.add(states)?;
                self.insert(need, Next::Violation(i))
            }
            Property::Bound { states, limit } => {
                // Enumerate all ways to distribute limit + 1 agents among
                // the watched states. The stack grows with the states, not the limit.
                let bad = limit
                    .checked_add(1)
                    .ok_or("inconclusive: bound too large")?;
                // There are at least bad + 1 distributions for two or more states.
                if states.len() > 1 && bad >= self.limit {
                    return Err(
                        "inconclusive: too many initial patterns. Raise --max-states".into(),
                    );
                }
                let mut stack = vec![(0, bad, Pattern::default())];
                while let Some((pos, left, mut need)) = stack.pop() {
                    let state = states[pos];
                    if pos + 1 == states.len() {
                        if left > 0 {
                            need.0.insert(state, left);
                        }
                        self.insert(need, Next::Violation(i))?;
                    } else {
                        let count = need.count(state);
                        if count < left {
                            let mut more = need.clone();
                            more.0.insert(state, count + 1);
                            stack.push((pos, left, more));
                        }
                        stack.push((pos + 1, left - count, need));
                    }
                }
                Ok(())
            }
        }
    }
}

pub(super) fn find_basis(
    model: &Population<'_>,
    limit: usize,
) -> Result<Vec<Vec<(usize, usize)>>, String> {
    let mut initial = Pattern::default();
    initial.add(&model.start)?;
    let mut search = Search {
        model,
        initial,
        limit,
        nodes: Vec::new(),
    };
    for (i, claim) in model.claims.iter().enumerate() {
        search.seed(i, claim)?;
    }
    let mut target = 0;
    while target < search.nodes.len() {
        for (i, rule) in model.rules.iter().enumerate() {
            // To cover the target after a step, keep everything the outputs
            // cannot supply, then require all inputs as distinct agents.
            let mut need = search.nodes[target].need.clone();
            for &state in &rule.outputs {
                need.remove(state);
            }
            need.add(&rule.inputs)?;
            search.insert(need, Next::Step { rule: i, target })?;
        }
        target += 1;
    }
    // A smaller pattern may have been discovered later. Keep the parent
    // links for replay until the search ends, then omit redundant patterns.
    let mut basis = Vec::new();
    for (i, node) in search.nodes.iter().enumerate() {
        if !search.nodes[i + 1..]
            .iter()
            .any(|later| node.need.covers(&later.need))
        {
            basis.push(node.need.entries());
        }
    }
    Ok(basis)
}
