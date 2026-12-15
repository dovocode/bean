//! Satisfiability over arbitrary Boolean streams. Each branch fixes only the
//! signals it reads, so a step does not enumerate every possible assignment.
use super::{compile, expand, find_fair_cycle, Graph, Node, Temporal};
use crate::model::Signal;
use std::collections::{hash_map::Entry, BTreeSet, HashMap, VecDeque};

pub(crate) fn signal_witness(
    signals: &[&str],
    assumptions: &[Temporal<Signal>],
    claim: Option<&Temporal<Signal>>,
    limit: usize,
) -> Result<Option<String>, String> {
    let mut nodes = Vec::new();
    let mut initial = BTreeSet::new();
    for assumption in assumptions {
        initial.insert(compile(assumption, false, &mut nodes));
    }
    if let Some(claim) = claim {
        initial.insert(compile(claim, true, &mut nodes));
    }
    let mut fairness = Vec::new();
    // Edge zero means time advanced. Fairness IDs start at one.
    for (id, node) in nodes.iter().enumerate() {
        if matches!(node, Node::Until(_, _, true) | Node::Release(_, _, true)) {
            fairness.push(id + 1);
        }
    }

    let mut graph = Graph {
        states: vec![],
        edges: vec![],
    };
    let mut ids = HashMap::new();
    let mut parents = Vec::new();
    let mut enabled = Vec::new();
    let mut pending = VecDeque::from([(initial, None::<usize>)]);
    let mut edges = 0usize;
    while let Some((obligations, parent)) = pending.pop_front() {
        let options = expand(
            &nodes,
            &obligations,
            |signal| {
                Ok(match signal {
                    Signal::Constant(value) => Some(*value),
                    Signal::Input(_) => None,
                })
            },
            limit,
        )?;
        'branch: for option in options {
            let id = match ids.entry(option) {
                Entry::Occupied(known) => *known.get(),
                Entry::Vacant(new) => {
                    let future = new.key();
                    let mut values = vec![-1; signals.len()];
                    for &literal in &future.deferred_tests {
                        let Node::Test(Signal::Input(index), expected) = nodes[literal] else {
                            unreachable!()
                        };
                        let index = *index;
                        let value = i32::from(expected);
                        if values[index] != -1 && values[index] != value {
                            continue 'branch;
                        }
                        values[index] = value;
                    }
                    let id = graph.states.len();
                    if id >= limit {
                        return Err(format!("inconclusive: signal search exceeds {limit} states. Raise --max-states"));
                    }
                    graph.states.push(values);
                    graph.edges.push(Vec::new());
                    parents.push(parent);
                    enabled.push(future.postponed.iter().map(|n| n + 1).collect());
                    pending.push_back((future.next.clone(), Some(id)));
                    new.insert(id);
                    id
                }
            };
            if let Some(from) = parent {
                edges += 1;
                if edges > limit.saturating_mul(64) {
                    return Err(
                        "inconclusive: too many signal transitions. Raise --max-states".into(),
                    );
                }
                graph.edges[from].push((0, id));
            }
        }
    }
    let all = (0..graph.states.len()).collect();
    let Some((anchor, cycle)) = find_fair_cycle(&graph, all, &enabled, &fairness, &[], |_| true)
    else {
        return Ok(None);
    };
    if claim.is_none() {
        // The assumptions are consistent. Only failures need a trace.
        return Ok(Some(String::new()));
    }
    let mut path = vec![anchor];
    while let Some(prev) = parents[*path.last().unwrap()] {
        path.push(prev);
    }
    path.reverse();
    let start = path.len() - 1;
    path.extend(cycle.iter().take(cycle.len() - 1).map(|&(_, to)| to));
    let mut trace = String::new();
    for (time, id) in path.into_iter().enumerate() {
        // Choosing false for unconstrained bits gives a concrete witness.
        let row: Vec<_> = signals
            .iter()
            .zip(&graph.states[id])
            .map(|(signal, value)| format!("{signal} = {}", *value == 1))
            .collect();
        trace.push_str(&format!("  time {time}: {}\n", row.join(", ")));
    }
    Ok(Some(format!("{trace}  repeat from time {start} forever")))
}
