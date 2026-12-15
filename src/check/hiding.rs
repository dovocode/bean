//! Check finite visible traces, allowing abstract steps that change only hidden fields.
use super::{Graph, Model, RefinementSummary, State};
use std::collections::{BTreeSet, HashSet, VecDeque};

pub(super) fn verify(
    model: &Model,
    concrete: &Graph,
    specification: &Graph,
    visible: &[usize],
    observed: &[State],
    limit: usize,
) -> Result<RefinementSummary, String> {
    let matches = |a: usize, c: usize| {
        visible
            .iter()
            .zip(&observed[c])
            .all(|(&i, &v)| specification.states[a][i] == v)
    };
    // Keep every possible witness for this prefix. Merging sets reached by
    // different prefixes could let one history borrow another's next step.
    let closure = |c: usize, seeds: Vec<usize>| {
        let mut found = BTreeSet::new();
        let mut todo = seeds;
        while let Some(a) = todo.pop() {
            if matches(a, c) && found.insert(a) {
                todo.extend(specification.edges[a].iter().map(|&(_, to)| to));
            }
        }
        found.into_iter().collect::<Vec<_>>()
    };
    let mut pending = VecDeque::new();
    let mut seen = HashSet::new();
    let mut parent: Vec<Option<(usize, usize)>> = Vec::new();
    for &root in &concrete.initials {
        let possible = closure(root, specification.initials.clone());
        if possible.is_empty() {
            return Err(format!(
                "no matching abstract start for {}",
                model.describe_state(&concrete.states[root])
            ));
        }
        if seen.insert((root, possible.clone())) {
            pending.push_back((parent.len(), root, possible));
            parent.push(None);
        }
    }
    let mut steps = 0;
    let mut stutters = 0;
    while let Some((id, from, possible)) = pending.pop_front() {
        for &(action, to) in &concrete.edges[from] {
            let next = if observed[from] == observed[to] {
                stutters += 1;
                possible.clone()
            } else {
                steps += 1;
                let successors = possible
                    .iter()
                    .flat_map(|&a| &specification.edges[a])
                    .map(|&(_, target)| target)
                    .collect();
                closure(to, successors)
            };
            if next.is_empty() {
                let mut path = vec![model.actions[action].name.as_str()];
                let mut cursor = id;
                while let Some((prev, act)) = parent[cursor] {
                    path.push(&model.actions[act].name);
                    cursor = prev;
                }
                path.reverse();
                return Err(format!(
                    "no abstract history matches {} -> {}",
                    path.join(" -> "),
                    model.describe_state(&concrete.states[to])
                ));
            }
            if seen.insert((to, next.clone())) {
                if seen.len() > limit {
                    return Err(format!(
                        "inconclusive: more than {limit} distinct refinement histories"
                    ));
                }
                pending.push_back((parent.len(), to, next));
                parent.push(Some((id, action)));
            }
        }
    }
    Ok(RefinementSummary {
        concrete_states: seen.len(),
        concrete_transitions: steps + stutters,
        abstract_steps: steps,
        stuttering_steps: stutters,
    })
}
