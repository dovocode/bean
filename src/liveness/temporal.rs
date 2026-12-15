//! Search for a fair execution of the negated formula. A product state pairs a
//! model state with the obligations carried into the next step of that execution.
use std::collections::{hash_map::Entry, BTreeSet, HashMap, HashSet, VecDeque};

use super::{find_fair_cycle, format_lasso_trace};
use crate::model::{BoolExpr, Graph, Model, Temporal, TemporalTest};

mod signals;
pub(crate) use signals::signal_witness;

enum Node<'a, P> {
    Constant(bool),
    Test(&'a P, bool),
    And(usize, usize),
    Or(usize, usize),
    Next(usize),
    Until(usize, usize, bool),
    Release(usize, usize, bool),
}

// Push negation down to state predicates. The dual of "a until b" is
// "not b holds through the first not a, or forever" (release).
fn compile<'a, P>(expr: &'a Temporal<P>, negated: bool, nodes: &mut Vec<Node<'a, P>>) -> usize {
    use Temporal::*;
    let node = match expr {
        Atom(predicate) => Node::Test(predicate, !negated),
        Implies(a, b) => {
            let left = compile(a, !negated, nodes);
            let right = compile(b, negated, nodes);
            if negated {
                Node::And(left, right)
            } else {
                Node::Or(left, right)
            }
        }
        Not(child) => return compile(child, !negated, nodes),
        Next(child) => Node::Next(compile(child, negated, nodes)),
        Always(child) | Eventually(child) => {
            let eventual = matches!(expr, Eventually(_)) != negated;
            let left = nodes.len();
            nodes.push(Node::Constant(eventual));
            let right = compile(child, negated, nodes);
            if eventual {
                Node::Until(left, right, true)
            } else {
                Node::Release(left, right, false)
            }
        }
        And(a, b) | Or(a, b) | Until(a, b) | Unless(a, b) => {
            let left = compile(a, negated, nodes);
            let right = compile(b, negated, nodes);
            match (expr, negated) {
                (Until(..), false) => Node::Until(left, right, true),
                (Until(..), true) => Node::Release(left, right, false),
                (Unless(..), false) => Node::Until(left, right, false),
                (Unless(..), true) => Node::Release(left, right, true),
                (And(..), false) | (Or(..), true) => Node::And(left, right),
                _ => Node::Or(left, right),
            }
        }
    };
    nodes.push(node);
    nodes.len() - 1
}

#[derive(Clone, Default, PartialEq, Eq, Hash)]
struct Continuation {
    next: BTreeSet<usize>,
    postponed: Vec<usize>,
    deferred_tests: Vec<usize>,
}

fn expand<P>(
    nodes: &[Node<'_, P>],
    obligations: &BTreeSet<usize>,
    evaluate: impl Fn(&P) -> Result<Option<bool>, String>,
    limit: usize,
) -> Result<Vec<Continuation>, String> {
    let mut branches = vec![(obligations.clone(), Continuation::default())];
    let mut results = Vec::new();
    let mut splits = 0;
    'branch: while let Some((mut now, mut later)) = branches.pop() {
        // Parents have larger indices than their children. Process each
        // obligation only once, even when multiple parents require it.
        while let Some(id) = now.pop_last() {
            match nodes[id] {
                Node::Constant(true) => {}
                Node::Constant(false) => continue 'branch,
                Node::Test(test, expected) => match evaluate(test)? {
                    Some(actual) if actual != expected => continue 'branch,
                    Some(_) => {}
                    None => later.deferred_tests.push(id),
                },
                Node::Next(child) => {
                    later.next.insert(child);
                }
                Node::And(a, b) => now.extend([a, b]),
                Node::Or(a, b) => {
                    let mut other = now.clone();
                    other.insert(b);
                    branches.push((other, later.clone()));
                    now.insert(a);
                    splits += 1;
                }
                Node::Until(a, b, strong) => {
                    // b now, or a now with the same obligation tomorrow.
                    let mut deferred = later.clone();
                    deferred.next.insert(id);
                    if strong {
                        deferred.postponed.push(id);
                    }
                    let mut waiting = now.clone();
                    waiting.insert(a);
                    branches.push((waiting, deferred));
                    now.insert(b);
                    splits += 1;
                }
                Node::Release(a, b, strong) => {
                    // b now, and either a now or release again tomorrow.
                    now.insert(b);
                    let mut deferred = later.clone();
                    deferred.next.insert(id);
                    if strong {
                        deferred.postponed.push(id);
                    }
                    branches.push((now.clone(), deferred));
                    now.insert(a);
                    splits += 1;
                }
            }
            if splits > limit {
                return Err("inconclusive: temporal branching exceeded --max-states".into());
            }
        }
        results.push(later);
    }
    Ok(results)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn check<'a>(
    model: &Model,
    graph: &Graph,
    state_for: impl Fn(usize) -> &'a [i32],
    params: &[i32],
    formula: &Temporal,
    label: &str,
    enabled: &[HashSet<usize>],
    weak: &[usize],
    strong: &[usize],
    limit: usize,
) -> Result<(), String> {
    let stutter = model.actions.len();
    let evaluate = |state, test: &BoolExpr| {
        test.eval(state_for(state), None, params)
            .ok_or_else(|| "arithmetic overflow in temporal predicate".to_string())
    };
    let successors = |state: usize, tests: &[(&BoolExpr, bool)]| {
        let mut edges = Vec::new();
        'edge: for &(action, to) in graph.edges[state].iter().chain([(stutter, state)].iter()) {
            for &(test, expected) in tests {
                let actual = test
                    .eval(state_for(state), Some(state_for(to)), params)
                    .ok_or_else(|| format!("arithmetic overflow in temporal step of '{label}'"))?;
                if actual != expected {
                    continue 'edge;
                }
            }
            edges.push((action, to));
        }
        Ok(edges)
    };
    if let Some(path) = counterexample(
        formula,
        label,
        &[0],
        enabled,
        weak,
        strong,
        stutter,
        limit,
        evaluate,
        successors,
    )? {
        let states = path
            .states
            .iter()
            .map(|&s| graph.states[s].clone())
            .collect();
        let product = Graph {
            states,
            edges: Vec::new(),
        };
        let trace = format_lasso_trace(
            model,
            &product,
            &path.parents,
            &HashMap::new(),
            path.anchor,
            &path.steps,
        );
        return Err(format!(
            "claim '{label}' violated by a fair cycle (lasso)\n{trace}"
        ));
    }
    Ok(())
}

pub(crate) struct Lasso<'a> {
    required: Vec<Vec<(&'a BoolExpr, bool)>>,
    states: Vec<usize>,
    parents: Vec<Option<(usize, usize)>>,
    anchor: usize,
    steps: Vec<(usize, usize)>,
}

#[derive(Clone)]
pub(crate) struct Visit<'a> {
    pub state: usize,
    pub action: usize,
    pub tests: &'a [(&'a BoolExpr, bool)],
}

impl Lasso<'_> {
    // Keep the tests selected by the temporal obligations. Two edges
    // between the same abstract states can disagree about a step test.
    pub(crate) fn walk(&self) -> (Vec<Visit<'_>>, usize) {
        let mut path = Vec::new();
        let mut at = self.anchor;
        let visit = |from: usize, action| Visit {
            state: self.states[from],
            action,
            tests: &self.required[from],
        };
        while let Some((from, action)) = self.parents[at] {
            path.push(visit(from, action));
            at = from;
        }
        path.reverse();
        let start = path.len();
        at = self.anchor;
        for &(action, to) in &self.steps {
            path.push(visit(at, action));
            at = to;
        }
        (path, start)
    }
}

// The concrete and symbolic searches share the same temporal obligations
// and fairness conditions. Each successor must satisfy all tests on one step.
#[allow(clippy::too_many_arguments)]
pub(crate) fn counterexample<'a>(
    formula: &'a Temporal,
    label: &str,
    starts: &[usize],
    enabled: &[HashSet<usize>],
    weak: &[usize],
    strong: &[usize],
    last_action: usize,
    limit: usize,
    evaluate: impl Fn(usize, &BoolExpr) -> Result<bool, String>,
    successors: impl Fn(usize, &[(&BoolExpr, bool)]) -> Result<Vec<(usize, usize)>, String>,
) -> Result<Option<Lasso<'a>>, String> {
    let mut nodes = Vec::new();
    let root = compile(formula, true, &mut nodes);
    // Each strong obligation must stop being postponed infinitely often. Encode that
    // acceptance condition as weak fairness for an action with no edges:
    // a fair cycle must visit a state where this action is disabled.
    let mut fairness = weak.to_vec();
    for (id, node) in nodes.iter().enumerate() {
        if matches!(node, Node::Until(_, _, true) | Node::Release(_, _, true)) {
            fairness.push(last_action + 1 + id);
        }
    }

    let mut product = Graph {
        states: Vec::new(),
        edges: Vec::new(),
    };
    let mut parents = Vec::new();
    let mut product_enabled = Vec::new();
    let mut required = Vec::new();
    let mut ids = HashMap::new();
    let mut states = Vec::new();
    let mut pending: VecDeque<_> = starts
        .iter()
        .map(|&id| (id, BTreeSet::from([root]), None))
        .collect();
    while let Some((state, obligations, parent)) = pending.pop_front() {
        let options = expand(
            &nodes,
            &obligations,
            |test| match test {
                TemporalTest::Step(_) => Ok(None),
                TemporalTest::State(test) => evaluate(state, test).map(Some),
            },
            limit,
        )
        .map_err(|error| format!("{error} while checking '{label}'"))?;
        for option in options {
            let entry = ids.entry((state, option));
            let id = match entry {
                Entry::Occupied(known) => *known.get(),
                Entry::Vacant(new) => {
                    let id = product.states.len();
                    if id >= limit {
                        return Err(format!("inconclusive: '{label}' exceeds {limit} temporal states; raise --max-states"));
                    }
                    let future = &new.key().1;
                    let mut actions = enabled[state].clone();
                    actions.extend(future.postponed.iter().map(|id| last_action + 1 + id));
                    product_enabled.push(actions);
                    states.push(state);
                    product.states.push(Vec::new());
                    product.edges.push(Vec::new());
                    parents.push(parent);

                    let tests: Vec<_> = future
                        .deferred_tests
                        .iter()
                        .map(|&id| {
                            let Node::Test(TemporalTest::Step(test), expected) = nodes[id] else {
                                unreachable!()
                            };
                            (test, expected)
                        })
                        .collect();
                    for (action, to) in successors(state, &tests)? {
                        pending.push_back((to, future.next.clone(), Some((id, action))));
                    }
                    required.push(tests);
                    new.insert(id);
                    id
                }
            };
            if let Some((from, action)) = parent {
                product.edges[from].push((action, id));
            }
        }
    }

    let all = (0..product.states.len()).collect();
    if let Some((anchor, steps)) =
        find_fair_cycle(&product, all, &product_enabled, &fairness, strong, |_| true)
    {
        return Ok(Some(Lasso {
            required,
            states,
            parents,
            anchor,
            steps,
        }));
    }
    Ok(None)
}
