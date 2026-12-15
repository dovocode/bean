//! Predicate abstraction for nested temporal claims. Keep every possible
//! initial observation and every possible step between observations. Runs
//! may gain spurious steps, so only absence of a fair counterexample proves
//! the claim. Keeping each fair guard makes concrete fairness survive projection.
use super::*;
use crate::liveness::temporal::Visit;
use crate::model::{Fairness, Temporal, TemporalTest};
use std::collections::{HashMap, HashSet};

#[derive(Default)]
struct Tests<'a> {
    state: Vec<&'a BoolExpr>,
    step: Vec<&'a BoolExpr>,
}

impl<'a> Tests<'a> {
    // Keep alternatives such as "phase is 0 or phase is 1" separate
    // even when a formula observes only changes between two steps.
    fn alternatives(&mut self, expr: &'a BoolExpr) {
        if let BoolExpr::Or(a, b) = expr {
            self.alternatives(a);
            self.alternatives(b);
        } else if !self.state.contains(&expr) {
            self.state.push(expr);
        }
    }

    // The abstract graph and its concrete replay must agree on every
    // observed test and on which fair actions are enabled at each visit.
    fn predicates(&self, enc: &mut Encoder<'_>, state: &[usize]) -> Result<Vec<Formula>, String> {
        let mut predicates = Vec::new();
        for test in &self.state {
            predicates.push(enc.encode_bool(test, state, None)?);
        }
        for action in &enc.model.actions {
            if action.fairness != Fairness::None {
                predicates.push(progress::guard(enc, action, state)?);
            }
        }
        Ok(predicates)
    }

    fn collect(&mut self, f: &'a Temporal) {
        use Temporal::*;
        match f {
            Atom(test) => {
                let (tests, expr) = match test {
                    TemporalTest::State(x) => (&mut self.state, x),
                    TemporalTest::Step(x) => (&mut self.step, x),
                };
                if !tests.contains(&expr) {
                    tests.push(expr);
                }
            }
            Next(a) | Always(a) | Eventually(a) | Not(a) => self.collect(a),
            And(a, b) | Or(a, b) | Implies(a, b) | Until(a, b) | Unless(a, b) => {
                self.collect(a);
                self.collect(b);
            }
        }
    }
}

fn restrict(tests: &[Formula], values: &[bool]) -> Formula {
    Formula::and(
        tests
            .iter()
            .zip(values)
            .map(|(test, &holds)| {
                if holds {
                    test.clone()
                } else {
                    Formula::not(test.clone())
                }
            })
            .collect(),
    )
}

// Split only feasible prefixes. Never drop a branch on a solver timeout.
fn observations(
    vars: usize,
    region: Formula,
    tests: &[Formula],
    limit: usize,
) -> Result<Vec<Vec<bool>>, String> {
    let mut pending = vec![vec![]];
    let mut found = vec![];
    while let Some(mut bits) = pending.pop() {
        if progress::impossible(vars, &[&region, &restrict(tests, &bits)])? {
            continue;
        }
        if bits.len() == tests.len() {
            if found.len() >= limit {
                return Err(
                    "inconclusive: too many predicate observations. Raise --max-states".into(),
                );
            }
            found.push(bits);
        } else {
            bits.push(false);
            pending.push(bits.clone());
            *bits.last_mut().unwrap() = true;
            pending.push(bits);
        }
    }
    Ok(found)
}

struct Edge {
    action: usize,
    to: usize,
    tests: Vec<bool>,
}

pub(super) fn prove(
    model: &Model,
    formula: &Temporal,
    label: &str,
    limit: usize,
    max_k: usize,
    replay_depth: usize,
) -> Result<Verdict<String>, String> {
    let mut tests = Tests::default();
    tests.collect(formula);
    for claim in &model.claims {
        if let ClaimKind::Invariant(expr @ BoolExpr::Or(..)) = &claim.kind {
            tests.alternatives(expr);
        }
    }
    if let Some(proof) = check(model, formula, label, limit, &tests, replay_depth)? {
        return Ok(proof);
    }
    // Distinguish the initial value of each observed counter. A clock
    // toggling between 0 and 1 can then exclude unreachable values like 2
    // without assuming that its owner supplied a range invariant.
    let initial_tests: Vec<_> = observed::fields(tests.state.iter().copied())
        .into_iter()
        .map(|i| BoolExpr::Compare {
            left: IntExpr::Field(i),
            op: Comparison::Eq,
            right: model.fields[i].initial.clone(),
        })
        .collect();
    // Keep the smaller graph if it already proves the claim within budget.
    let mut previous = tests.state.len();
    let mut retry = |tests: &Tests<'_>| {
        if tests.state.len() == previous {
            return Ok(None);
        }
        previous = tests.state.len();
        check(model, formula, label, limit, tests, replay_depth)
    };
    for test in &initial_tests {
        tests.alternatives(test);
    }
    if let Some(proof) = retry(&tests)? {
        return Ok(proof);
    }
    let copied = copied_tests(model, &tests);
    for test in &copied {
        tests.alternatives(test);
    }
    if let Some(proof) = retry(&tests)? {
        return Ok(proof);
    }
    // A counter can have infinitely many predecessors. Bound the number
    // of refinement rounds, never the number of steps in a successful proof.
    let mut refined: Vec<_> = tests.state.iter().map(|t| (*t).clone()).collect();
    let mut start = 0;
    for _ in 0..max_k {
        let end = refined.len();
        for i in start..end {
            let BoolExpr::Compare {
                left: IntExpr::Field(dst),
                op,
                right: IntExpr::Literal(value),
            } = refined[i]
            else {
                continue;
            };
            let updates = model
                .actions
                .iter()
                .flat_map(|a| &a.updates)
                .filter(|u| u.field == dst);
            // Follow source clocks reached through an assignment. Pure
            // counters without resets are better handled by ranking.
            if start == 0 && !updates.clone().any(|u| u.kind == UpdateKind::Set) {
                continue;
            }
            let mut add = |test| {
                if !refined.contains(&test) {
                    refined.push(test);
                }
            };
            for update in updates {
                match (update.kind, &update.value) {
                    (UpdateKind::Set, expr) => predecessors(expr, op, value, &mut add),
                    (kind, IntExpr::Literal(n)) => {
                        let before = if kind == UpdateKind::Increase {
                            value.checked_sub(*n)
                        } else {
                            value.checked_add(*n)
                        };
                        if let Some(v) = before {
                            predecessors(&IntExpr::Field(dst), op, v, &mut add);
                        }
                    }
                    _ => {}
                }
            }
        }
        if refined.len() == end {
            break;
        }
        start = end;
        let round = Tests {
            state: refined.iter().collect(),
            step: tests.step.clone(),
        };
        if let Some(proof) = retry(&round)? {
            return Ok(proof);
        }
    }
    Err("inconclusive: a fair cycle is possible in the predicate abstraction. Strengthen the invariants or use finite-state 'bean check' for a concrete trace".into())
}

// If ready becomes delay + 1, observing delay == 2 distinguishes
// transitions to ready == 3. These tests only partition the state space.
// The original transition relation still decides which edges exist.
fn predecessors(expr: &IntExpr, op: Comparison, value: i32, add: &mut impl FnMut(BoolExpr)) {
    use IntExpr::*;
    match expr {
        Field(_) => add(BoolExpr::Compare {
            left: expr.clone(),
            op,
            right: Literal(value),
        }),
        If {
            cond,
            then_expr,
            else_expr,
        } => {
            add(*cond.clone());
            predecessors(then_expr, op, value, add);
            predecessors(else_expr, op, value, add);
        }
        Add(a, b) | Sub(a, b) => {
            let (field, threshold) = match (&**a, &**b) {
                (x, Literal(n)) if matches!(expr, Sub(..)) => (x, value.checked_add(*n)),
                (x, Literal(n)) | (Literal(n), x) if matches!(expr, Add(..)) => {
                    (x, value.checked_sub(*n))
                }
                _ => return,
            };
            if let Some(v) = threshold {
                predecessors(field, op, v, add);
            }
        }
        _ => {}
    }
}

// A test on a copied field can be predicted from its source. Follow
// assignments backwards, keeping the same comparison at each stage. The
// set is finite even if two fields copy each other.
fn copied_tests(model: &Model, tests: &Tests<'_>) -> Vec<BoolExpr> {
    let mut discovered = Vec::new();
    for &test in &tests.state {
        let BoolExpr::Compare {
            left: IntExpr::Field(dst),
            op,
            right,
        } = test
        else {
            continue;
        };
        if !matches!(right, IntExpr::Literal(_) | IntExpr::Param(_)) {
            continue;
        }
        let mut pending = vec![*dst];
        let mut seen = HashSet::from([*dst]);
        while let Some(field) = pending.pop() {
            for update in model.actions.iter().flat_map(|action| &action.updates) {
                let IntExpr::Field(source) = update.value else {
                    continue;
                };
                if update.kind == UpdateKind::Set && update.field == field && seen.insert(source) {
                    pending.push(source);
                    discovered.push(BoolExpr::Compare {
                        left: IntExpr::Field(source),
                        op: *op,
                        right: right.clone(),
                    });
                }
            }
        }
    }
    discovered
}

fn check(
    model: &Model,
    formula: &Temporal,
    label: &str,
    limit: usize,
    tests: &Tests<'_>,
    replay_depth: usize,
) -> Result<Option<Verdict<String>>, String> {
    let mut enc = Encoder::new(model);
    let now = enc.alloc_state();
    let next = enc.alloc_state();
    let mut weak = vec![];
    let mut strong = vec![];
    let mut fair = vec![];
    let mut actions = vec![];
    for (id, action) in model.actions.iter().enumerate() {
        actions.push(enc.encode_action(action, &now, &next, None, 0)?);
        match action.fairness {
            Fairness::Weak => weak.push(id),
            Fairness::Strong => strong.push(id),
            Fairness::None => continue,
        }
        fair.push(id);
    }
    // A stutter preserves all fields, including fields omitted from the abstraction.
    actions.push(Formula::and(
        now.iter()
            .zip(&next)
            .map(|(&x, &y)| eq_lin(&LinExpr::var(x), &LinExpr::var(y)))
            .collect(),
    ));
    let current = tests.predicates(&mut enc, &now)?;
    let mut after = tests.predicates(&mut enc, &next)?;
    for test in &tests.step {
        after.push(enc.encode_bool(test, &now, Some(&next))?);
    }
    let initial = enc.encode_init(&now)?;
    let invariant = Formula::and(vec![
        enc.encode_param_assumptions()?,
        enc.encode_invariants(&now)?,
        enc.encode_invariants(&next)?,
    ]);
    let base = enc.finalize(invariant);
    let mut states = observations(
        enc.next_var,
        Formula::and(vec![base.clone(), initial]),
        &current,
        limit,
    )?;
    if states.is_empty() {
        return Err("inconclusive: no initial predicate state".into());
    }
    let starts: Vec<_> = (0..states.len()).collect();
    let mut ids: HashMap<_, _> = states.iter().cloned().zip(0..).collect();
    let mut enabled = Vec::new();
    let mut edges = Vec::new();
    let mut remaining = limit.saturating_mul(64);
    while edges.len() < states.len() {
        let bits = &states[edges.len()];
        let region = restrict(&current, bits);
        let guards = &bits[tests.state.len()..];
        enabled.push(
            fair.iter()
                .zip(guards)
                .filter_map(|(&id, &on)| on.then_some(id))
                .collect::<HashSet<_>>(),
        );
        let mut outgoing = Vec::new();
        for (action, relation) in actions.iter().enumerate() {
            let step = Formula::and(vec![base.clone(), region.clone(), relation.clone()]);
            for mut outcome in observations(enc.next_var, step, &after, remaining)? {
                remaining -= 1;
                let tests = outcome.split_off(current.len());
                let to = *ids.entry(outcome.clone()).or_insert_with(|| {
                    states.push(outcome);
                    states.len() - 1
                });
                if states.len() > limit {
                    return Err("inconclusive: predicate search exceeds --max-states".into());
                }
                outgoing.push(Edge { action, to, tests });
            }
        }
        edges.push(outgoing);
    }
    let evaluate = |state: usize, expr: &BoolExpr| {
        let i = tests.state.iter().position(|&x| x == expr).unwrap();
        Ok(states[state][i])
    };
    let successors = |state: usize, conditions: &[(&BoolExpr, bool)]| {
        let required: Vec<_> = conditions
            .iter()
            .map(|&(expr, value)| (tests.step.iter().position(|&x| x == expr).unwrap(), value))
            .collect();
        Ok(edges[state]
            .iter()
            .filter(|edge| required.iter().all(|&(i, value)| edge.tests[i] == value))
            .map(|edge| (edge.action, edge.to))
            .collect())
    };
    let mut progress = Vec::new();
    let mut tried = HashSet::new();
    while let Some(path) = crate::liveness::temporal::counterexample(
        formula,
        label,
        &starts,
        &enabled,
        &weak,
        &strong,
        model.actions.len() + progress.len(),
        limit,
        evaluate,
        successors,
    )? {
        let (mut visits, start) = path.walk();
        if visits.len() <= replay_depth {
            if let Some(trace) = replay(model, &visits, start, &states, tests)? {
                return Ok(Some(Verdict::Disproved(trace)));
            }
            // An assignment in the loop can overwrite an initial value.
            // Try the first pass as a prefix and verify the next pass forever.
            let second = visits.len();
            if second - start <= replay_depth - second {
                visits.extend_from_within(start..);
                if let Some(trace) = replay(model, &visits, second, &states, tests)? {
                    return Ok(Some(Verdict::Disproved(trace)));
                }
            }
        }

        // Try each constant observation at most once in each direction.
        // A failed replay alone cannot justify excluding any behavior.
        let cycle = &visits[start..];
        let excluded = tests.state.iter().enumerate().find_map(|(i, test)| {
            let value = states[cycle[0].state][i];
            if cycle.iter().any(|v| states[v.state][i] != value) || !tried.insert((i, value)) {
                return None;
            }
            progress::rule_out_constant(model, test, value).map(|proof| (i, value, proof))
        });
        let Some((i, value, proof)) = excluded else {
            return Ok(None);
        };
        // Like an LTL acceptance condition, a weakly fair action with no
        // edges forces the loop to visit a state where it is disabled.
        progress.push(proof);
        let id = model.actions.len() + progress.len();
        weak.push(id);
        for (bits, actions) in states.iter().zip(&mut enabled) {
            if bits[i] == value {
                actions.insert(id);
            }
        }
    }
    progress.push(format!(
        "no violating fair cycle across {} predicate states",
        states.len()
    ));
    Ok(Some(Verdict::Proved(progress.join("\n    "))))
}

// A path in the abstract graph can combine incompatible choices. Require
// one parameter assignment and one execution starting at the real initial
// state, then prove that every repetition follows the same product cycle.
fn replay(
    model: &Model,
    visits: &[Visit<'_>],
    start: usize,
    observations: &[Vec<bool>],
    tests: &Tests<'_>,
) -> Result<Option<String>, String> {
    let conditions = |enc: &mut Encoder<'_>, steps: &[Visit<'_>], states: &[Vec<usize>]| {
        let mut required = Vec::new();
        for (visit, pair) in steps.iter().zip(states.windows(2)) {
            let predicates = tests.predicates(enc, &pair[0])?;
            required.push(restrict(&predicates, &observations[visit.state]));
            for &(test, expected) in visit.tests {
                let holds = enc.encode_bool(test, &pair[0], Some(&pair[1]))?;
                required.push(if expected { holds } else { Formula::not(holds) });
            }
        }
        Ok::<_, String>(Formula::and(required))
    };
    let mut enc = Encoder::new(model);
    let states: Vec<_> = (0..=visits.len()).map(|_| enc.alloc_state()).collect();
    let mut parts = vec![
        enc.encode_param_assumptions()?,
        enc.encode_init(&states[0])?,
        conditions(&mut enc, visits, &states)?,
    ];
    let mut actions = Vec::new();
    for (visit, pair) in visits.iter().zip(states.windows(2)) {
        let choice = enc.fresh_var();
        actions.push(choice);
        parts.push(eq_lin(
            &LinExpr::var(choice),
            &LinExpr::constant(BigInt::from_i128(visit.action as i128)),
        ));
        parts.push(enc.selected_step(visit.action, &pair[0], &pair[1])?);
    }
    let query = enc.finalize(Formula::and(parts));
    let SolveResult::Sat(values) = solve(enc.next_var, &query, MAX_BB_NODES) else {
        return Ok(None);
    };
    let cycle = &visits[start..];
    let changes = progress::check_repetition(
        model,
        &states[start..],
        &actions[start..],
        &values,
        |enc, shifted, _| conditions(enc, cycle, shifted),
    )?;
    let explanation = match changes {
        Some(delta) if delta.is_empty() => String::new(),
        Some(delta) => format!("\n  change per repetition: {delta}"),
        None => {
            let Some(bounds) =
                inductive_loop(model, cycle, &states[start..], &values, |enc, pass| {
                    conditions(enc, cycle, pass)
                })?
            else {
                return Ok(None);
            };
            format!("\n  on every repetition: {bounds}")
        }
    };
    let trace = format_concrete_trace(model, &enc.param_vars, &states, &actions, &values);
    Ok(Some(format!(
        "disproved by a repeating fair run\n{trace}\n  repeat steps {} through {} forever{explanation}",
        start + 1,
        visits.len()
    )))
}

// A doubling counter has no fixed delta. Use the first pass to propose
// one-sided bounds, then check a whole pass from every such starting state.
fn inductive_loop(
    model: &Model,
    cycle: &[Visit<'_>],
    sample: &[Vec<usize>],
    values: &[BigInt],
    conditions: impl FnOnce(&mut Encoder<'_>, &[Vec<usize>]) -> Result<Formula, String>,
) -> Result<Option<String>, String> {
    use std::cmp::Ordering;

    let mut enc = Encoder::new(model);
    let pass: Vec<_> = (0..=cycle.len()).map(|_| enc.alloc_state()).collect();
    let mut assumptions = Vec::new();
    let mut required = Vec::new();
    let mut changes = Vec::new();
    for &p in &enc.param_vars {
        assumptions.push(eq_lin(
            &LinExpr::var(p),
            &LinExpr::constant(values[p].clone()),
        ));
    }
    for (i, field) in model.fields.iter().enumerate() {
        let initial = &values[sample[0][i]];
        let bound = LinExpr::constant(initial.clone());
        let start = LinExpr::var(pass[0][i]);
        let end = LinExpr::var(pass[cycle.len()][i]);
        match values[sample[cycle.len()][i]].cmp(initial) {
            Ordering::Equal => {
                assumptions.push(eq_lin(&start, &bound));
                required.push(eq_lin(&end, &start));
            }
            Ordering::Greater if field.ty == FieldType::Int => {
                assumptions.push(bound.sub(&start).le_zero());
                required.push(start.sub(&end).lt_zero());
                changes.push(format!("{} increases", field.name));
            }
            Ordering::Less if field.ty == FieldType::Int => {
                assumptions.push(start.sub(&bound).le_zero());
                required.push(end.sub(&start).lt_zero());
                changes.push(format!("{} decreases", field.name));
            }
            _ => return Ok(None),
        }
    }
    if changes.is_empty() {
        return Ok(None);
    }
    for (visit, pair) in cycle.iter().zip(pass.windows(2)) {
        // Updates define the next state for every input. Guards must be
        // proved separately or a disabled action could hide a failure.
        if let Some(action) = model.actions.get(visit.action) {
            assumptions.push(enc.encode_updates(action, &pair[0], &pair[1])?);
            required.push(progress::guard(&mut enc, action, &pair[0])?);
        } else {
            assumptions.push(enc.selected_step(visit.action, &pair[0], &pair[1])?);
        }
    }
    required.push(conditions(&mut enc, &pass)?);
    assumptions.push(Formula::not(Formula::and(required)));
    let violation = enc.finalize(Formula::and(assumptions));
    Ok(matches!(
        solve(enc.next_var, &violation, MAX_BB_NODES),
        SolveResult::Unsat
    )
    .then(|| changes.join(", ")))
}
