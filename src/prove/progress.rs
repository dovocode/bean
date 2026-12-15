//! Rule out an infinite fair run that avoids a target. Every component of a
//! lexicographic rank is bounded below. On an infinite avoiding run the first
//! component eventually stops changing, then the second, and so on. Fairness
//! must rule out the remaining equal-rank steps, including indefinite stuttering.
mod witness;
use super::*;
use crate::model::{Fairness, Temporal, TemporalTest};
pub(super) use witness::check_repetition;

struct Goal<'a> {
    target: &'a BoolExpr,
    before: Option<&'a BoolExpr>,
    trigger: Option<&'a BoolExpr>,
    permanent: bool,
    from_start: bool,
}

impl<'a> Goal<'a> {
    fn recurrence(target: &'a BoolExpr) -> Self {
        Self {
            target,
            before: None,
            trigger: None,
            permanent: false,
            from_start: false,
        }
    }

    fn from(claim: &'a Claim) -> Option<Self> {
        use ClaimKind::*;
        let (target, before, trigger, permanent) = match &claim.kind {
            Eventually { target, before } => (target, before.as_ref(), None, false),
            AlwaysEventually(target) => (target, None, None, false),
            EventuallyAlways(target) => (target, None, None, true),
            LeadsTo { trigger, target } => (target, None, Some(trigger), false),
            LeadsToAlways { trigger, target } => (target, None, Some(trigger), true),
            EveryRun(formula) => {
                let atom = |t: &'a Temporal| match t {
                    Temporal::Atom(TemporalTest::State(test)) => Some(test),
                    _ => None,
                };
                match formula {
                    Temporal::Eventually(child) => match &**child {
                        Temporal::Always(f) => (atom(f.as_ref())?, None, None, true),
                        f => (atom(f)?, None, None, false),
                    },
                    Temporal::Always(child) => match &**child {
                        Temporal::Eventually(f) => (atom(f.as_ref())?, None, None, false),
                        Temporal::Implies(trigger, response) => {
                            let Temporal::Eventually(f) = &**response else {
                                return None;
                            };
                            (
                                atom(f.as_ref())?,
                                None,
                                Some(atom(trigger.as_ref())?),
                                false,
                            )
                        }
                        _ => return None,
                    },
                    Temporal::Until(before, end) => (
                        atom(end.as_ref())?,
                        Some(atom(before.as_ref())?),
                        None,
                        false,
                    ),
                    _ => return None,
                }
            }
            _ => unreachable!("only progress claims reach this prover"),
        };
        Some(Self {
            target,
            before,
            trigger,
            permanent,
            from_start: matches!(
                claim.kind,
                ClaimKind::Eventually { .. }
                    | ClaimKind::EventuallyAlways(_)
                    | ClaimKind::EveryRun(Temporal::Eventually(_) | Temporal::Until(..))
            ),
        })
    }
}

pub(super) fn impossible(vars: usize, parts: &[&Formula]) -> Result<bool, String> {
    let query = Formula::and(parts.iter().map(|f| (*f).clone()).collect());
    match solve(vars, &query, MAX_BB_NODES) {
        SolveResult::Unsat => Ok(true),
        SolveResult::Sat(_) => Ok(false),
        SolveResult::Unknown => {
            Err("inconclusive: solver budget exhausted checking progress".into())
        }
    }
}

pub(super) fn guard(
    enc: &mut Encoder<'_>,
    action: &Action,
    state: &[usize],
) -> Result<Formula, String> {
    action
        .guards
        .iter()
        .map(|g| enc.encode_bool(g, state, None))
        .collect::<Result<Vec<_>, _>>()
        .map(Formula::and)
}

pub(super) fn prove(
    model: &Model,
    claim: &Claim,
    limit: usize,
    max_k: usize,
) -> Result<Verdict<String>, String> {
    let mut goal = Goal::from(claim);
    let combined;
    if let (None, ClaimKind::EveryRun(formula)) = (&goal, &claim.kind) {
        combined = recurring_event(formula);
        match &combined {
            Some(TemporalTest::State(target)) => {
                goal = Some(Goal {
                    from_start: matches!(formula, Temporal::Eventually(_)),
                    ..Goal::recurrence(target)
                });
            }
            Some(TemporalTest::Step(event)) => {
                if let Some(trace) = witness::initial_stutter(model, event)? {
                    return Ok(Verdict::Disproved(trace));
                }
                if let Some(proof) = fair_response(model, Response::Event(event))? {
                    return Ok(Verdict::Proved(proof));
                }
                // A test that reads only the next state holds infinitely often
                // exactly when its state predicate does. Require recurrence
                // even for "eventually": the initial state has no incoming step.
                if event.to_next() == *event {
                    if let Ok(proof) = rank(model, &Goal::recurrence(event), event) {
                        return Ok(Verdict::Proved(format!(
                            "{proof}. The next state meets the step condition repeatedly"
                        )));
                    }
                }
            }
            None => {}
        }
    }
    if let Some(goal) = &goal {
        if let Ok(proof) = rank(model, goal, goal.target) {
            return Ok(Verdict::Proved(proof));
        }
        if goal.before.is_none() && !goal.permanent {
            if let Some(proof) = fair_response(model, Response::State(goal.target))? {
                return Ok(Verdict::Proved(proof));
            }
        }
    }
    let result = match &claim.kind {
        ClaimKind::EveryRun(formula) => {
            // State goals already have a dedicated witness search below.
            let replay = if goal.is_none() { max_k } else { 0 };
            temporal::prove(model, formula, &claim.label, limit, max_k, replay)
        }
        _ => temporal::prove(
            model,
            &progress_formula(claim),
            &claim.label,
            limit,
            max_k,
            0,
        ),
    };
    if let (Err(_), Some(goal)) = (&result, goal) {
        if let Some(trace) = counterexample(model, &goal, max_k)? {
            return Ok(Verdict::Disproved(trace));
        }
    }
    result
}

fn counterexample(model: &Model, goal: &Goal<'_>, max_k: usize) -> Result<Option<String>, String> {
    for depth in 0..=max_k {
        if let Some(trace) = witness::find(model, goal, depth, depth == max_k)? {
            return Ok(Some(trace));
        }
    }
    Ok(None)
}

// Population safety claims have already been checked for every group size.
// Leave the size symbolic so the solver can choose a failing population.
pub(crate) fn population_failure(model: &Model, max_k: usize) -> Result<Option<String>, String> {
    let Some(claim) = model.claims.iter().find(|c| c.is_temporal()) else {
        return Ok(None);
    };
    let Some(goal) = Goal::from(claim) else {
        return Ok(None);
    };
    Ok(counterexample(model, &goal, max_k)?
        .map(|trace| format!("claim '{}' {trace}", claim.label)))
}

// A cycle that keeps a predicate fixed is impossible if its opposite
// must recur from every reachable state. Never assume the current claim.
pub(super) fn rule_out_constant(model: &Model, test: &BoolExpr, value: bool) -> Option<String> {
    let opposite;
    let target = if value {
        opposite = BoolExpr::Not(Box::new(test.clone()));
        &opposite
    } else {
        test
    };
    let goal = Goal::recurrence(target);
    rank(model, &goal, test)
        .ok()
        .or_else(|| fair_response(model, Response::State(target)).ok().flatten())
}

fn progress_formula(claim: &Claim) -> Temporal {
    use ClaimKind::*;
    let state = |test: &BoolExpr| Temporal::Atom(TemporalTest::State(test.clone()));
    let always = |f| Temporal::Always(Box::new(f));
    let eventually = |f| Temporal::Eventually(Box::new(f));
    match &claim.kind {
        Eventually {
            target,
            before: None,
        } => eventually(state(target)),
        Eventually {
            target,
            before: Some(before),
        } => Temporal::Until(Box::new(state(before)), Box::new(state(target))),
        AlwaysEventually(target) => always(eventually(state(target))),
        EventuallyAlways(target) => eventually(always(state(target))),
        LeadsTo { trigger, target } | LeadsToAlways { trigger, target } => {
            let response = if matches!(claim.kind, LeadsToAlways { .. }) {
                always(state(target))
            } else {
                state(target)
            };
            always(Temporal::Implies(
                Box::new(state(trigger)),
                Box::new(eventually(response)),
            ))
        }
        _ => unreachable!("only direct progress claims reach this prover"),
    }
}

enum Response<'a> {
    State(&'a BoolExpr),
    Event(&'a BoolExpr),
}

// Only combine tests about the same transition. A nested temporal
// obligation must stay in the temporal checker.
fn recurring_event(formula: &Temporal) -> Option<TemporalTest> {
    use Temporal::*;
    fn event(f: &Temporal, step: &mut bool) -> Option<BoolExpr> {
        let mut arg = |x| event(x, step).map(Box::new);
        Some(match f {
            Atom(TemporalTest::State(x)) => x.clone(),
            Atom(TemporalTest::Step(x)) => {
                *step = true;
                x.clone()
            }
            And(a, b) => BoolExpr::And(arg(a)?, arg(b)?),
            Or(a, b) => BoolExpr::Or(arg(a)?, arg(b)?),
            Implies(a, b) => BoolExpr::Implies(arg(a)?, arg(b)?),
            Not(a) => BoolExpr::Not(arg(a)?),
            _ => return None,
        })
    }
    let body = if let Always(child) = formula {
        child.as_ref()
    } else {
        formula
    };
    let Eventually(child) = body else { return None };
    let mut step = false;
    let test = event(child, &mut step)?;
    Some(if step {
        TemporalTest::Step(test)
    } else {
        TemporalTest::State(test)
    })
}

// If a run avoids the target forever, each guard must eventually hold.
// A guard that becomes false while waiting for the others would invalidate
// this argument, even if each one is true infinitely often on its own.
fn fair_response(model: &Model, target: Response<'_>) -> Result<Option<String>, String> {
    fn conjuncts<'a>(test: &'a BoolExpr, out: &mut Vec<&'a BoolExpr>) {
        if let BoolExpr::And(left, right) = test {
            conjuncts(left, out);
            conjuncts(right, out);
        } else {
            out.push(test);
        }
    }

    'rules: for rule in &model.actions {
        if rule.fairness == Fairness::None || rule.guards.is_empty() {
            continue;
        }
        let mut conditions = Vec::new();
        for guard in &rule.guards {
            conjuncts(guard, &mut conditions);
        }
        let mut enc = Encoder::new(model);
        let now = enc.alloc_state();
        let next = enc.alloc_state();
        let params = enc.encode_param_assumptions()?;
        let invariant = enc.encode_invariants(&now)?;
        let unmet = match target {
            Response::State(test) => Formula::and(vec![
                Formula::not(enc.encode_bool(test, &now, None)?),
                Formula::not(enc.encode_bool(test, &next, None)?),
            ]),
            Response::Event(test) => Formula::not(enc.encode_bool(test, &now, Some(&next))?),
        };
        let mut failures = vec![enc.encode_action(rule, &now, &next, None, 0)?];
        // Strong fairness alone suffices for one recurring condition.
        if rule.fairness == Fairness::Weak || conditions.len() > 1 {
            let mut lost = Vec::new();
            for condition in &conditions {
                lost.push(Formula::and(vec![
                    enc.encode_bool(condition, &now, None)?,
                    Formula::not(enc.encode_bool(condition, &next, None)?),
                ]));
            }
            failures.push(Formula::and(vec![
                enc.encode_step(&now, &next, None)?,
                Formula::or(lost),
            ]));
        }
        let bad = enc.finalize(Formula::and(vec![
            params,
            invariant,
            unmet,
            Formula::or(failures),
        ]));
        if !matches!(solve(enc.next_var, &bad, MAX_BB_NODES), SolveResult::Unsat) {
            continue;
        }

        let mut proofs = Vec::new();
        for condition in conditions {
            let milestone = match target {
                Response::State(test) => {
                    BoolExpr::Or(Box::new(condition.clone()), Box::new(test.clone()))
                }
                Response::Event(_) => condition.clone(),
            };
            let Ok(proof) = rank(model, &Goal::recurrence(&milestone), condition) else {
                continue 'rules;
            };
            proofs.push(proof);
        }
        let name = &rule.name;
        let proof = proofs.join("\n    ");
        return Ok(Some(match target {
            Response::State(_) => format!("{proof} until '{name}' is enabled or the target holds. Fair rule '{name}' reaches the target"),
            Response::Event(_) => format!("{proof} until '{name}' is enabled. Every time '{name}' runs, the required event occurs"),
        }));
    }
    Ok(None)
}

fn rank(model: &Model, goal: &Goal<'_>, distance: &BoolExpr) -> Result<String, String> {
    let mut enc = Encoder::new(model);
    let now = enc.alloc_state();
    let next = enc.alloc_state();
    let params = enc.encode_param_assumptions()?;
    let invariant = enc.encode_invariants(&now)?;
    // Ranks compare two evaluations of a single-state predicate. For a
    // next-only test, read the fields at each respective arrival.
    let target = enc.encode_bool(goal.target, &now, Some(&now))?;
    let missing = Formula::not(target.clone());
    let still_missing = Formula::not(enc.encode_bool(goal.target, &next, Some(&next))?);
    let mut actions = Vec::new();
    for action in &model.actions {
        actions.push((
            action,
            enc.encode_action(action, &now, &next, None, 0)?,
            guard(&mut enc, action, &now)?,
            guard(&mut enc, action, &next)?,
        ));
    }
    let step = Formula::or(actions.iter().map(|(_, f, _, _)| f.clone()).collect());
    let region = goal.before.or(goal.trigger);
    let mut inside = Formula::True;
    let mut outside_next = Formula::False;
    if let Some(condition) = region {
        inside = enc.encode_bool(condition, &now, None)?;
        outside_next = Formula::not(enc.encode_bool(condition, &next, None)?);
    }
    let init = enc.encode_init(&now)?;
    let mut ranks = Vec::new();
    for (i, field) in model.fields.iter().enumerate() {
        if field.ty == FieldType::Int {
            ranks.push((
                field.name.clone(),
                LinExpr::var(now[i]),
                LinExpr::var(next[i]),
            ));
        }
    }
    // A counter may increase without bound across parameter assignments
    // while its distance from the requested value decreases in each run.
    if let BoolExpr::Compare { left, right, .. } = distance {
        let cur = enc
            .encode_int(left, &now, Some(&now))?
            .sub(&enc.encode_int(right, &now, Some(&now))?);
        let post = enc
            .encode_int(left, &next, Some(&next))?
            .sub(&enc.encode_int(right, &next, Some(&next))?);
        let label = |e: &IntExpr, side: &str| match e {
            IntExpr::Literal(n) => n.to_string(),
            IntExpr::Field(i) | IntExpr::NextField(i) => model.fields[*i].name.clone(),
            IntExpr::Param(i) => model.params[*i].name.clone(),
            _ => format!("{side} side of target"),
        };
        let left = label(left, "left");
        let right = label(right, "right");
        ranks.push((format!("{left} - {right}"), cur.clone(), post.clone()));
        ranks.push((format!("{right} - {left}"), cur.neg(), post.neg()));
    }
    let base = enc.finalize(Formula::and(vec![params, invariant]));
    let vars = enc.next_var;
    if goal.permanent && !impossible(vars, &[&base, &target, &step, &still_missing])? {
        return Err(
            "inconclusive: a rule can leave the target. Prove a stronger invariant for persistence"
                .into(),
        );
    }
    if goal.from_start && impossible(vars, &[&base, &init, &missing])? {
        return Ok("the target holds initially".into());
    }
    if goal.before.is_some()
        && !impossible(
            vars,
            &[&base, &init, &missing, &Formula::not(inside.clone())],
        )?
    {
        return Err("the required condition before the target can fail initially".into());
    }
    if region.is_some()
        && !impossible(
            vars,
            &[
                &base,
                &inside,
                &missing,
                &step,
                &still_missing,
                &outside_next,
            ],
        )?
    {
        if goal.before.is_some() {
            return Err(
                "inconclusive: a step may break the required condition before reaching the target"
                    .into(),
            );
        }
        // The trigger can go away while the obligation is outstanding.
        // In that case prove progress from every non-target state instead.
        inside = Formula::True;
    }
    let pending = Formula::and(vec![base, inside, missing]);
    if impossible(vars, &[&pending])? {
        return Ok("the invariants already imply the target when required".into());
    }

    let mut flat = Formula::and(vec![pending.clone(), still_missing]);
    let mut measures = vec![];
    loop {
        let mut retry = vec![];
        let before = measures.len();
        for (name, cur, post) in ranks {
            if !impossible(vars, &[&pending, &cur.lt_zero()])? {
                continue;
            }
            if !impossible(vars, &[&flat, &step, &cur.sub(&post).lt_zero()])? {
                // A component may grow only when a previous one decreases.
                retry.push((name, cur, post));
            } else if !impossible(vars, &[&flat, &step, &post.sub(&cur).lt_zero()])? {
                flat = Formula::and(vec![flat, eq_lin(&cur, &post)]);
                measures.push(name);
            }
        }
        if retry.is_empty() || measures.len() == before {
            break;
        }
        ranks = retry;
    }

    let fair_rules = |flat: &Formula| -> Result<Option<Vec<&str>>, String> {
        let mut fair = vec![];
        let mut enabled = vec![];
        for (action, relation, guard, next_guard) in &actions {
            if action.fairness == Fairness::None || !impossible(vars, &[flat, relation])? {
                continue;
            }
            // Weak fairness only helps if a flat step cannot disable the rule.
            if action.fairness == Fairness::Weak
                && !impossible(
                    vars,
                    &[flat, &step, guard, &Formula::not(next_guard.clone())],
                )?
            {
                continue;
            }
            fair.push(action.name.as_str());
            enabled.push(guard.clone());
        }
        Ok(impossible(vars, &[&pending, &Formula::not(Formula::or(enabled))])?.then_some(fair))
    };
    let fair = if let Some(fair) = fair_rules(&flat)? {
        fair
    } else {
        let failed = || {
            "inconclusive: no decreasing rank with enough fair rules to force progress. Check fairness and the 'always' invariants".to_string()
        };
        let fair_step = Formula::or(
            actions
                .iter()
                .filter(|(action, ..)| action.fairness != Fairness::None)
                .map(|(_, f, ..)| f.clone())
                .collect(),
        );
        let (measure, unchanged) =
            weights::synthesize(&enc, &now, &next, &pending, &flat, &step, fair_step)
                .ok_or_else(failed)?;
        measures.push(measure);
        fair_rules(&Formula::and(vec![flat, unchanged]))?.ok_or_else(failed)?
    };
    let rank = if measures.is_empty() {
        "direct progress".to_string()
    } else {
        format!("decreasing rank ({})", measures.join(", "))
    };
    Ok(format!("{rank} under fair rules [{}]", fair.join(", ")))
}
