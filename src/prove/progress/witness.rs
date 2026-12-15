//! Look for a concrete, repeatable failure of a progress rule. No bound on
//! the integer values is needed. Failure to find a loop proves nothing.
use super::*;

// On a constant run, weak and strong fairness both require every fair
// rule to be disabled. The same failed step then repeats forever.
pub(super) fn initial_stutter(model: &Model, event: &BoolExpr) -> Result<Option<String>, String> {
    let mut enc = Encoder::new(model);
    let state = enc.alloc_state();
    let mut path = vec![
        enc.encode_param_assumptions()?,
        enc.encode_init(&state)?,
        Formula::not(enc.encode_bool(event, &state, Some(&state))?),
    ];
    for action in &model.actions {
        if action.fairness != Fairness::None {
            if action.guards.is_empty() {
                return Ok(None);
            }
            path.push(Formula::not(guard(&mut enc, action, &state)?));
        }
    }
    let query = enc.finalize(Formula::and(path));
    let SolveResult::Sat(values) = solve(enc.next_var, &query, MAX_BB_NODES) else {
        return Ok(None);
    };
    let waiting = describe_bigint_state(model, &state, &values);
    let trace = format_concrete_trace(model, &enc.param_vars, &[state], &[], &values);
    Ok(Some(format!(
        "disproved by a repeating fair run\n{trace}\n  step 1: stutter -> {waiting}\n  repeat steps 1 through 1 forever"
    )))
}

pub(super) fn find(
    model: &Model,
    goal: &Goal<'_>,
    depth: usize,
    last_depth: bool,
) -> Result<Option<String>, String> {
    let mut enc = Encoder::new(model);
    let params = enc.encode_param_assumptions()?;
    let states: Vec<_> = (0..=depth).map(|_| enc.alloc_state()).collect();
    let mut path = vec![params, enc.encode_init(&states[0])?];
    let mut actions = Vec::new();
    for pair in states.windows(2) {
        let id = enc.fresh_var();
        path.push(enc.encode_step(&pair[0], &pair[1], Some(id))?);
        actions.push(id);
    }
    let missing: Vec<_> = states
        .iter()
        .map(|s| enc.encode_bool(goal.target, s, None).map(Formula::not))
        .collect::<Result<_, _>>()?;
    let mut response = vec![];
    if let Some(trigger) = goal.trigger {
        for (i, s) in states.iter().enumerate() {
            let mut fired = vec![enc.encode_bool(trigger, s, None)?];
            if !goal.permanent {
                fired.extend_from_slice(&missing[i..]);
            }
            response.push(Formula::and(fired));
        }
        path.push(Formula::or(response));
    }
    if goal.from_start && !goal.permanent {
        path.push(Formula::and(missing.clone()));
    }

    // Repeating the same actions preserves this projection by induction.
    // Other integer fields (for example a clock) may keep changing forever.
    let observed = observed::loop_fields(
        model,
        [Some(goal.target), goal.trigger, goal.before]
            .into_iter()
            .flatten(),
    );
    let mut candidates = vec![];
    let mut loops = vec![];
    for start in 0..=depth {
        // start == depth represents waiting forever at the last state.
        let mut cycle: Vec<_> = observed
            .iter()
            .map(|&i| {
                eq_lin(
                    &LinExpr::var(states[start][i]),
                    &LinExpr::var(states[depth][i]),
                )
            })
            .collect();
        let condition = fair_failure(
            &mut enc,
            goal,
            &states[start..],
            &actions[start..],
            &missing[start..],
        )?;
        if start < depth {
            candidates.push(condition.clone());
        }
        cycle.push(condition);
        loops.push(Formula::and(cycle));
    }
    // A strong until can also fail on a finite prefix, before any loop.
    let early_failure = if let Some(before) = goal.before {
        Formula::not(enc.encode_bool(before, &states[depth], None)?)
    } else {
        Formula::False
    };
    let path = enc.finalize(Formula::and(path));
    let query = Formula::and(vec![
        path.clone(),
        Formula::or(vec![early_failure.clone(), Formula::or(loops.clone())]),
    ]);
    let SolveResult::Sat(values) = solve(enc.next_var, &query, MAX_BB_NODES) else {
        // If a counter keeps growing, the actions may repeat without returning
        // to the same state. A finite path is only a candidate until checked.
        let query = Formula::and(vec![path.clone(), Formula::or(candidates.clone())]);
        if let SolveResult::Sat(values) = solve(enc.next_var, &query, MAX_BB_NODES) {
            for (start, candidate) in candidates.iter().enumerate() {
                if !candidate.eval(&values) {
                    continue;
                }
                if let Some(changes) = check_repetition(
                    model,
                    &states[start..],
                    &actions[start..],
                    &values,
                    |enc, shifted, selected| {
                        let missing = shifted
                            .iter()
                            .map(|s| enc.encode_bool(goal.target, s, None).map(Formula::not))
                            .collect::<Result<Vec<_>, _>>()?;
                        fair_failure(enc, goal, shifted, selected, &missing)
                    },
                )? {
                    let trace =
                        format_concrete_trace(model, &enc.param_vars, &states, &actions, &values);
                    return Ok(Some(format!(
                        "disproved by a repeating fair run\n{trace}\n  repeat steps {} through {depth} forever\n  change per repetition: {changes}",
                        start + 1
                    )));
                }
            }
        }
        // A nonperiodic run can still enter a region with no way back.
        // The prefix carries the trigger and any outstanding obligation.
        if last_depth && cannot_enter_target(model, goal.target)? {
            let stuck = Formula::and(vec![path, missing[depth].clone()]);
            if let SolveResult::Sat(values) = solve(enc.next_var, &stuck, MAX_BB_NODES) {
                let trace =
                    format_concrete_trace(model, &enc.param_vars, &states, &actions, &values);
                return Ok(Some(format!(
                    "disproved: no rule can reach the target once it is false\n{trace}\n  the target stays false under every continuation"
                )));
            }
        }
        return Ok(None);
    };
    let trace = format_concrete_trace(model, &enc.param_vars, &states, &actions, &values);
    if early_failure.eval(&values) {
        return Ok(Some(format!(
            "disproved: condition failed before the target\n{trace}"
        )));
    }
    let start = loops
        .iter()
        .position(|f| f.eval(&values))
        .ok_or("missing loop in progress witness")?;
    let repeat = if start == depth {
        format!("stutter forever at step {depth}")
    } else {
        format!("repeat steps {} through {depth} forever", start + 1)
    };
    let changing: Vec<_> = model
        .fields
        .iter()
        .enumerate()
        .filter(|(i, _)| values[states[start][*i]] != values[states[depth][*i]])
        .map(|(_, f)| f.name.as_str())
        .collect();
    let note = if changing.is_empty() {
        String::new()
    } else {
        format!(
            "\n  {} can change without affecting these steps or the claim",
            changing.join(", ")
        )
    };
    Ok(Some(format!(
        "disproved by a fair cycle\n{trace}\n  {repeat}{note}"
    )))
}

// Established invariants hold on every reachable state. If no enabled
// step can enter the target, even a fair schedule cannot reach it.
// Stuttering also preserves the current value.
fn cannot_enter_target(model: &Model, target: &BoolExpr) -> Result<bool, String> {
    let mut enc = Encoder::new(model);
    let now = enc.alloc_state();
    let next = enc.alloc_state();
    let entry = Formula::and(vec![
        enc.encode_param_assumptions()?,
        enc.encode_invariants(&now)?,
        Formula::not(enc.encode_bool(target, &now, None)?),
        enc.encode_step(&now, &next, None)?,
        enc.encode_bool(target, &next, None)?,
    ]);
    let query = enc.finalize(entry);
    Ok(matches!(
        solve(enc.next_var, &query, MAX_BB_NODES),
        SolveResult::Unsat
    ))
}

fn fair_failure(
    enc: &mut Encoder<'_>,
    goal: &Goal<'_>,
    states: &[Vec<usize>],
    actions: &[usize],
    missing: &[Formula],
) -> Result<Formula, String> {
    let mut cycle = vec![if goal.permanent {
        Formula::or(missing.to_vec())
    } else {
        Formula::and(missing.to_vec())
    }];
    for (id, rule) in enc.model.actions.iter().enumerate() {
        if rule.fairness == Fairness::None {
            continue;
        }
        let enabled = states
            .iter()
            .map(|s| guard(enc, rule, s))
            .collect::<Result<Vec<_>, _>>()?;
        let required = if rule.fairness == Fairness::Weak {
            Formula::and(enabled)
        } else {
            Formula::or(enabled)
        };
        let mut fair = vec![Formula::not(required)];
        for &a in actions {
            fair.push(eq_lin(
                &LinExpr::var(a),
                &LinExpr::constant(BigInt::from_i128(id as i128)),
            ));
        }
        cycle.push(Formula::or(fair));
    }

    Ok(Formula::and(cycle))
}

// At repetition k, each state must equal its value on the first pass plus
// k times the end-to-start difference. Fix the parameters and action choices.
// A single unsatisfiability check covers all nonnegative k, including future
// changes to fairness guards. The last state is the next pass's first state.
pub(in crate::prove) fn check_repetition(
    model: &Model,
    states: &[Vec<usize>],
    actions: &[usize],
    values: &[BigInt],
    obligations: impl FnOnce(&mut Encoder<'_>, &[Vec<usize>], &[usize]) -> Result<Formula, String>,
) -> Result<Option<String>, String> {
    let mut enc = Encoder::new(model);
    let k = LinExpr::var(enc.fresh_var());
    let mut fixed = vec![k.neg().le_zero()];
    for &p in &enc.param_vars {
        fixed.push(eq_lin(
            &LinExpr::var(p),
            &LinExpr::constant(values[p].clone()),
        ));
    }
    let mut changes = Vec::new();
    let mut delta = Vec::new();
    for (i, field) in model.fields.iter().enumerate() {
        let difference = &values[states[actions.len()][i]] - &values[states[0][i]];
        if !difference.is_zero() {
            if field.ty != FieldType::Int {
                return Ok(None);
            }
            changes.push(format!("{} = {difference}", field.name));
        }
        delta.push(k.scale(&difference));
    }
    let mut shifted = Vec::new();
    for state in states {
        let copy = enc.alloc_state();
        for (i, &v) in state.iter().enumerate() {
            let value = LinExpr::constant(values[v].clone()).add(&delta[i]);
            fixed.push(eq_lin(&LinExpr::var(copy[i]), &value));
        }
        shifted.push(copy);
    }
    let mut selected = Vec::new();
    let mut required = Vec::new();
    for (j, &v) in actions.iter().enumerate() {
        let id = values[v]
            .to_i128()
            .and_then(|n| usize::try_from(n).ok())
            .ok_or("invalid action in repetition")?;
        let choice = enc.fresh_var();
        fixed.push(eq_lin(
            &LinExpr::var(choice),
            &LinExpr::constant(values[v].clone()),
        ));
        selected.push(choice);
        required.push(enc.selected_step(id, &shifted[j], &shifted[j + 1])?);
    }
    required.push(obligations(&mut enc, &shifted, &selected)?);
    fixed.push(Formula::not(Formula::and(required)));
    let violation = enc.finalize(Formula::and(fixed));
    Ok(matches!(
        solve(enc.next_var, &violation, MAX_BB_NODES),
        SolveResult::Unsat
    )
    .then(|| changes.join(", ")))
}
