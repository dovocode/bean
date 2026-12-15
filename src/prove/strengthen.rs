//! Infer an inductive conjunction by eliminating candidates (Houdini).
//! Every candidate must hold initially. Whenever one fails on a step,
//! remove it and recheck all survivors without the discarded assumption.
use super::*;

pub(super) fn discover(model: &Model) -> Result<Vec<Claim>, String> {
    let mut guesses = Vec::new();
    let mut reset_bounds = Vec::new();
    let mut totals: Option<(IntExpr, IntExpr)> = None;
    for (i, field) in model.fields.iter().enumerate() {
        if field.ty != FieldType::Int {
            continue;
        }
        let value = IntExpr::Field(i);
        let initial = field.initial.clone();
        let zero = IntExpr::Literal(0);
        let label = match &initial {
            IntExpr::Literal(n) => n.to_string(),
            IntExpr::Param(p) => model.params[*p].name.clone(),
            _ => "its initial value".into(),
        };
        let bound = |op, right, description: String| Claim {
            label: format!("{} {description}", field.name),
            kind: ClaimKind::Invariant(BoolExpr::Compare {
                left: value.clone(),
                op,
                right,
            }),
        };
        if initial != zero {
            guesses.push(bound(Comparison::Ge, zero, ">= 0".into()));
        }
        guesses.push(bound(
            Comparison::Ge,
            initial.clone(),
            format!(">= {label}"),
        ));
        guesses.push(bound(
            Comparison::Le,
            initial.clone(),
            format!("<= {label}"),
        ));
        // A reset can preserve a positive minimum even when it takes
        // the counter below its parameterized starting value.
        let minimum = model
            .actions
            .iter()
            .flat_map(|a| &a.updates)
            .filter_map(|u| match u.value {
                IntExpr::Literal(n) if u.field == i && u.kind == UpdateKind::Set => Some(n),
                _ => None,
            })
            .min();
        if let Some(n) = minimum.filter(|&n| n > 0 && initial != IntExpr::Literal(n)) {
            reset_bounds.push(bound(
                Comparison::Ge,
                IntExpr::Literal(n),
                format!(">= {n}"),
            ));
        }
        totals = Some(match totals {
            None => (value, initial),
            Some((sum, start)) => (
                IntExpr::Add(Box::new(sum), Box::new(value)),
                IntExpr::Add(Box::new(start), Box::new(initial)),
            ),
        });
        if guesses.len() > 96 {
            return Ok(vec![]);
        }
    }
    guesses.extend(reset_bounds.into_iter().take(96 - guesses.len()));
    if let Some((left @ IntExpr::Add(..), right)) = totals {
        guesses.push(Claim {
            label: "the sum of the integer fields stays constant".into(),
            kind: ClaimKind::Invariant(BoolExpr::Compare {
                left,
                op: Comparison::Eq,
                right,
            }),
        });
    }
    let mut enc = Encoder::new(model);
    let now = enc.alloc_state();
    let next = enc.alloc_state();
    let params = enc.encode_param_assumptions()?;
    let init = enc.encode_init(&now)?;
    let step = enc.encode_step(&now, &next, None)?;
    let mut candidates = Vec::new();
    for claim in guesses {
        let ClaimKind::Invariant(test) = &claim.kind else {
            unreachable!()
        };
        if model
            .claims
            .iter()
            .any(|c| matches!(&c.kind, ClaimKind::Invariant(t) if t == test))
        {
            continue;
        }
        let before = enc.encode_bool(test, &now, None)?;
        let after = enc.encode_bool(test, &next, None)?;
        candidates.push((claim, before, after));
    }
    let base = enc.finalize(Formula::and(vec![params, enc.encode_enum_bounds(&now)]));
    while !candidates.is_empty() {
        let current = Formula::and(candidates.iter().map(|(_, f, _)| f.clone()).collect());
        let post = Formula::and(candidates.iter().map(|(_, _, f)| f.clone()).collect());
        let bad_start = Formula::and(vec![init.clone(), Formula::not(current.clone())]);
        let bad_step = Formula::and(vec![current, step.clone(), Formula::not(post)]);
        let query = Formula::and(vec![
            base.clone(),
            Formula::or(vec![bad_start.clone(), bad_step]),
        ]);
        match solve(enc.next_var, &query, MAX_BB_NODES) {
            SolveResult::Unsat => break,
            SolveResult::Unknown => return Ok(vec![]),
            SolveResult::Sat(witness) => {
                let initial = bad_start.eval(&witness);
                candidates.retain(|(_, pre, post)| if initial { pre } else { post }.eval(&witness));
            }
        }
    }
    Ok(candidates.into_iter().map(|(claim, _, _)| claim).collect())
}
