//! Counterexample-guided synthesis of a weighted sum of integer fields.
//! Solve for weights on concrete samples. Then fix the weights and ask the
//! integer solver whether ANY pending state or step violates the rank.
use super::*;

pub(super) fn synthesize(
    enc: &Encoder<'_>,
    now: &[usize],
    next: &[usize],
    pending: &Formula,
    flat: &Formula,
    step: &Formula,
    fair_step: Formula,
) -> Option<(String, Formula)> {
    let model = enc.model;
    let fields: Vec<_> = model
        .fields
        .iter()
        .enumerate()
        .filter_map(|(i, f)| (f.ty == FieldType::Int).then_some(i))
        .collect();
    if fields.is_empty() || fields.len() > 32 {
        return None;
    }
    let mut constraints: Vec<_> = (0..fields.len())
        .map(|i| LinExpr::var(i).neg().le_zero())
        .collect();
    for _ in 0..32 {
        let SolveResult::Sat(weights) = solve(
            fields.len(),
            &Formula::and(constraints.clone()),
            MAX_BB_NODES,
        ) else {
            return None;
        };
        let rank = |state: &[usize]| LinExpr {
            terms: fields
                .iter()
                .zip(&weights)
                .map(|(&i, w)| (state[i], w.clone()))
                .collect(),
            constant: BigInt::zero(),
        };
        let before = rank(now);
        let after = rank(next);
        let delta = after.sub(&before);
        let negative = Formula::and(vec![pending.clone(), before.lt_zero()]);
        let bad_step = Formula::and(vec![
            flat.clone(),
            Formula::or(vec![
                Formula::and(vec![step.clone(), Formula::not(delta.le_zero())]),
                Formula::and(vec![fair_step.clone(), Formula::not(delta.lt_zero())]),
            ]),
        ]);
        let query = Formula::or(vec![negative.clone(), bad_step]);
        match solve(enc.next_var, &query, MAX_BB_NODES) {
            SolveResult::Unknown => return None,
            SolveResult::Unsat => {
                let terms: Vec<_> = fields
                    .iter()
                    .zip(&weights)
                    .filter(|(_, w)| !w.is_zero())
                    .map(|(&i, w)| format!("{w} * {}", model.fields[i].name))
                    .collect();
                if terms.is_empty() {
                    return None;
                }
                return Some((terms.join(" + "), eq_lin(&before, &after)));
            }
            SolveResult::Sat(state) => {
                let below_zero = negative.eval(&state);
                let terms = fields
                    .iter()
                    .enumerate()
                    .map(|(j, &i)| {
                        let coefficient = if below_zero {
                            -&state[now[i]]
                        } else {
                            &state[next[i]] - &state[now[i]]
                        };
                        (j, coefficient)
                    })
                    .collect();
                let bound = if !below_zero && fair_step.eval(&state) {
                    -BigInt::one()
                } else {
                    BigInt::zero()
                };
                constraints.push(Formula::atom(LinLe::from_terms(terms, bound)));
            }
        }
    }
    None
}
