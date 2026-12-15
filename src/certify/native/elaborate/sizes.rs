//! Fit numeric indices using exact integer equations. Products are evaluated
//! on concrete samples, so only the coefficients are unknown to the solver.
use super::*;
use crate::prove::{
    rat::BigInt,
    smt::{solve, Formula, LinLe, SolveResult},
};

fn equation(row: &[BigInt], rhs: &BigInt) -> Formula {
    let le = |sign: BigInt| {
        let terms = row
            .iter()
            .enumerate()
            .map(|(i, n)| (i, n * &sign))
            .collect();
        Formula::atom(LinLe::from_terms(terms, rhs * &sign))
    };
    Formula::and(vec![le(BigInt::one()), le(-BigInt::one())])
}

pub(super) fn fit(inputs: &[Vec<Term>], outputs: &[&Term], budget: &Budget) -> Option<Term> {
    // A family can also take a type, for example Slots T n.
    let indices: Vec<_> = (0..inputs.first()?.len())
        // The intercept already accounts for columns that never change.
        .filter(|&i| inputs.iter().any(|row| row[i] != inputs[0][i]))
        .filter(|&i| inputs.iter().all(|row| matches!(row[i], Num(_))))
        .collect();
    let n = indices.len();
    if n == 0 || outputs.len() < n + 1 {
        return None;
    }
    if let [slot] = indices.as_slice() {
        if let Some(size) = decreasing_size(*slot, inputs, outputs) {
            return Some(size);
        }
    }
    let number = |term: &Term| match term {
        Num(x) => Some(BigInt::from_i128((*x).into())),
        _ => None,
    };
    let mut rows = Vec::new();
    for row in inputs {
        let mut values = vec![BigInt::one()];
        for &i in &indices {
            values.push(number(&row[i])?);
        }
        rows.push(values);
    }
    let rhs = outputs
        .iter()
        .map(|t| number(t))
        .collect::<Option<Vec<_>>>()?;
    let mut terms: Vec<_> = indices.iter().map(|i| name(&format!("#slot{i}"))).collect();
    // Extend one degree at a time. Append factors in index order so that
    // x*y and y*x only get one coefficient. Each term needs an observation.
    let mut degree: Vec<_> = (0..n).map(|i| (i, i)).collect();
    loop {
        // The caller reports timeout separately from a missing candidate.
        budget.check_time("inference").ok()?;
        if let Some(size) = fit_terms(&terms, &rows, &rhs) {
            return Some(size);
        }
        let mut next = Vec::new();
        for (base, first) in degree {
            for factor in first..n {
                if terms.len() + 1 >= outputs.len() {
                    return None;
                }
                next.push((terms.len(), factor));
                terms.push(op('*', terms[base].clone(), terms[factor].clone()));
                for row in &mut rows {
                    row.push(&row[base + 1] * &row[factor + 1]);
                }
            }
        }
        degree = next;
    }
}

fn fit_terms(terms: &[Term], rows: &[Vec<BigInt>], rhs: &[BigInt]) -> Option<Term> {
    let count = terms.len() + 1;
    let mut constraints: Vec<_> = rows
        .iter()
        .zip(rhs)
        .map(|(row, value)| equation(row, value))
        .collect();
    for i in 0..count {
        constraints.push(Formula::atom(LinLe::from_terms(
            vec![(i, -BigInt::one())],
            BigInt::zero(),
        )));
    }
    let SolveResult::Sat(weights) = solve(count, &Formula::and(constraints), 4096) else {
        return None;
    };
    let number = |n: &BigInt| u64::try_from(n.to_i128()?).ok();
    let mut size = Num(number(&weights[0])?);
    for (index, coefficient) in terms.iter().zip(&weights[1..]) {
        let term = match number(coefficient)? {
            0 => continue,
            1 => index.clone(),
            n => op('*', Num(n), index.clone()),
        };
        size = if size == Num(0) {
            term
        } else {
            op('+', term, size)
        };
    }
    Some(size)
}

// Infer capacity - rate * used. Require a third distinct observation to
// check the slope, leaving two-point matches to declared type functions.
fn decreasing_size(slot: usize, inputs: &[Vec<Term>], outputs: &[&Term]) -> Option<Term> {
    let mut points = std::collections::BTreeMap::new();
    for (row, output) in inputs.iter().zip(outputs) {
        let (Num(x), Num(y)) = (&row[slot], output) else {
            return None;
        };
        if points.insert(*x, *y).is_some_and(|old| old != *y) {
            return None;
        }
    }
    let mut samples = points.iter();
    let (&x, &y) = samples.next()?;
    let (&next, &remaining) = samples.next()?;
    let rate = y.checked_sub(remaining)? / (next - x);
    if rate == 0 || points.len() < 3 {
        return None;
    }
    let capacity = y.checked_add(rate.checked_mul(x)?)?;
    for (used, left) in points {
        if capacity.saturating_sub(rate.checked_mul(used)?) != left {
            return None;
        }
    }
    let used = name(&format!("#slot{slot}"));
    let taken = if rate == 1 {
        used
    } else {
        op('*', Num(rate), used)
    };
    Some(op('-', Num(capacity), taken))
}
