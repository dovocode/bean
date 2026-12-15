//! A branch may constrain only the sum and difference of two inputs.
//! Find all their coefficients together, then let Bean check the witnesses.
use super::{BinOp, Bindings, Comparison, Expr, GoalOp, Program};
use crate::prove::{
    rat::BigInt,
    smt::{solve, Formula, SolveResult},
    LinExpr,
};

const MAX_NAMES: usize = 16;
const MAX_SEARCH_NODES: usize = 64;

// For the constant column, keep literals and set all parameters to zero.
// For a parameter column, keep only the coefficient of that parameter.
fn column(expr: &Expr, inputs: &[&str], parameter: Option<&str>) -> Option<LinExpr> {
    let part = |e| column(e, inputs, parameter);
    Some(match expr {
        Expr::Int(n) => {
            LinExpr::constant(BigInt::from_i64(if parameter.is_none() { *n } else { 0 }))
        }
        Expr::Var(name) => match inputs.iter().position(|&n| n == name) {
            Some(i) => LinExpr::var(i),
            None => LinExpr::constant(BigInt::from_i64(i64::from(parameter == Some(name)))),
        },
        Expr::BinOp(BinOp::Add, a, b) => part(a)?.add(&part(b)?),
        Expr::BinOp(BinOp::Sub, a, b) => part(a)?.sub(&part(b)?),
        Expr::BinOp(BinOp::Mul, a, b) => {
            let Expr::Int(n) = a.as_ref() else {
                return None;
            };
            part(b)?.scale(&BigInt::from_i64(*n))
        }
        _ => return None,
    })
}

fn append_term(previous: Option<Expr>, n: i64, parameter: Option<&str>) -> Option<Expr> {
    if previous.is_none() && parameter.is_none() {
        return Some(Expr::Int(n));
    }
    let magnitude = n.checked_abs()?;
    let term = match parameter {
        None => Expr::Int(magnitude),
        Some(name) if magnitude == 1 => Expr::Var(name.into()),
        Some(name) => Expr::BinOp(
            BinOp::Mul,
            Expr::Int(magnitude).into(),
            Expr::Var(name.into()).into(),
        ),
    };
    if previous.is_none() && n > 0 {
        return Some(term);
    }
    let op = if n < 0 { BinOp::Sub } else { BinOp::Add };
    Some(Expr::BinOp(
        op,
        previous.unwrap_or(Expr::Int(0)).into(),
        term.into(),
    ))
}

pub(super) fn suggest(
    program: &Program,
    tests: &[Comparison],
    path: &[(usize, bool)],
    outer: &Bindings,
) -> Option<Bindings> {
    let mut inputs = Vec::new();
    let mut parameters = Vec::new();
    let mut guards = Vec::new();
    for &(index, result) in path {
        let test = &tests[index];
        for side in [&test.left, &test.right] {
            for name in side.first_order_inputs(&program.functions)? {
                let names = if outer.contains_key(name) {
                    &mut parameters
                } else {
                    &mut inputs
                };
                if !names.contains(&name) {
                    names.push(name);
                    if inputs.len() + parameters.len() > MAX_NAMES {
                        return None;
                    }
                }
            }
        }
        guards.push((test, test.op.comparison(result == test.positive)?));
    }
    // Each disequality adds a disjunction to the integer search.
    if inputs.is_empty() || guards.iter().filter(|(_, op)| *op == GoalOp::Ne).count() > 3 {
        return None;
    }

    let mut values = vec![None; inputs.len()];
    for parameter in parameters.into_iter().map(Some).chain([None]) {
        let mut constraints = Vec::new();
        for &(test, op) in &guards {
            // Equal coefficients cancel for every parameter value. Only
            // the remaining constants need to satisfy the original relation.
            let relation = if parameter.is_some() { GoalOp::Eq } else { op };
            let left = column(&test.left, &inputs, parameter)?;
            let right = column(&test.right, &inputs, parameter)?;
            constraints.push(left.compare(relation, &right));
        }
        let SolveResult::Sat(model) =
            solve(inputs.len(), &Formula::and(constraints), MAX_SEARCH_NODES)
        else {
            return None;
        };
        for (value, coefficient) in values.iter_mut().zip(model) {
            let n = i64::try_from(coefficient.to_i128()?).ok()?;
            if n != 0 {
                *value = Some(append_term(value.take(), n, parameter)?);
            }
        }
    }
    Some(
        inputs
            .into_iter()
            .zip(values)
            .map(|(name, value)| (name.to_owned(), value.unwrap_or(Expr::Int(0))))
            .collect(),
    )
}
