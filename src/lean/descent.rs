//! Translate only exact integer cubes with proved nonzero roots. Check
//! the body of a helper, never its spelling or the theorem name.
use super::ast::*;
use crate::prove::descent::Root;

fn product_root(value: &Expr) -> Option<&Expr> {
    let Expr::BinOp(BinOp::Mul, a, b) = value else {
        return None;
    };
    for (single, pair) in [(a, b), (b, a)] {
        if let Expr::BinOp(BinOp::Mul, x, y) = &**pair {
            if x == single && y == single {
                return Some(single);
            }
        }
    }
    None
}

fn root<'a>(program: &Program, value: &'a Expr) -> Option<&'a Expr> {
    let Expr::Call { func_idx, args, .. } = value else {
        return product_root(value);
    };
    let f = program.functions.get(*func_idx)?;
    let [(parameter, Type::Int)] = f.params.as_slice() else {
        return None;
    };
    let FuncBody::Expr(body) = &f.body else {
        return None;
    };
    let [input] = args.as_slice() else {
        return None;
    };
    matches!(product_root(body)?, Expr::Var(v) if v == parameter).then_some(input)
}

fn nonzero(fact: &Expr, value: &Expr) -> bool {
    match fact {
        Expr::BinOp(BinOp::And, a, b) => nonzero(a, value) || nonzero(b, value),
        Expr::BinOp(BinOp::Gt | BinOp::Lt | BinOp::Ne, a, b) => {
            (**a == Expr::Int(0) && **b == *value) || (**b == Expr::Int(0) && **a == *value)
        }
        _ => false,
    }
}

pub(super) fn roots(program: &Program, law: &TheoremDecl) -> Option<[Root<Expr>; 3]> {
    let mut facts: Vec<_> = law.preconds.iter().collect();
    let (left, right) = match (&law.lhs, law.op, &law.rhs) {
        (a, GoalOp::Ne, b) => (a, b),
        (
            Expr::If {
                cond,
                then_br,
                else_br,
            },
            GoalOp::Eq,
            Expr::Bool(true),
        ) if **else_br == Expr::Bool(true) => {
            let Expr::BinOp(BinOp::Ne, a, b) = &**then_br else {
                return None;
            };
            facts.push(cond);
            (a.as_ref(), b.as_ref())
        }
        _ => return None,
    };
    let guarded_root = |term, negate| {
        let x = root(program, term)?;
        let known = match x {
            Expr::Int(n) => *n != 0,
            _ => facts.iter().any(|fact| nonzero(fact, x)),
        };
        known.then(|| {
            Root::Nonzero(if negate {
                Expr::UnOp(UnOp::Neg, Box::new(x.clone()))
            } else {
                x.clone()
            })
        })
    };
    for (sum, total) in [(left, right), (right, left)] {
        if let Expr::BinOp(op @ (BinOp::Add | BinOp::Sub), a, b) = sum {
            return Some([
                guarded_root(a, false)?,
                guarded_root(b, *op == BinOp::Sub)?,
                guarded_root(total, true)?,
            ]);
        }
    }
    None
}
