//! Fields that can affect a progress test, including through later updates.
use super::*;
use std::collections::BTreeSet;

pub(super) fn fields<'a>(tests: impl IntoIterator<Item = &'a BoolExpr>) -> BTreeSet<usize> {
    let mut fields = BTreeSet::new();
    for test in tests {
        condition(test, &mut fields);
    }
    fields
}

pub(super) fn loop_fields<'a>(
    model: &Model,
    tests: impl IntoIterator<Item = &'a BoolExpr>,
) -> BTreeSet<usize> {
    // All guards matter. A change can disable a step or enable a fair rule.
    let mut needed = fields(tests);
    needed.extend(fields(model.actions.iter().flat_map(|a| &a.guards)));
    loop {
        let count = needed.len();
        for update in model.actions.iter().flat_map(|a| &a.updates) {
            if needed.contains(&update.field) {
                value(&update.value, &mut needed);
            }
        }
        if needed.len() == count {
            return needed;
        }
    }
}

fn condition(expr: &BoolExpr, fields: &mut BTreeSet<usize>) {
    use BoolExpr::*;
    match expr {
        Literal(_) => {}
        Compare { left, right, .. } => {
            value(left, fields);
            value(right, fields);
        }
        Not(a) => condition(a, fields),
        And(a, b) | Or(a, b) | Implies(a, b) => {
            condition(a, fields);
            condition(b, fields);
        }
    }
}

fn value(expr: &IntExpr, fields: &mut BTreeSet<usize>) {
    use IntExpr::*;
    match expr {
        Param(_) | Literal(_) => {}
        Field(i) | NextField(i) => {
            fields.insert(*i);
        }
        Neg(a) => value(a, fields),
        Add(a, b) | Sub(a, b) | Mul(a, b) => {
            value(a, fields);
            value(b, fields);
        }
        If {
            cond,
            then_expr,
            else_expr,
        } => {
            condition(cond, fields);
            value(then_expr, fields);
            value(else_expr, fields);
        }
    }
}
