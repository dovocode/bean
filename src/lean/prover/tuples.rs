//! Try Boolean rules that accept specific combinations of arguments.
//! Calls observed inside helpers are hints only. Replay decides the result.
use super::{callback_parameters, inputs, literal, replay_counterexample, Counterexample};
use crate::bend::eval::{eval_sample_with, Value};
use crate::lean::ast::{BinOp, Expr, Program, TheoremDecl, Type, UnOp};
use std::collections::HashMap;
use std::sync::{Arc, Mutex};

const EXHAUSTIVE_ROWS: usize = 6;
// Reserve a replay for each small table and two exceptions per observed call.
const MAX_ROWS: usize = (super::MAX_SAMPLES - (1 << EXHAUSTIVE_ROWS)) / 2;
const MAX_SEEDS: usize = 3;

struct Predicate<'a> {
    name: &'a str,
    args: &'a [Type],
    params: Vec<String>,
}

impl Predicate<'_> {
    fn closure(&self, body: Arc<Expr>) -> Value {
        Value::Closure {
            params: self.params.clone(),
            body,
            env: Default::default(),
        }
    }

    fn test_for(&self, program: &Program, values: &[Value]) -> Option<Expr> {
        if values.len() != self.args.len() {
            return None;
        }
        let mut tests = Vec::new();
        for ((param, ty), value) in self.params.iter().zip(self.args).zip(values) {
            let expected = literal(program, *ty, value)?;
            tests.push(Expr::BinOp(
                BinOp::Eq,
                Expr::Var(param.clone()).into(),
                expected.into(),
            ));
        }
        tests
            .into_iter()
            .reduce(|a, b| Expr::BinOp(BinOp::And, a.into(), b.into()))
    }
}

pub(super) fn search(
    program: &Program,
    thm: &TheoremDecl,
    pools: &[(&str, &[Value])],
    derived: &[(&str, &Expr)],
    hints: &inputs::Hints,
) -> Option<Counterexample> {
    let mut predicates = Vec::new();
    for (name, ty) in &thm.params {
        let (Type::Fn(i) | Type::OnceFn(i)) = ty else {
            continue;
        };
        let (args, ret) = &program.fn_types[*i];
        if *ret == Type::Bool
            && !args.is_empty()
            && args.iter().all(|ty| matches!(ty, Type::Int | Type::Bool))
            && pools.iter().any(|(n, _)| n == name)
        {
            predicates.push(Predicate {
                name,
                args,
                params: callback_parameters(args),
            });
        }
    }
    if predicates.is_empty() {
        return None;
    }

    let defaults: HashMap<_, _> = pools
        .iter()
        .map(|(name, values)| (name.to_string(), values[0].clone()))
        .collect();
    let seeds = std::iter::once(None).chain(hints.groups.iter().map(Some));
    for group in seeds.take(MAX_SEEDS) {
        let mut env = defaults.clone();
        if let Some(group) = group {
            for (name, expr) in group {
                if let Expr::Int(n) = expr {
                    env.insert(name.clone(), Value::Int(*n));
                }
            }
        }
        let rows = observe(program, thm, &predicates, &env, derived);
        for (selected, invert) in candidates(rows.len()) {
            for (i, predicate) in predicates.iter().enumerate() {
                let body = selected
                    .iter()
                    .map(|&index| &rows[index])
                    .filter(|(owner, _)| *owner == i)
                    .map(|(_, test)| test.clone())
                    .reduce(|a, b| Expr::BinOp(BinOp::Or, a.into(), b.into()))
                    .unwrap_or(Expr::Bool(false));
                let body = if invert {
                    Expr::UnOp(UnOp::Not, body.into())
                } else {
                    body
                };
                env.insert(predicate.name.to_owned(), predicate.closure(body.into()));
            }
            if let Some(found) = replay_counterexample(program, thm, env.clone(), derived) {
                return Some(found);
            }
        }
    }
    None
}

// A table lists the calls returning true. The inverted form lists rejections.
// Beyond the small exhaustive search, try one exception at a time.
fn candidates(count: usize) -> impl Iterator<Item = (Vec<usize>, bool)> {
    let width = count.min(EXHAUSTIVE_ROWS);
    let small = (1..(1 << width)).map(move |mask| {
        let selected = (0..width).filter(|i| mask & (1 << i) != 0).collect();
        (selected, false)
    });
    let extra = (width..count).map(|i| (vec![i], false));
    let rejections = (0..count)
        .filter(move |_| count > width)
        .map(|i| (vec![i], true));
    small.chain(extra).chain(rejections)
}

fn observe(
    program: &Program,
    thm: &TheoremDecl,
    predicates: &[Predicate<'_>],
    seed: &HashMap<String, Value>,
    derived: &[(&str, &Expr)],
) -> Vec<(usize, Expr)> {
    let rows = Mutex::new(Vec::new());
    for answer in [false, true] {
        let mut env = seed.clone();
        // Each probe owns a fresh body. Forwarding a closure preserves its
        // Arc, even when multiple parameters have identical signatures.
        let mut probes = Vec::new();
        for predicate in predicates {
            let body = Arc::new(Expr::Bool(answer));
            env.insert(predicate.name.to_owned(), predicate.closure(body.clone()));
            probes.push(body);
        }
        let record = |body: &Arc<Expr>, args: &[Value]| {
            let Some(i) = probes.iter().position(|p| Arc::ptr_eq(p, body)) else {
                return;
            };
            let mut rows = rows.lock().unwrap();
            if rows.len() == MAX_ROWS {
                return;
            }
            if let Some(test) = predicates[i].test_for(program, args) {
                let row = (i, test);
                if !rows.contains(&row) {
                    rows.push(row);
                }
            }
        };
        for &(name, definition) in derived {
            if let Ok(value) = eval_sample_with(program, definition, &env, Some(&record)) {
                env.insert(name.to_owned(), value);
            }
        }
        for expr in thm.preconds.iter().chain([&thm.lhs, &thm.rhs]) {
            let _ = eval_sample_with(program, expr, &env, Some(&record));
        }
    }
    rows.into_inner().unwrap()
}
