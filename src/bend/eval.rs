//! Bend-inspired parallel fork-join evaluator for Bean Lean+Bend programs.
//!
//! Executes `bend` `fork(...)` branches and `fold` recursive subtrees concurrently across
//! CPU cores using `std::thread::scope`. Because every value is immutable (`Arc`) and
//! pure, parallel execution is Church-Rosser confluent (deterministic regardless of
//! thread scheduling).

use std::collections::HashMap;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::thread;

use crate::lean::ast::*;

#[derive(Debug, Clone)]
pub enum Value {
    Int(i64),
    Bool(bool),
    Ctor(Arc<CtorVal>),
    FuncRef(usize),
    Closure {
        params: Vec<String>,
        body: Arc<Expr>,
        env: Arc<HashMap<String, Value>>,
    },
}

impl PartialEq for Value {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Value::Int(a), Value::Int(b)) => a == b,
            (Value::Bool(a), Value::Bool(b)) => a == b,
            (Value::Ctor(a), Value::Ctor(b)) => a == b,
            (Value::FuncRef(a), Value::FuncRef(b)) => a == b,
            _ => false,
        }
    }
}

impl Eq for Value {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CtorVal {
    pub data_idx: usize,
    pub ctor_idx: usize,
    pub fields: Vec<Value>,
}

impl Value {
    pub fn ctor(data_idx: usize, ctor_idx: usize, fields: Vec<Value>) -> Self {
        Value::Ctor(Arc::new(CtorVal {
            data_idx,
            ctor_idx,
            fields,
        }))
    }

    // Distinct functions can agree on every input. Comparing closure objects
    // cannot supply evidence for an equality or a disequality.
    pub(crate) fn is_data(&self) -> bool {
        match self {
            Self::Int(_) | Self::Bool(_) => true,
            Self::Ctor(c) => c.fields.iter().all(Self::is_data),
            Self::FuncRef(_) | Self::Closure { .. } => false,
        }
    }

    pub fn format(&self, program: &Program) -> String {
        match self {
            Value::Int(n) => n.to_string(),
            Value::Bool(b) => b.to_string(),
            Value::FuncRef(idx) => program.functions[*idx].name.clone(),
            Value::Closure { params, body, env } if env.is_empty() => {
                format_sample_callback(params, body).unwrap_or_else(|| "<closure>".into())
            }
            Value::Closure { .. } => "<closure>".to_string(),
            Value::Ctor(cv) => {
                let dname = &program.types[cv.data_idx].name;
                let cname = &program.types[cv.data_idx].constructors[cv.ctor_idx].name;
                let shared = program
                    .types
                    .iter()
                    .filter(|t| t.constructors.iter().any(|c| c.name == *cname))
                    .count()
                    > 1;
                let label = if shared {
                    format!("{dname}.{cname}")
                } else {
                    cname.clone()
                };
                if cv.fields.is_empty() {
                    label
                } else {
                    let args: Vec<String> = cv.fields.iter().map(|f| f.format(program)).collect();
                    format!("{label}({})", args.join(", "))
                }
            }
        }
    }
}

pub struct RunResult {
    pub value: Value,
    pub parallel_tasks: usize,
}

struct EvalCtx<'a> {
    program: &'a Program,
    parallel_tasks: AtomicUsize,
    mode: EvalMode<'a>,
}

type CallObserver<'a> = dyn Fn(&Arc<Expr>, &[Value]) + Sync + 'a;

enum EvalMode<'a> {
    Execute,
    Shader,
    Replay,
    Sample { calls: AtomicUsize, observe: Option<&'a CallObserver<'a>> },
}

// A shader may overflow in a branch condition even when its output fits.
// Check the selected path before handing any signed arithmetic to a driver.
pub(super) fn eval_shader(program: &Program, expr: &Expr) -> Result<Value, String> {
    let ctx = EvalCtx {
        program,
        parallel_tasks: AtomicUsize::new(0),
        mode: EvalMode::Shader,
    };
    eval_expr(&ctx, expr, &HashMap::new(), None, 0)
}

fn checked_value(ctx: &EvalCtx<'_>, value: Value) -> Result<Value, String> {
    if let (EvalMode::Shader, Value::Int(n)) = (&ctx.mode, &value) {
        if i32::try_from(*n).is_err() {
            return Err(format!("result {n} is outside GPU's signed 32-bit range"));
        }
    }
    Ok(value)
}

#[derive(Clone, Copy)]
struct BendFrame<'a> {
    func_idx: usize,
    base_args: &'a [Value],
}

/// Pure evaluation for proof search and predicate checks. Only actual
/// execution performs effects.
pub fn eval_sequential(
    program: &Program,
    expr: &Expr,
    env: &HashMap<String, Value>,
) -> Result<Value, String> {
    let ctx = EvalCtx {
        program,
        parallel_tasks: AtomicUsize::new(0),
        mode: EvalMode::Replay,
    };
    eval_expr(&ctx, expr, env, None, 0)
}

/// A guessed argument can trigger arbitrarily deep recursion. Exhaustion
/// discards this candidate and has no bearing on the proof.
pub(crate) fn eval_sample(
    program: &Program,
    expr: &Expr,
    env: &HashMap<String, Value>,
) -> Result<Value, String> {
    eval_sample_with(program, expr, env, None)
}

pub(crate) fn eval_sample_with(
    program: &Program,
    expr: &Expr,
    env: &HashMap<String, Value>,
    observe: Option<&CallObserver<'_>>,
) -> Result<Value, String> {
    let ctx = EvalCtx {
        program,
        parallel_tasks: AtomicUsize::new(0),
        mode: EvalMode::Sample { calls: AtomicUsize::new(0), observe },
    };
    eval_expr(&ctx, expr, env, None, 0)
}

/// Evaluates `expr` in parallel across CPU cores for `bend` forks and `fold` subtrees.
pub fn eval_parallel(
    program: &Program,
    expr: &Expr,
    env: &HashMap<String, Value>,
) -> Result<RunResult, String> {
    let cpus = thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(2);
    // Depth log2(cpus * 2) spawns ~2x CPU count parallel tasks at the top of trees,
    // avoiding OS thread overhead on tiny leaf subtrees!
    let par_depth = ((cpus * 2).next_power_of_two().trailing_zeros() as usize).clamp(2, 5);
    let ctx = EvalCtx {
        program,
        parallel_tasks: AtomicUsize::new(0),
        mode: EvalMode::Execute,
    };
    let value = eval_expr(&ctx, expr, env, None, par_depth)?;
    Ok(RunResult {
        value,
        parallel_tasks: ctx.parallel_tasks.load(Ordering::Relaxed),
    })
}

fn eval_expr(
    ctx: &EvalCtx<'_>,
    expr: &Expr,
    env: &HashMap<String, Value>,
    bend_frame: Option<BendFrame<'_>>,
    par_depth: usize,
) -> Result<Value, String> {
    match expr {
        Expr::Int(n) => Ok(Value::Int(*n)),
        Expr::Bool(b) => Ok(Value::Bool(*b)),
        Expr::Var(name) => env
            .get(name)
            .cloned()
            .ok_or_else(|| format!("unbound variable '{name}'")),
        Expr::Ctor {
            data_idx,
            ctor_idx,
            args,
            ..
        } => {
            let vals = eval_args_maybe_parallel(ctx, args, env, bend_frame, par_depth)?;
            Ok(Value::ctor(*data_idx, *ctor_idx, vals))
        }
        Expr::Call { func_idx, args, .. } => {
            let vals = eval_args_maybe_parallel(ctx, args, env, bend_frame, par_depth)?;
            eval_func(ctx, *func_idx, &vals, par_depth)
        }
        Expr::Fork { args } => {
            let frame = bend_frame.ok_or_else(|| "'fork' used outside 'bend'".to_string())?;
            let fork_vals = eval_args_maybe_parallel(ctx, args, env, bend_frame, par_depth)?;
            let func = &ctx.program.functions[frame.func_idx];
            let FuncBody::Bend { state_params, .. } = &func.body else {
                unreachable!();
            };
            let mut next_args = frame.base_args.to_vec();
            for (&p_idx, val) in state_params.iter().zip(fork_vals) {
                next_args[p_idx] = val;
            }
            eval_func(ctx, frame.func_idx, &next_args, par_depth)
        }
        Expr::FuncRef(idx) => Ok(Value::FuncRef(*idx)),
        Expr::Lambda { params, body, .. } => Ok(Value::Closure {
            params: params.iter().map(|(n, _)| n.clone()).collect(),
            body: Arc::new(body.as_ref().clone()),
            env: Arc::new(env.clone()),
        }),
        Expr::Apply { callee, args } => {
            let fv = eval_expr(ctx, callee, env, bend_frame, par_depth)?;
            let vals = eval_args_maybe_parallel(ctx, args, env, bend_frame, par_depth)?;
            match fv {
                Value::FuncRef(func_idx) => eval_func(ctx, func_idx, &vals, par_depth),
                Value::Closure {
                    params,
                    body,
                    env: cap_env,
                } => {
                    if let EvalMode::Sample { observe: Some(record), .. } = &ctx.mode {
                        record(&body, &vals);
                    }
                    let mut call_env = (*cap_env).clone();
                    for (p, v) in params.iter().zip(vals) {
                        call_env.insert(p.clone(), v);
                    }
                    eval_expr(ctx, &body, &call_env, None, par_depth)
                }
                _ => Err("attempted to call a non-function value".to_string()),
            }
        }
        Expr::BinOp(op, a, b) => {
            // If both subexpressions contain parallel forks/calls and par_depth > 0, run them concurrently!
            let (lv, rv) = if par_depth > 0 && contains_fork(a) && contains_fork(b) {
                ctx.parallel_tasks.fetch_add(1, Ordering::Relaxed);
                thread::scope(|s| {
                    let h = s.spawn(|| eval_expr(ctx, a, env, bend_frame, par_depth - 1));
                    let r = eval_expr(ctx, b, env, bend_frame, par_depth - 1);
                    let l = h.join().expect("parallel worker panicked");
                    (l, r)
                })
            } else {
                (
                    eval_expr(ctx, a, env, bend_frame, par_depth),
                    eval_expr(ctx, b, env, bend_frame, par_depth),
                )
            };
            let (lv, rv) = (lv?, rv?);
            if matches!(ctx.mode, EvalMode::Sample { .. })
                && matches!(op, BinOp::Eq | BinOp::Ne)
                && (!lv.is_data() || !rv.is_data())
            {
                return Err("cannot compare callbacks by sampling".into());
            }
            if matches!(ctx.mode, EvalMode::Shader)
                && matches!(op, BinOp::Div | BinOp::Mod)
                && lv == Value::Int(i64::from(i32::MIN)) && rv == Value::Int(-1)
            {
                return Err("division is outside GPU's signed 32-bit range".into());
            }
            checked_value(ctx, eval_binop(*op, lv, rv)?)
        }
        Expr::UnOp(op, a) => {
            let v = eval_expr(ctx, a, env, bend_frame, par_depth)?;
            match (op, v) {
                (UnOp::Neg, Value::Int(n)) => {
                    let result = n.checked_neg().ok_or("integer overflow in negation")?;
                    checked_value(ctx, Value::Int(result))
                }
                (UnOp::Not, Value::Bool(b)) => Ok(Value::Bool(!b)),
                _ => Err("type error in unary operator".to_string()),
            }
        }
        Expr::If {
            cond,
            then_br,
            else_br,
        } => match eval_expr(ctx, cond, env, bend_frame, par_depth)? {
            Value::Bool(true) => eval_expr(ctx, then_br, env, bend_frame, par_depth),
            Value::Bool(false) => eval_expr(ctx, else_br, env, bend_frame, par_depth),
            _ => Err("type error in if condition".to_string()),
        },
        Expr::Let { name, value, body, .. } => {
            let v = eval_expr(ctx, value, env, bend_frame, par_depth)?;
            let mut inner_env = env.clone();
            inner_env.insert(name.clone(), v);
            eval_expr(ctx, body, &inner_env, bend_frame, par_depth)
        }
        Expr::ParLet {
            name1,
            val1,
            name2,
            val2,
            body,
            ..
        } => {
            let (v1, v2) = if par_depth > 0 {
                ctx.parallel_tasks.fetch_add(1, Ordering::Relaxed);
                thread::scope(|s| {
                    let h1 = s.spawn(|| eval_expr(ctx, val1, env, bend_frame, par_depth - 1));
                    let r2 = eval_expr(ctx, val2, env, bend_frame, par_depth - 1);
                    let r1 = h1.join().map_err(|_| "parallel task panicked".to_string())?;
                    Ok::<(Value, Value), String>((r1?, r2?))
                })?
            } else {
                let r1 = eval_expr(ctx, val1, env, bend_frame, 0)?;
                let r2 = eval_expr(ctx, val2, env, bend_frame, 0)?;
                (r1, r2)
            };
            let mut inner_env = env.clone();
            inner_env.insert(name1.clone(), v1);
            inner_env.insert(name2.clone(), v2);
            eval_expr(ctx, body, &inner_env, bend_frame, par_depth)
        }
        Expr::Print { msg, value, body } => {
            let printed = value.as_ref()
                .map(|v| eval_expr(ctx, v, env, bend_frame, par_depth))
                .transpose()?;
            if matches!(ctx.mode, EvalMode::Execute) {
                match (msg, printed) {
                    (Some(m), Some(v)) => println!("{m} {}", v.format(ctx.program)),
                    (Some(m), None) => println!("{m}"),
                    (None, Some(v)) => println!("{}", v.format(ctx.program)),
                    (None, None) => println!(),
                }
            }
            eval_expr(ctx, body, env, bend_frame, par_depth)
        }
        Expr::Match {
            scrutinee,
            data_idx: _,
            arms,
            ..
        } => {
            let sv = eval_expr(ctx, scrutinee, env, bend_frame, par_depth)?;
            let Value::Ctor(cv) = sv else {
                return Err("match scrutinee is not a data value".to_string());
            };
            for arm in arms {
                match &arm.pattern {
                    Pattern::Ctor {
                        data_idx,
                        ctor_idx,
                        bindings,
                    } if *data_idx == cv.data_idx && *ctor_idx == cv.ctor_idx => {
                        let mut arm_env = env.clone();
                        for (b, fv) in bindings.iter().zip(&cv.fields) {
                            if b != "_" {
                                arm_env.insert(b.clone(), fv.clone());
                            }
                        }
                        return eval_expr(ctx, &arm.body, &arm_env, bend_frame, par_depth);
                    }
                    Pattern::Wildcard => {
                        return eval_expr(ctx, &arm.body, env, bend_frame, par_depth);
                    }
                    _ => {}
                }
            }
            Err("non-exhaustive match at runtime".to_string())
        }
    }
}

/// Evaluates an argument list; when `par_depth > 0` and >= 2 arguments contain `fork(...)`,
/// executes those independent branches in parallel across CPU threads!
fn eval_args_maybe_parallel(
    ctx: &EvalCtx<'_>,
    args: &[Expr],
    env: &HashMap<String, Value>,
    bend_frame: Option<BendFrame<'_>>,
    par_depth: usize,
) -> Result<Vec<Value>, String> {
    if par_depth > 0 && args.len() >= 2 && args.iter().filter(|a| contains_fork(a)).count() >= 2 {
        ctx.parallel_tasks
            .fetch_add(args.len() - 1, Ordering::Relaxed);
        let results: Vec<Result<Value, String>> = thread::scope(|s| {
            let mut handles = Vec::with_capacity(args.len() - 1);
            for arg in &args[..args.len() - 1] {
                handles.push(s.spawn(move || eval_expr(ctx, arg, env, bend_frame, par_depth - 1)));
            }
            let last = eval_expr(ctx, &args[args.len() - 1], env, bend_frame, par_depth - 1);
            let mut out: Vec<Result<Value, String>> = handles
                .into_iter()
                .map(|h| h.join().expect("parallel bend worker panicked"))
                .collect();
            out.push(last);
            out
        });
        results.into_iter().collect()
    } else {
        args.iter()
            .map(|a| eval_expr(ctx, a, env, bend_frame, par_depth))
            .collect()
    }
}

fn eval_func(
    ctx: &EvalCtx<'_>,
    func_idx: usize,
    args: &[Value],
    par_depth: usize,
) -> Result<Value, String> {
    if let EvalMode::Sample { calls, .. } = &ctx.mode {
        if calls.fetch_add(1, Ordering::Relaxed) >= 128 {
            return Err("counterexample evaluation exceeded its call budget".into());
        }
    }
    let func = &ctx.program.functions[func_idx];
    let mut env = HashMap::with_capacity(func.params.len());
    for ((pname, _), val) in func.params.iter().zip(args) {
        env.insert(pname.clone(), val.clone());
    }
    if !matches!(ctx.mode, EvalMode::Replay) {
        for input in &func.preconditions {
            // Keep contract checks within the same sample's call budget.
            let passed = match ctx.mode {
                EvalMode::Sample { .. } => eval_expr(ctx, &input.predicate, &env, None, 0),
                _ => eval_sequential(ctx.program, &input.predicate, &env),
            }.map_err(|error| format!("{}: {} ({error})", func.name, input.description))?;
            if passed != Value::Bool(true) {
                return Err(format!("{}: {}", func.name, input.description));
            }
        }
    }
    match &func.body {
        FuncBody::Expr(expr) => eval_expr(ctx, expr, &env, None, par_depth),
        FuncBody::Fold {
            scrutinee,
            data_idx: _,
            arms,
        } => {
            let Value::Ctor(cv) = &args[*scrutinee] else {
                return Err("fold scrutinee is not a data value".to_string());
            };
            let arm = arms
                .iter()
                .find(|a| a.ctor_idx == cv.ctor_idx)
                .ok_or_else(|| "missing fold arm".to_string())?;

            // Collect recursive subtrees! If >= 2 recursive subtrees AND par_depth > 0,
            // fold them concurrently across CPU threads (Bend parallel catamorphism)!
            let rec_positions: Vec<usize> = arm
                .is_recursive_field
                .iter()
                .enumerate()
                .filter_map(|(i, &is_rec)| is_rec.then_some(i))
                .collect();

            let mut resolved_fields: Vec<Option<Value>> = vec![None; cv.fields.len()];
            for (i, (&is_rec, fv)) in arm.is_recursive_field.iter().zip(&cv.fields).enumerate() {
                if !is_rec {
                    resolved_fields[i] = Some(fv.clone());
                }
            }

            if par_depth > 0 && rec_positions.len() >= 2 {
                ctx.parallel_tasks
                    .fetch_add(rec_positions.len() - 1, Ordering::Relaxed);
                let rec_results: Vec<(usize, Result<Value, String>)> = thread::scope(|s| {
                    let mut handles = Vec::with_capacity(rec_positions.len() - 1);
                    for &pos in &rec_positions[..rec_positions.len() - 1] {
                        let mut sub_args = args.to_vec();
                        sub_args[*scrutinee] = cv.fields[pos].clone();
                        handles.push((
                            pos,
                            s.spawn(move || eval_func(ctx, func_idx, &sub_args, par_depth - 1)),
                        ));
                    }
                    let last_pos = *rec_positions.last().unwrap();
                    let mut last_args = args.to_vec();
                    last_args[*scrutinee] = cv.fields[last_pos].clone();
                    let last_res = eval_func(ctx, func_idx, &last_args, par_depth - 1);
                    let mut out: Vec<(usize, Result<Value, String>)> = handles
                        .into_iter()
                        .map(|(p, h)| (p, h.join().expect("parallel fold worker panicked")))
                        .collect();
                    out.push((last_pos, last_res));
                    out
                });
                for (pos, res) in rec_results {
                    resolved_fields[pos] = Some(res?);
                }
            } else {
                for pos in rec_positions {
                    let mut sub_args = args.to_vec();
                    sub_args[*scrutinee] = cv.fields[pos].clone();
                    resolved_fields[pos] = Some(eval_func(ctx, func_idx, &sub_args, par_depth)?);
                }
            }

            for (b, val) in arm.bindings.iter().zip(resolved_fields) {
                if b != "_" {
                    env.insert(b.clone(), val.unwrap());
                }
            }
            eval_expr(ctx, &arm.body, &env, None, par_depth)
        }
        FuncBody::Bend {
            state_params: _,
            cond,
            base,
            step,
        } => {
            let frame = BendFrame {
                func_idx,
                base_args: args,
            };
            match eval_expr(ctx, cond, &env, None, par_depth)? {
                Value::Bool(true) => eval_expr(ctx, base, &env, None, par_depth),
                Value::Bool(false) => eval_expr(ctx, step, &env, Some(frame), par_depth),
                _ => Err("bend condition must evaluate to Bool".to_string()),
            }
        }
    }
}

fn contains_fork(expr: &Expr) -> bool {
    match expr {
        Expr::Fork { .. } => true,
        Expr::Int(_) | Expr::Bool(_) | Expr::Var(_) | Expr::FuncRef(_) => false,
        Expr::Lambda { body, .. } => contains_fork(body),
        Expr::Ctor { args, .. } | Expr::Call { args, .. } => args.iter().any(contains_fork),
        Expr::Apply { callee, args } => contains_fork(callee) || args.iter().any(contains_fork),
        Expr::BinOp(_, a, b) => contains_fork(a) || contains_fork(b),
        Expr::UnOp(_, a) => contains_fork(a),
        Expr::If {
            cond,
            then_br,
            else_br,
        } => contains_fork(cond) || contains_fork(then_br) || contains_fork(else_br),
        Expr::Let { value, body, .. } => contains_fork(value) || contains_fork(body),
        Expr::ParLet { val1, val2, body, .. } => {
            contains_fork(val1) || contains_fork(val2) || contains_fork(body)
        }
        Expr::Print { value, body, .. } => {
            value.as_ref().is_some_and(|v| contains_fork(v)) || contains_fork(body)
        }
        Expr::Match {
            scrutinee, arms, ..
        } => contains_fork(scrutinee) || arms.iter().any(|arm| contains_fork(&arm.body)),
    }
}

fn eval_binop(op: BinOp, lv: Value, rv: Value) -> Result<Value, String> {
    match (op, lv, rv) {
        (BinOp::Add, Value::Int(a), Value::Int(b)) => a
            .checked_add(b)
            .map(Value::Int)
            .ok_or_else(|| "integer overflow in addition".to_string()),
        (BinOp::Sub, Value::Int(a), Value::Int(b)) => a
            .checked_sub(b)
            .map(Value::Int)
            .ok_or_else(|| "integer overflow in subtraction".to_string()),
        (BinOp::Mul, Value::Int(a), Value::Int(b)) => a
            .checked_mul(b)
            .map(Value::Int)
            .ok_or_else(|| "integer overflow in multiplication".to_string()),
        (BinOp::Div, Value::Int(a), Value::Int(b)) => {
            if b == 0 {
                Err("division by zero".to_string())
            } else {
                a.checked_div(b)
                    .map(Value::Int)
                    .ok_or_else(|| "integer overflow in division".to_string())
            }
        }
        (BinOp::Mod, Value::Int(a), Value::Int(b)) => {
            if b == 0 {
                Err("modulo by zero".to_string())
            } else {
                a.checked_rem(b)
                    .map(Value::Int)
                    .ok_or_else(|| "integer overflow in modulo".to_string())
            }
        }
        (BinOp::Lt, Value::Int(a), Value::Int(b)) => Ok(Value::Bool(a < b)),
        (BinOp::Le, Value::Int(a), Value::Int(b)) => Ok(Value::Bool(a <= b)),
        (BinOp::Gt, Value::Int(a), Value::Int(b)) => Ok(Value::Bool(a > b)),
        (BinOp::Ge, Value::Int(a), Value::Int(b)) => Ok(Value::Bool(a >= b)),
        (BinOp::And, Value::Bool(a), Value::Bool(b)) => Ok(Value::Bool(a && b)),
        (BinOp::Or, Value::Bool(a), Value::Bool(b)) => Ok(Value::Bool(a || b)),
        (BinOp::Eq, a, b) => Ok(Value::Bool(a == b)),
        (BinOp::Ne, a, b) => Ok(Value::Bool(a != b)),
        _ => Err("type mismatch in binary operator".to_string()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lean::parser;

    #[test]
    fn sample_replay_respects_the_selected_helpers_contract() {
        let mut program = parser::parse_program("program Orders
  fn ship(packs: Int) -> Int
    requires packs >= 36
    packs").unwrap();
        for (packs, accepted) in [(35, false), (36, true)] {
            let call = format!("ship({packs})");
            let (expr, _) = parser::parse_standalone_expr(&mut program, &call).unwrap();
            assert_eq!(eval_sample(&program, &expr, &HashMap::new()).is_ok(), accepted);
        }
    }
}
