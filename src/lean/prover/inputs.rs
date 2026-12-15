//! Suggest concrete or symbolic inputs from the comparisons in two rules.
//! These are search hints only. The prover checks the original outputs.
use super::{BinOp, Expr, FuncBody, GoalOp, HashMap, Program, TheoremDecl, Type, UnOp};

mod linear;

const MAX_CALLS_PER_SIDE: usize = 16;
const MAX_TERM_NODES: usize = 64;

type Bindings = HashMap<String, Expr>;
type Choices = HashMap<String, Vec<Expr>>;

#[derive(Default)]
pub(super) struct Hints {
    pub choices: Choices,
    pub groups: Vec<Bindings>,
    pub defaults_first: bool,
}

// Keep references into the flat list of comparisons. Bound both dimensions
// before combining conditions so a chain of alternatives cannot explode.
const MAX_PATHS: usize = 8;
const MAX_TESTS: usize = 32;
type Paths = Vec<Vec<(usize, bool)>>;

fn either(mut a: Paths, b: Paths) -> Paths {
    a.extend(b.into_iter().take(MAX_PATHS - a.len()));
    a
}

fn both(a: &Paths, b: &Paths) -> Paths {
    if a.is_empty() {
        return b.clone();
    }
    if b.is_empty() {
        return a.clone();
    }
    a.iter()
        .flat_map(|x| {
            b.iter()
                .map(move |y| x.iter().chain(y).take(MAX_TESTS).copied().collect())
        })
        .take(MAX_PATHS)
        .collect()
}

#[derive(Default)]
struct Branches {
    yes: Paths,
    no: Paths,
}

struct Comparison {
    left: Expr,
    right: Expr,
    op: BinOp,
    positive: bool,
}

impl Comparison {
    fn suggest(&self, result: bool, out: &mut Vec<Cutoff>) {
        let step = match self.op.comparison(result == self.positive) {
            Some(GoalOp::Gt | GoalOp::Ne) => 1,
            Some(GoalOp::Lt) => -1,
            Some(_) => 0,
            None => return,
        };
        isolate(&self.left, &self.right, step, out);
        isolate(&self.right, &self.left, -step, out);
    }
}

struct Cutoff {
    input: String,
    bound: Expr,
    step: i64,
}

// Keep arguments in the scope that supplied them. A local price can still
// contain an if, so expand it only when a comparison needs its value.
enum Scope<'a> {
    Inputs(&'a Bindings),
    Body {
        bindings: Vec<(&'a str, Type, &'a Expr)>,
        caller: &'a Scope<'a>,
        capture: bool,
    },
}

impl<'a> Scope<'a> {
    fn lookup(&self, name: &str) -> Option<(Type, &Expr, Option<&Self>)> {
        match self {
            // Resolved inputs already use the caller's names.
            Self::Inputs(vars) => Some((Type::Int, vars.get(name)?, None)),
            Self::Body {
                bindings,
                caller,
                capture,
            } => {
                if let Some((_, ty, value)) = bindings.iter().find(|(n, ..)| *n == name) {
                    Some((*ty, value, Some(caller)))
                } else if *capture {
                    caller.lookup(name)
                } else {
                    None
                }
            }
        }
    }

    fn enter(
        &'a self,
        program: &'a Program,
        expr: &'a Expr,
        calls: &mut usize,
    ) -> Option<(&'a Expr, Self)> {
        let local = |bindings| Self::Body {
            bindings,
            caller: self,
            capture: true,
        };
        let (params, args, body, capture) = match expr {
            Expr::Let {
                name,
                ty,
                value,
                body,
            } => {
                return Some((body, local(vec![(name, *ty, value)])));
            }
            Expr::ParLet {
                types,
                name1,
                val1,
                name2,
                val2,
                body,
            } => {
                let both = vec![
                    (name1.as_str(), types.0, val1.as_ref()),
                    (name2.as_str(), types.1, val2.as_ref()),
                ];
                return Some((body, local(both)));
            }
            Expr::Call { func_idx, args, .. } => {
                let f = &program.functions[*func_idx];
                let FuncBody::Expr(body) = &f.body else {
                    return None;
                };
                (&f.params, args, body, false)
            }
            Expr::Apply { callee, args } => {
                let Expr::Lambda { params, body, .. } = callee.as_ref() else {
                    return None;
                };
                (params, args, body.as_ref(), true)
            }
            _ => return None,
        };
        *calls = calls.checked_sub(1)?;
        let bindings = params
            .iter()
            .zip(args)
            .map(|((name, ty), value)| (name.as_str(), *ty, value))
            .collect();
        Some((
            body,
            Self::Body {
                bindings,
                caller: self,
                capture,
            },
        ))
    }
}

fn expand(
    program: &Program,
    expr: &Expr,
    scope: &Scope,
    choose: &mut dyn FnMut(&Expr, &Scope) -> Option<bool>,
) -> Option<Expr> {
    struct Expansion<'a> {
        program: &'a Program,
        choose: &'a mut dyn FnMut(&Expr, &Scope) -> Option<bool>,
        nodes: usize,
        calls: usize,
    }

    impl Expansion<'_> {
        fn copy(&mut self, expr: &Expr, scope: Option<&Scope>) -> Option<Expr> {
            self.nodes = self.nodes.checked_sub(1)?;
            match expr {
                Expr::Int(_) => Some(expr.clone()),
                Expr::Var(name) => match scope {
                    Some(vars) => {
                        let (Type::Int, value, caller) = vars.lookup(name)? else {
                            return None;
                        };
                        self.copy(value, caller)
                    }
                    None => Some(expr.clone()),
                },
                Expr::UnOp(UnOp::Neg, inner) => match self.copy(inner, scope)? {
                    Expr::Int(n) => n.checked_neg().map(Expr::Int),
                    value => Some(Expr::BinOp(BinOp::Sub, Expr::Int(0).into(), value.into())),
                },
                Expr::BinOp(BinOp::Mul, a, b) => {
                    let a = self.copy(a, scope)?;
                    let b = self.copy(b, scope)?;
                    let (factor, term) = match (a, b) {
                        (n @ Expr::Int(_), term) | (term, n @ Expr::Int(_)) => (n, term),
                        _ => return None,
                    };
                    Some(Expr::BinOp(BinOp::Mul, factor.into(), term.into()))
                }
                Expr::BinOp(op @ (BinOp::Add | BinOp::Sub), a, b) => {
                    let a = self.copy(a, scope)?;
                    let b = self.copy(b, scope)?;
                    Some(Expr::BinOp(*op, a.into(), b.into()))
                }
                Expr::If {
                    cond,
                    then_br,
                    else_br,
                } => {
                    let branch = if (self.choose)(cond, scope?)? {
                        then_br
                    } else {
                        else_br
                    };
                    self.copy(branch, scope)
                }
                Expr::Let { .. } | Expr::ParLet { .. } | Expr::Call { .. } | Expr::Apply { .. } => {
                    if let Expr::Call { func_idx, .. } = expr {
                        let f = &self.program.functions[*func_idx];
                        if f.is_io || f.is_recursive() || f.ret_ty != Type::Int {
                            return None;
                        }
                    }
                    let (body, inner) = scope?.enter(self.program, expr, &mut self.calls)?;
                    self.copy(body, Some(&inner))
                }
                _ => None,
            }
        }
    }
    // A chain of aliases such as x = y + y can double at each step.
    Expansion {
        program,
        choose,
        nodes: MAX_TERM_NODES,
        calls: MAX_CALLS_PER_SIDE,
    }
    .copy(expr, Some(scope))
}

struct Piece {
    value: Expr,
    guards: Paths,
}

// Follow one route through the arithmetic at a time. Reuse its prefix up
// to the last unexplored branch, including guards in the original scope.
fn pieces(
    program: &Program,
    expr: &Expr,
    scope: &Scope,
    calls: &mut usize,
    tests: &mut Vec<Comparison>,
) -> Vec<Piece> {
    let mut pieces = Vec::new();
    let mut route = Vec::new();
    for _ in 0..MAX_PATHS {
        let mut depth = 0;
        let value = expand(program, expr, scope, &mut |cond, vars| {
            if depth == route.len() {
                // A guard may itself compare two conditional prices.
                *calls = calls.checked_sub(1)?;
                route.push((false, collect(program, cond, vars, true, calls, tests)));
            }
            depth += 1;
            Some(route[depth - 1].0)
        });
        if let Some(value) = value {
            let mut guards = Paths::new();
            for (choice, branches) in route.iter().rev() {
                guards = both(&guards, if *choice { &branches.yes } else { &branches.no });
            }
            pieces.push(Piece { value, guards });
        }
        while route.last().is_some_and(|(choice, _)| *choice) {
            route.pop();
        }
        let Some((choice, _)) = route.last_mut() else {
            break;
        };
        *choice = true;
    }
    pieces
}

fn compare_pieces(
    [left, right]: [Vec<Piece>; 2],
    op: BinOp,
    positive: bool,
    tests: &mut Vec<Comparison>,
) -> Branches {
    // Compare matching tiers first, before cross-pairs use up the budget.
    let mut pairs: Vec<_> = (0..left.len())
        .flat_map(|i| (0..right.len()).map(move |j| (i, j)))
        .collect();
    pairs.sort_by_key(|(i, j)| i.abs_diff(*j));
    let mut paths = Branches::default();
    for (i, j) in pairs {
        let index = tests.len();
        tests.push(Comparison {
            left: left[i].value.clone(),
            right: right[j].value.clone(),
            op,
            positive,
        });
        let guards = both(&left[i].guards, &right[j].guards);
        let with_result = |result| both(&vec![vec![(index, result)]], &guards);
        paths.yes = either(paths.yes, with_result(true));
        paths.no = either(paths.no, with_result(false));
        if paths.yes.len() == MAX_PATHS {
            break;
        }
    }
    paths
}

fn offset(bound: &Expr, step: i64) -> Option<Expr> {
    if step == 0 {
        return Some(bound.clone());
    }
    if let Expr::Int(n) = bound {
        return n.checked_add(step).map(Expr::Int);
    }
    let op = if step > 0 { BinOp::Add } else { BinOp::Sub };
    Some(Expr::BinOp(op, bound.clone().into(), Expr::Int(1).into()))
}

// For price - margin > cost, try price = cost + margin + 1.
// Moving the right operand of subtraction reverses the comparison.
fn isolate(side: &Expr, bound: &Expr, step: i64, out: &mut Vec<Cutoff>) {
    let mut suggest = |var: &Expr, bound: Expr, step| {
        if let Expr::Var(input) = var {
            out.push(Cutoff {
                input: input.clone(),
                bound,
                step,
            });
        }
    };
    match side {
        Expr::BinOp(BinOp::Add, a, b) => {
            suggest(
                a,
                Expr::BinOp(BinOp::Sub, bound.clone().into(), b.clone()),
                step,
            );
            suggest(
                b,
                Expr::BinOp(BinOp::Sub, bound.clone().into(), a.clone()),
                step,
            );
        }
        Expr::BinOp(BinOp::Sub, a, b) => {
            suggest(
                a,
                Expr::BinOp(BinOp::Add, bound.clone().into(), b.clone()),
                step,
            );
            suggest(
                b,
                Expr::BinOp(BinOp::Sub, a.clone(), bound.clone().into()),
                -step,
            );
        }
        _ => suggest(side, bound.clone(), step),
    }
}

fn collect(
    program: &Program,
    expr: &Expr,
    scope: &Scope,
    positive: bool,
    calls: &mut usize,
    out: &mut Vec<Comparison>,
) -> Branches {
    match expr {
        Expr::Var(name) if *calls > 0 => {
            let Some((Type::Bool, value, Some(caller))) = scope.lookup(name) else {
                return Branches::default();
            };
            *calls -= 1;
            collect(program, value, caller, positive, calls, out)
        }
        Expr::Let { .. } | Expr::ParLet { .. } | Expr::Call { .. } | Expr::Apply { .. } => {
            let Some((body, inner)) = scope.enter(program, expr, calls) else {
                return Branches::default();
            };
            collect(program, body, &inner, positive, calls, out)
        }
        Expr::If {
            cond,
            then_br,
            else_br,
        } => {
            let guard = collect(program, cond, scope, true, calls, out);
            let then = collect(program, then_br, scope, positive, calls, out);
            let otherwise = collect(program, else_br, scope, positive, calls, out);
            // Prefer a specific inner test over a weaker outer one, e.g.
            // price == base + 100 inside the branch where price != base.
            Branches {
                yes: either(both(&then.yes, &guard.yes), both(&otherwise.yes, &guard.no)),
                no: either(both(&then.no, &guard.yes), both(&otherwise.no, &guard.no)),
            }
        }
        Expr::BinOp(op @ (BinOp::And | BinOp::Or), a, b) => {
            let a = collect(program, a, scope, positive, calls, out);
            let b = collect(program, b, scope, positive, calls, out);
            if (*op == BinOp::And) == positive {
                Branches {
                    yes: both(&a.yes, &b.yes),
                    no: either(a.no, b.no),
                }
            } else {
                Branches {
                    no: both(&a.no, &b.no),
                    yes: either(a.yes, b.yes),
                }
            }
        }
        Expr::UnOp(UnOp::Not, e) => collect(program, e, scope, !positive, calls, out),
        Expr::BinOp(op, a, b) if op.comparison(positive).is_some() => {
            let sides = [a, b].map(|side| pieces(program, side, scope, calls, out));
            compare_pieces(sides, *op, positive, out)
        }
        _ => Branches::default(),
    }
}

fn integer_params(law: &TheoremDecl) -> Bindings {
    let mut scope = Bindings::new();
    for (name, ty) in &law.params {
        if *ty == Type::Int {
            scope.insert(name.clone(), Expr::Var(name.clone()));
        }
    }
    scope
}

// Give the sampler a starting point inside simple "when" bounds. Never
// substitute these suggestions for universal parameters in a proof.
pub(super) fn starting_values(program: &Program, law: &TheoremDecl) -> Bindings {
    if law.preconds.is_empty() {
        return Bindings::new();
    }
    let params = integer_params(law);
    let scope = Scope::Inputs(&params);
    let mut calls = MAX_CALLS_PER_SIDE;
    let mut tests = Vec::new();
    for pre in &law.preconds {
        collect(program, pre, &scope, true, &mut calls, &mut tests);
    }
    let mut pending = Vec::new();
    for test in tests {
        test.suggest(true, &mut pending);
    }
    first(&choices(program, pending, Bindings::new()))
}

fn first(pool: &Choices) -> Bindings {
    pool.iter()
        .map(|(name, values)| (name.clone(), values[0].clone()))
        .collect()
}

pub(super) enum Purpose {
    Witness,
    Sample,
}

impl Branches {
    fn for_result(self, value: bool) -> Paths {
        if value {
            self.yes
        } else {
            self.no
        }
    }
}

fn goal_paths(
    program: &Program,
    law: &TheoremDecl,
    purpose: &Purpose,
    left: Branches,
    right: Branches,
) -> Paths {
    // To refute equality, try both ways the predicates could disagree.
    // To refute inequality, try both ways they could agree.
    let different = matches!(purpose, Purpose::Witness) || law.op == GoalOp::Eq;
    if let Expr::Bool(value) = law.lhs {
        return right.for_result(value != different);
    }
    if let Expr::Bool(value) = law.rhs {
        return left.for_result(value != different);
    }
    let predicate = |expr: &Expr| match expr {
        Expr::Call { func_idx, .. } => program.functions[*func_idx].ret_ty == Type::Bool,
        Expr::BinOp(op, ..) => {
            op.comparison(true).is_some() || matches!(op, BinOp::And | BinOp::Or)
        }
        Expr::UnOp(UnOp::Not, _) => true,
        _ => false,
    };
    let boolean_outputs = law
        .pointwise
        .is_some_and(|sig| program.fn_types[sig].1 == Type::Bool);
    if !boolean_outputs && !predicate(&law.lhs) && !predicate(&law.rhs) {
        return left.yes.into_iter().chain(right.yes).collect();
    }
    if different {
        either(both(&left.yes, &right.no), both(&left.no, &right.yes))
    } else {
        either(both(&left.yes, &right.yes), both(&left.no, &right.no))
    }
}

// Before input inference the law has outer parameters followed by the shared
// function inputs. Resolve dependencies before a hint becomes a witness.
pub(super) fn hints(program: &Program, law: &TheoremDecl, purpose: Purpose) -> Hints {
    // Ordinary laws can also use literal cutoffs to find counterexamples.
    let arity = law
        .pointwise
        .map_or(law.params.len(), |sig| program.fn_types[sig].0.len());
    if arity == 0 || !law.params.iter().any(|(_, ty)| *ty == Type::Int) {
        return Hints::default();
    }
    let (outer, inputs) = law.params.split_at(law.params.len() - arity);
    let bindings = integer_params(law);
    let params = Scope::Inputs(&bindings);
    let mut tests = Vec::new();
    let [left, right] = [&law.lhs, &law.rhs].map(|side| {
        let mut calls = MAX_CALLS_PER_SIDE;
        collect(program, side, &params, true, &mut calls, &mut tests)
    });
    let mut paths = goal_paths(program, law, &purpose, left, right);
    let mut scope = Bindings::new();
    for (name, _) in outer {
        if let Some(value) = bindings.get(name) {
            scope.insert(name.clone(), value.clone());
        }
    }
    let resolve = |pending: Vec<Cutoff>| {
        let pending = pending
            .into_iter()
            .filter(|c| inputs.iter().any(|(name, _)| *name == c.input))
            .collect();
        choices(program, pending, scope.clone())
    };
    let mut pending = Vec::new();
    for test in &tests {
        test.suggest(true, &mut pending);
    }
    let choices = resolve(pending);
    let mut groups = Vec::new();
    if law.pointwise.is_some() && !tests.is_empty() {
        if !choices.is_empty() {
            groups.push(first(&choices));
        }
        for path in &paths {
            let mut pending = Vec::new();
            for &(index, result) in path {
                tests[index].suggest(result, &mut pending);
            }
            let group = first(&resolve(pending));
            if !group.is_empty() && !groups.contains(&group) {
                groups.push(group);
            }
        }
    }

    // A counterexample may pick a single allowed parameter value. A proof
    // must keep the parameters symbolic, even if a sample would work.
    let mut sides = [&law.lhs, &law.rhs].map(|side| {
        let mut calls = MAX_CALLS_PER_SIDE;
        pieces(program, side, &params, &mut calls, &mut tests)
    });
    let witness = matches!(purpose, Purpose::Witness);
    if witness {
        // The solver tries left < right first for !=. Prefer input = parameter
        // + 1, just like the ordinary input candidates.
        debug_assert_eq!(law.op, GoalOp::Ne);
        sides.reverse();
    }
    let mut outputs = compare_pieces(sides, law.op.into(), true, &mut tests).for_result(witness);
    let defaults_first = paths.is_empty() || (law.pointwise.is_none() && !outputs.is_empty());
    if matches!(purpose, Purpose::Sample) {
        let mut calls = MAX_CALLS_PER_SIDE;
        for pre in &law.preconds {
            let required = collect(program, pre, &params, true, &mut calls, &mut tests);
            if !outputs.is_empty() {
                outputs = both(&outputs, &required.yes);
            }
            paths = both(&paths, &required.yes);
        }
        scope.clear();
    }
    // Keep guard-only suggestions for branches with unsupported arithmetic.
    let mut available = MAX_PATHS;
    for path in outputs.into_iter().chain(paths.into_iter().take(MAX_PATHS)) {
        if let Some(joint) = linear::suggest(program, &tests, &path, &scope) {
            if !groups.contains(&joint) {
                groups.push(joint);
                available -= 1;
                if available == 0 {
                    break;
                }
            }
        }
    }
    Hints {
        choices,
        groups,
        defaults_first,
    }
}

fn choices(program: &Program, mut pending: Vec<Cutoff>, mut scope: Bindings) -> Choices {
    let mut hints = Choices::new();
    loop {
        let before = scope.len();
        pending.retain(|c| {
            let Some(bound) = expand(program, &c.bound, &Scope::Inputs(&scope), &mut |_, _| None)
            else {
                return true;
            };
            let choices = hints.entry(c.input.clone()).or_default();
            for step in [c.step, 0, 1, -1] {
                if let Some(value) = offset(&bound, step) {
                    if !choices.contains(&value) {
                        choices.push(value);
                    }
                }
            }
            scope
                .entry(c.input.clone())
                .or_insert_with(|| choices[0].clone());
            false
        });
        if scope.len() == before || pending.is_empty() {
            return hints;
        }
    }
}
