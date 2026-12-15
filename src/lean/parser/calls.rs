//! Check input contracts on the paths where each function or callback runs.
use std::collections::{HashMap, HashSet};

use super::{refinement_goals, BuildCtx};
use crate::lean::ast::*;
use crate::lean::prover::{fold_match, subst_map};

// Keep callback arguments and guards in the helper's scope until the caller
// supplies the function. Forwarding a callback preserves its call sites.
#[derive(Clone)]
pub(super) struct Site {
    source: usize,
    order: InputOrder,
    param_types: Vec<Type>,
    call: Invocation,
}

#[derive(Clone, PartialEq)]
struct Invocation {
    parameter: String,
    path: Vec<Expr>,
    step_inputs: Vec<(String, Type)>,
    args: Vec<Expr>,
}

struct Obligation {
    callee: String,
    condition: String,
    path: Vec<Expr>,
    step_inputs: Vec<(String, Type)>,
    predicate: Expr,
}

// Instantiate fields while the parser can still intern nested types such
// as Option<T>. The later proof walk only reads the resolved types.
pub(super) fn specialize(ctx: &mut BuildCtx, index: usize, args: &[Type]) -> Result<(), String> {
    let Some(sites) = ctx.callback_calls.get(&index) else {
        return Ok(());
    };
    let key = (index, args.to_vec());
    if ctx.callback_instances.contains_key(&key) {
        return Ok(());
    }
    let mut sites = sites.clone();
    for site in &mut sites {
        // Each member declares its own type names and order.
        let subst = ctx.functions[site.source]
            .type_params
            .iter()
            .copied()
            .zip(site.order.types.iter().map(|&i| args[i]))
            .collect();
        for ty in &mut site.param_types {
            *ty = ctx.subst_type(*ty, &subst);
        }
        let call = &mut site.call;
        for (_, ty) in &mut call.step_inputs {
            *ty = ctx.subst_type(*ty, &subst);
        }
        for expr in call.path.iter_mut().chain(&mut call.args) {
            super::walk(expr, &mut |node| {
                ctx.subst_node_types(node, &subst);
                Ok(())
            })?;
        }
    }
    ctx.callback_instances.insert(key, sites);
    Ok(())
}

// Generated is_* and check_* accept arbitrary inputs, even if no function
// in this program mentions the refinement.
pub(super) fn check_validator(ctx: &mut BuildCtx, decl: &RefinementDecl) -> Result<(), String> {
    let mut calls = Vec::new();
    Scope::default().visit(ctx, &decl.pred, &mut calls)?;
    let mut params = decl.index_params.clone();
    params.push((decl.var_name.clone(), decl.base_ty));
    generate(
        &mut ctx.thm_names,
        &mut ctx.theorems,
        &decl.name,
        &decl.type_params,
        &params,
        calls,
    );
    Ok(())
}

pub(super) fn check_function(ctx: &mut BuildCtx, index: usize) -> Result<(), String> {
    let f = &ctx.functions[index];
    if matches!(f.ret_ty, Type::OnceFn(_)) && !matches!(f.body, FuncBody::Expr(Expr::Lambda { .. })) {
        return Err(format!("return a single-use callback directly from '{}' with 'input => expression'", f.name));
    }
    let mut scope = Scope {
        owner: Some(index),
        ..Scope::default()
    };
    let mut calls = Vec::new();
    for input in &f.preconditions {
        scope.assume(ctx, &input.predicate, &mut calls)?;
    }
    if let Recursion::Measured(measure) = &f.recursion {
        scope.visit(ctx, measure, &mut calls)?;
    }
    let folded;
    match &f.body {
        FuncBody::Expr(body) => {
            scope.link_recursive_calls = f.is_recursive();
            scope.visit(ctx, body, &mut calls)?;
        }
        FuncBody::Fold { .. } => {
            folded = fold_match(index, f, &ctx.type_apps);
            scope.visit(ctx, &folded, &mut calls)?;
        }
        FuncBody::Bend { cond, base, step, .. } => {
            scope.branches(ctx, cond, base, step, &mut calls)?;
        }
    }
    if !scope.invocations.is_empty() {
        let sites = scope
            .invocations
            .into_iter()
            .map(|call| Site {
                source: index,
                order: InputOrder::identity(f),
                param_types: f.params.iter().map(|(_, ty)| *ty).collect(),
                call,
            })
            .collect();
        ctx.callback_calls.insert(index, sites);
    }
    generate(
        &mut ctx.thm_names,
        &mut ctx.theorems,
        &f.name,
        &f.type_params,
        &f.params,
        calls,
    );
    // Mutual groups wait until all members have recorded their call sites.
    if scope.link_recursive_calls && !matches!(f.recursion, Recursion::Mutual { .. }) {
        link_recursive(ctx, &[index])?;
    }
    Ok(())
}

fn callbacks(f: &FuncDecl) -> impl Iterator<Item = (usize, &String)> {
    f.params.iter().enumerate().filter_map(|(i, (name, ty))| {
        matches!(ty, Type::Fn(_) | Type::OnceFn(_)).then_some((i, name))
    })
}

#[derive(Clone, PartialEq, Eq, Hash)]
enum Callback {
    Parameter(usize), // Position among callback inputs only.
    Fixed(Box<Rule>),
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct Rule {
    expr: Expr,
    captures: Vec<(String, Type)>,
    guards: Vec<Expr>,
}

#[derive(Clone, Default)]
struct CreationScope {
    locals: HashMap<String, Type>,
    guards: Vec<Expr>,
}

impl CreationScope {
    fn bind(&mut self, name: &str, ty: Type, outer: &mut HashMap<String, Expr>) {
        if let Some(old_ty) = self.locals.insert(name.to_owned(), ty) {
            // The right sides of parallel bindings both see the outer names.
            let old = format!("{name}#{}", self.locals.len());
            self.locals.insert(old.clone(), old_ty);
            outer.insert(name.to_owned(), Expr::Var(old));
        }
    }

    fn extend(&self, bindings: &[(&str, Type, Option<&Expr>)]) -> Self {
        let mut inner = self.clone();
        let mut outer = HashMap::new();
        for &(name, ty, _) in bindings {
            inner.bind(name, ty, &mut outer);
        }
        if !outer.is_empty() {
            for g in &mut inner.guards {
                *g = subst_map(g, &outer);
            }
        }
        for &(name, ty, value) in bindings {
            if let Some(value) = value.filter(|_| !matches!(ty, Type::Fn(_) | Type::OnceFn(_))) {
                inner.guards.push(Expr::BinOp(
                    BinOp::Eq,
                    Box::new(Expr::Var(name.to_owned())),
                    Box::new(subst_map(value, &outer)),
                ));
            }
        }
        inner
    }

    fn assume(&mut self, guard: Expr) {
        if let Expr::BinOp(BinOp::And, left, right) = guard {
            self.assume(*left);
            self.assume(*right);
        } else {
            self.guards.push(guard);
        }
    }

    fn rule(&self, ctx: &BuildCtx, expr: &Expr) -> Result<Rule, String> {
        let mut captures = Vec::new();
        if matches!(expr, Expr::Lambda { .. }) {
            let markers = self.locals.keys()
                .map(|n| (n.clone(), Expr::Var(format!("$capture.{n}"))))
                .collect();
            super::walk(&mut subst_map(expr, &markers), &mut |node| {
                if let Expr::Var(n) = node {
                    if let Some(name) = n.strip_prefix("$capture.") {
                        let input = (name.to_owned(), self.locals[name]);
                        if !captures.contains(&input) {
                            captures.push(input);
                        }
                    }
                }
                Ok(())
            })?;
        }
        // A local such as "last = amount + 10" needs the guard on amount
        // as well. Keep the equations separate so long chains stay linear.
        let mut guards = Vec::new();
        let mut pending = self.guards.iter().filter_map(|guard| {
            let inputs = guard.first_order_inputs(&ctx.functions)?;
            inputs.iter().all(|n| self.locals.get(*n).is_some_and(|&ty| ctx.reusable_value(ty)))
                .then_some((guard, inputs))
        }).collect::<Vec<_>>();
        let mut needed: HashSet<_> = captures.iter().map(|(n, _)| n.clone()).collect();
        loop {
            let count = needed.len();
            pending.retain(|(guard, inputs)| {
                if !inputs.iter().any(|n| needed.contains(*n)) {
                    return true;
                }
                for &n in inputs {
                    if needed.insert(n.to_owned()) {
                        captures.push((n.to_owned(), self.locals[n]));
                    }
                }
                guards.push((*guard).clone());
                false
            });
            if needed.len() == count {
                break;
            }
        }
        Ok(Rule { expr: expr.clone(), captures, guards })
    }

    fn visit(
        &self,
        ctx: &BuildCtx,
        expr: &mut Expr,
        call: &mut impl FnMut(&Self, &Expr) -> Result<(), String>,
    ) -> Result<(), String> {
        match expr {
            Expr::If { cond, then_br, else_br } => {
                self.visit(ctx, cond, call)?;
                for (branch, expected) in [(then_br, true), (else_br, false)] {
                    let mut inner = self.clone();
                    inner.assume(Scope::default().condition(cond, expected));
                    inner.visit(ctx, branch, call)?;
                }
            }
            Expr::Match { scrutinee, scrut_type_args, arms, .. } => {
                self.visit(ctx, scrutinee, call)?;
                for arm in arms {
                    if let Pattern::Ctor { data_idx, ctor_idx, bindings } = &arm.pattern {
                        let ctor = &ctx.types[*data_idx].constructors[*ctor_idx];
                        let locals = bindings.iter().zip(ctor.fields_for(scrut_type_args))
                            .map(|(n, (_, ty))| (n.as_str(), ty, None)).collect::<Vec<_>>();
                        self.extend(&locals).visit(ctx, &mut arm.body, call)?;
                    } else {
                        self.visit(ctx, &mut arm.body, call)?;
                    }
                }
            }
            Expr::Let { name, ty, value, body } => {
                self.visit(ctx, value, call)?;
                self.extend(&[(name, *ty, Some(value))]).visit(ctx, body, call)?;
            }
            Expr::ParLet { name1, name2, types, val1, val2, body } => {
                self.visit(ctx, val1, call)?;
                self.visit(ctx, val2, call)?;
                self.extend(&[(name1, types.0, Some(val1)), (name2, types.1, Some(val2))])
                    .visit(ctx, body, call)?;
            }
            Expr::Lambda { params, body, .. } => {
                let locals = params.iter().map(|(n, ty)| (n.as_str(), *ty, None)).collect::<Vec<_>>();
                self.extend(&locals).visit(ctx, body, call)?;
            }
            _ => super::children(expr, &mut |child| self.visit(ctx, child, call))?,
        }
        if matches!(expr, Expr::Call { .. }) {
            call(self, expr)?;
        }
        Ok(())
    }
}

#[derive(Clone, PartialEq)]
struct InputOrder {
    types: Vec<usize>,
    callbacks: Vec<Callback>,
}

impl InputOrder {
    fn identity(f: &FuncDecl) -> Self {
        Self {
            types: (0..f.type_params.len()).collect(),
            callbacks: (0..callbacks(f).count()).map(Callback::Parameter).collect(),
        }
    }

    fn for_call(
        ctx: &BuildCtx,
        caller: &FuncDecl,
        target: &FuncDecl,
        type_args: &[Type],
        args: &[Expr],
        markers: &HashMap<String, Expr>,
        scope: &CreationScope,
    ) -> Result<Self, String> {
        let mut forwarded = Vec::new();
        for (i, name) in callbacks(target) {
            let callback = match &args[i] {
                Expr::FuncRef(index) if ctx.functions[*index].is_io => {
                    return Err(format!("recursive callback '{name}' must use a pure function"));
                }
                arg @ (Expr::FuncRef(_) | Expr::Lambda { .. }) => {
                    Callback::Fixed(Box::new(scope.rule(ctx, arg)?))
                }
                arg => {
                    let Some(slot) = callbacks(caller).position(|(_, n)| arg == &markers[n]) else {
                        return Err(format!(
                            "recursive call to '{}' needs a callback parameter, a named function or an inline rule for '{name}'",
                            target.name
                        ));
                    };
                    Callback::Parameter(slot)
                }
            };
            forwarded.push(callback);
        }

        let changed_type = || {
            format!(
                "recursive call to '{}' must keep the same type arguments",
                target.name
            )
        };
        if caller.type_params.len() != type_args.len() {
            return Err(changed_type());
        }
        let mut types = Vec::new();
        for &arg in type_args {
            let position = caller
                .type_params
                .iter()
                .position(|&v| arg == Type::TypeVar(v));
            let slot = position
                .filter(|p| !types.contains(p))
                .ok_or_else(changed_type)?;
            types.push(slot);
        }
        Ok(Self {
            types,
            callbacks: forwarded,
        })
    }

    fn through(
        &self,
        next: &Self,
        ctx: &mut BuildCtx,
        caller: usize,
        target: usize,
    ) -> Result<Self, String> {
        let mut callbacks = next.callbacks.clone();
        for callback in &mut callbacks {
            if let Callback::Parameter(i) = callback {
                *callback = self.callbacks[*i].clone();
            }
        }
        // An inline rule travels with its types. Mutual functions can rename
        // and reorder the type parameters used in the rule's signature or body.
        let from = &ctx.functions[caller].type_params;
        let to = &ctx.functions[target].type_params;
        if caller != target && !to.is_empty() {
            let subst = next.types.iter().zip(to)
                .map(|(&i, &v)| (from[i], Type::TypeVar(v)))
                .collect();
            for callback in &mut callbacks {
                if let Callback::Fixed(rule) = callback {
                    for (_, ty) in &mut rule.captures {
                        *ty = ctx.subst_type(*ty, &subst);
                    }
                    for expr in std::iter::once(&mut rule.expr).chain(&mut rule.guards) {
                        super::walk(expr, &mut |node| {
                            ctx.subst_node_types(node, &subst);
                            Ok(())
                        })?;
                    }
                }
            }
        }
        Ok(Self {
            types: next.types.iter().map(|&i| self.types[i]).collect(),
            callbacks,
        })
    }

    fn link_sites(
        &self,
        ctx: &BuildCtx,
        index: usize,
        direct: &[Site],
        forwarded: &mut Vec<Site>,
        checks: &mut Vec<Obligation>,
    ) -> Result<(), String> {
        for site in direct {
            let mut call = site.call.clone();
            let mut scope = Scope {
                path: call.path,
                step_inputs: call.step_inputs,
                ..Scope::default()
            };
            let mut fixed = HashMap::new();
            for ((_, name), callback) in callbacks(&ctx.functions[index]).zip(&self.callbacks) {
                let Callback::Fixed(rule) = callback else { continue };
                // A captured amount belongs to an earlier step, even if the
                // current step binds an amount with the same name.
                let mut inputs = HashMap::new();
                for (local, ty) in &rule.captures {
                    let label = format!("previous.{name}.{local}");
                    inputs.insert(local.clone(), scope.fresh_input(&label, *ty));
                }
                scope.path.extend(rule.guards.iter().map(|g| subst_map(g, &inputs)));
                fixed.insert(name.clone(), subst_map(&rule.expr, &inputs));
            }
            if !fixed.is_empty() {
                for expr in scope.path.iter_mut().chain(&mut call.args) {
                    *expr = subst_map(expr, &fixed);
                }
            }
            // A fixed rule must be safe even without an outside caller.
            // Check it in the declaring function's own generic scope.
            let pending = if let Some(rule) = fixed.get(&call.parameter) {
                scope.invoke(ctx, rule, call.args, checks)?;
                scope.invocations
            } else {
                call.path = scope.path;
                call.step_inputs = scope.step_inputs;
                vec![call]
            };
            forwarded.extend(pending.into_iter().map(|call| Site {
                source: index,
                order: self.clone(),
                param_types: site.param_types.clone(),
                call,
            }));
        }
        Ok(())
    }
}

// Each step can select only a parameter or a fixed rule from the source.
// A later visit with a different assignment needs a separate check.
pub(super) fn link_recursive(ctx: &mut BuildCtx, group: &[usize]) -> Result<(), String> {
    if !group
        .iter()
        .any(|&i| callbacks(&ctx.functions[i]).next().is_some())
    {
        return Ok(());
    }
    let mut edges = HashMap::new();
    for &index in group {
        let f = &ctx.functions[index];
        let FuncBody::Expr(body) = &f.body else {
            unreachable!()
        };
        let mut next = Vec::new();
        let markers = callbacks(f)
            .map(|(_, n)| (n.clone(), Expr::Var(format!("$callback.{n}"))))
            .collect();
        let mut scope = CreationScope::default();
        scope.locals.extend(f.params.iter().cloned());
        for input in &f.preconditions {
            scope.assume(Scope::default().condition(&input.predicate, true));
        }
        scope.visit(ctx, &mut subst_map(body, &markers), &mut |scope, node| {
            let Expr::Call {
                func_idx,
                args,
                type_args,
            } = node
            else {
                return Ok(());
            };
            if !group.contains(func_idx) {
                return Ok(());
            }
            let target = &ctx.functions[*func_idx];
            if callbacks(target).next().is_none() {
                return Ok(());
            }
            let order = InputOrder::for_call(ctx, f, target, type_args, args, &markers, scope)?;
            next.push((*func_idx, order));
            Ok(())
        })?;
        edges.insert(index, next);
    }

    let mut linked = HashMap::new();
    let mut known = HashMap::new();
    for &entry in group {
        let mut pending = vec![(entry, InputOrder::identity(&ctx.functions[entry]))];
        let mut type_orders = HashMap::new();
        let mut seen = HashSet::new();
        let mut sites = Vec::new();
        while let Some((index, order)) = pending.pop() {
            let types = type_orders
                .entry(index)
                .or_insert_with(|| order.types.clone());
            if *types != order.types {
                return Err(format!(
                    "inconsistent type arguments for '{}'. Forward the same types on every path from '{}'",
                    ctx.functions[index].name, ctx.functions[entry].name
                ));
            }
            if !seen.insert((index, order.callbacks.clone())) {
                continue;
            }
            for (target, edge) in &edges[&index] {
                pending.push((*target, order.through(edge, ctx, index, *target)?));
            }
            if let Some(direct) = ctx.callback_calls.get(&index) {
                let checks = known.entry(index).or_default();
                order.link_sites(ctx, index, direct, &mut sites, checks)?;
            }
        }
        if !sites.is_empty() {
            linked.insert(entry, sites);
        }
    }
    for &index in group {
        if let Some(calls) = known.remove(&index) {
            let f = &ctx.functions[index];
            generate(
                &mut ctx.thm_names,
                &mut ctx.theorems,
                &f.name,
                &f.type_params,
                &f.params,
                calls,
            );
        }
    }
    ctx.callback_calls.extend(linked);
    Ok(())
}

// A program law compares the outputs at shared, arbitrary inputs. Lower
// before checking calls so both functions must meet their input contracts.
fn compare_outputs(law: &mut TheoremDecl, inputs: &[Type]) {
    let args: Vec<_> = inputs.iter().enumerate().map(|(i, &ty)| {
        // Dots cannot occur in a source identifier, even inside a lambda.
        let name = format!("input.{}", i + 1);
        law.params.push((name.clone(), ty));
        Expr::Var(name)
    }).collect();
    let apply = |expr: &mut Expr| {
        *expr = match expr {
            Expr::FuncRef(index) => Expr::Call {
                func_idx: *index,
                type_args: Vec::new(),
                args: args.clone(),
            },
            _ => Expr::Apply { callee: Box::new(expr.clone()), args: args.clone() },
        };
    };
    apply(&mut law.lhs);
    apply(&mut law.rhs);
    if let ProofStrategy::Calc(steps) = &mut law.proof.strategy {
        for step in steps {
            apply(step);
        }
    }
}

// Detached proofs can add witnesses and reorder claims. Insert each input
// check before its claim, preserving the references in explicit 'using' lists.
pub(super) fn check_claims(ctx: &mut BuildCtx) -> Result<(), String> {
    let mut positions = Vec::new();
    for mut law in std::mem::take(&mut ctx.theorems) {
        if let Some(sig) = law.pointwise {
            compare_outputs(&mut law, &ctx.fn_types[sig].0);
        }
        // A detached calculation can introduce calls even in a generated proof.
        let has_script = matches!(law.proof.strategy, ProofStrategy::Calc(_));
        if law.call_context.is_none() || has_script {
            let calls = proof_calls(ctx, &mut law)?;
            generate(
                &mut ctx.thm_names,
                &mut ctx.theorems,
                &law.name,
                &law.type_params,
                &law.params,
                calls,
            );
        }
        for index in &mut law.proof.using {
            *index = positions[*index];
        }
        positions.push(ctx.theorems.len());
        ctx.thm_names.insert(law.name.clone(), ctx.theorems.len());
        ctx.theorems.push(law);
    }
    Ok(())
}

fn generate(
    names: &mut HashMap<String, usize>,
    checked: &mut Vec<TheoremDecl>,
    owner: &str,
    type_params: &[usize],
    params: &[(String, Type)],
    calls: Vec<Obligation>,
) {
    for (i, call) in calls.into_iter().enumerate() {
        let base = format!("{owner}_calls_{}_{}", call.callee, i + 1);
        let mut context = format!(
            "Check the call to '{}' in '{owner}'.\n  {}",
            call.callee, call.condition
        );
        if !call.step_inputs.is_empty() {
            context.push_str("\n  Bean checks this step independently. The program may never reach it from the given inputs.");
        }
        let mut suffix = 1;
        for (op, lhs, rhs) in refinement_goals(call.predicate) {
            let mut name = base.clone();
            while names.contains_key(&name) {
                suffix += 1;
                name = format!("{base}_{suffix}");
            }
            names.insert(name.clone(), checked.len());
            checked.push(TheoremDecl {
                name,
                pointwise: None,
                call_context: Some(context.clone()),
                is_law: false,
                type_params: type_params.to_vec(),
                params: params.iter().chain(&call.step_inputs).cloned().collect(),
                existentials: Vec::new(),
                preconds: call.path.clone(),
                op,
                lhs,
                rhs,
                proof: ProofScript {
                    strategy: ProofStrategy::Auto,
                    using: Vec::new(),
                },
            });
        }
    }
}

fn proof_calls(ctx: &BuildCtx, law: &mut TheoremDecl) -> Result<Vec<Obligation>, String> {
    let mut calls = Vec::new();
    let mut scope = Scope::default();
    for condition in &law.preconds {
        scope.assume(ctx, condition, &mut calls)?;
    }
    let mut strategy = &law.proof.strategy;
    for ex in &law.existentials {
        let ProofStrategy::Witness { witness, inner } = strategy else {
            // The prover will report the missing witness.
            return Ok(calls);
        };
        scope.visit(ctx, witness, &mut calls)?;
        scope.witnesses.insert(ex.name.clone(), witness.clone());
        for (_, lhs, rhs) in &ex.requirements {
            scope.visit(ctx, lhs, &mut calls)?;
            scope.visit(ctx, rhs, &mut calls)?;
        }
        strategy = inner;
    }
    scope.visit(ctx, &law.lhs, &mut calls)?;
    scope.visit(ctx, &law.rhs, &mut calls)?;
    if let ProofStrategy::Calc(steps) = strategy {
        for step in steps {
            scope.visit(ctx, step, &mut calls)?;
        }
    }
    // A stated assumption can discharge the very same predicate only after
    // calls in that assumption have been checked.
    calls.retain(|call| {
        !law.preconds.contains(&call.predicate) || !call.path.contains(&call.predicate)
    });
    // The prover and kernel use comparisons, including for bare Boolean guards.
    law.preconds = scope.path;
    Ok(calls)
}

#[derive(Default)]
struct Scope<'a> {
    owner: Option<usize>,
    link_recursive_calls: bool,
    path: Vec<Expr>,
    step_inputs: Vec<(String, Type)>,
    witnesses: HashMap<String, Expr>,
    bindings: Vec<&'a Expr>,
    arguments: HashMap<String, Expr>,
    invocations: Vec<Invocation>,
}

impl<'a> Scope<'a> {
    fn assume(
        &mut self,
        ctx: &BuildCtx,
        condition: &'a Expr,
        out: &mut Vec<Obligation>,
    ) -> Result<(), String> {
        // Only earlier guards can justify calls in the next guard.
        self.visit(ctx, condition, out)?;
        self.path.push(self.condition(condition, true));
        Ok(())
    }

    // Preserve lexical scope without expanding a chain of local definitions.
    fn local(&self, value: &Expr) -> Expr {
        let value = if self.witnesses.is_empty() {
            value.clone()
        } else {
            subst_map(value, &self.witnesses)
        };
        let scoped = self
            .bindings
            .iter()
            .rev()
            .fold(value, |body, binding| match binding {
                Expr::Let {
                    ty, name, value, ..
                } => Expr::Let {
                    ty: *ty,
                    name: name.clone(),
                    value: value.clone(),
                    body: Box::new(body),
                },
                Expr::ParLet {
                    types,
                    name1,
                    val1,
                    name2,
                    val2,
                    ..
                } => Expr::ParLet {
                    types: *types,
                    name1: name1.clone(),
                    val1: val1.clone(),
                    name2: name2.clone(),
                    val2: val2.clone(),
                    body: Box::new(body),
                },
                _ => unreachable!("only let expressions introduce bindings"),
            });
        if self.arguments.is_empty() {
            scoped
        } else {
            subst_map(&scoped, &self.arguments)
        }
    }

    fn require(
        &self,
        callee: &FuncDecl,
        actual: &HashMap<String, Expr>,
        out: &mut Vec<Obligation>,
    ) {
        for input in &callee.preconditions {
            let predicate = subst_map(&input.predicate, actual);
            if out
                .iter()
                .any(|c| c.callee == callee.name && c.path == self.path && c.predicate == predicate)
            {
                continue;
            }
            out.push(Obligation {
                callee: callee.name.clone(),
                condition: input.description.clone(),
                path: self.path.clone(),
                step_inputs: self.step_inputs.clone(),
                predicate,
            });
        }
    }

    fn nested(&self) -> Scope<'a> {
        Scope {
            owner: self.owner,
            link_recursive_calls: self.link_recursive_calls,
            path: self.path.clone(),
            step_inputs: self.step_inputs.clone(),
            ..Scope::default()
        }
    }

    fn lexical_scope(&self) -> Scope<'a> {
        Scope {
            bindings: self.bindings.clone(),
            arguments: self.arguments.clone(),
            witnesses: self.witnesses.clone(),
            ..self.nested()
        }
    }

    fn fresh_input(&mut self, label: &str, ty: Type) -> Expr {
        let mut fresh = label.to_owned();
        let mut suffix = 1;
        while self.step_inputs.iter().any(|(n, _)| n == &fresh) {
            suffix += 1;
            fresh = format!("{label}#{suffix}");
        }
        self.step_inputs.push((fresh.clone(), ty));
        Expr::Var(fresh)
    }

    // Recursive helpers may reach different inputs after the first call.
    // Quantify over the step inputs under the helper's guards. Qualified
    // names such as 'visit.n' cannot collide with source variables.
    fn callback_inputs(
        &mut self,
        entry: &FuncDecl,
        callee: &FuncDecl,
        site: &Site,
        actual: &HashMap<String, Expr>,
    ) -> Result<(usize, Vec<Expr>), String> {
        let call = &site.call;
        // A peer may rename callbacks and move the non-callback parameters.
        // Substitute directly in its scope to avoid capturing local names.
        let mut values = actual.clone();
        let mut argument = None;
        let inputs: Vec<_> = callbacks(entry).collect();
        for ((_, from), callback) in callbacks(callee).zip(&site.order.callbacks) {
            // Fixed rules were substituted when linking the group.
            let Callback::Parameter(slot) = callback else { continue };
            let (i, to) = inputs[*slot];
            if from == &call.parameter {
                argument = Some(i);
            }
            if from != to {
                values.insert(from.clone(), actual[to].clone());
            }
        }
        let Some(argument) = argument else {
            return Err(format!(
                "cannot resolve callback '{}' in '{}'",
                call.parameter, callee.name
            ));
        };
        let mut bind = |name: &str, ty: Type, label: &str| {
            values.insert(name.to_owned(), self.fresh_input(label, ty));
        };
        if callee.is_recursive() {
            for (i, (name, ty)) in callee.params.iter().enumerate() {
                let changes = match &callee.body {
                    FuncBody::Fold { scrutinee, .. } => i == *scrutinee,
                    FuncBody::Bend { state_params, .. } => state_params.contains(&i),
                    FuncBody::Expr(_) => true,
                };
                if changes && !matches!(ty, Type::Fn(_) | Type::OnceFn(_)) {
                    bind(name, site.param_types[i], &format!("{}.{name}", callee.name));
                }
            }
        }
        for (name, ty) in &call.step_inputs {
            bind(name, *ty, name);
        }
        self.path
            .extend(call.path.iter().map(|p| subst_map(p, &values)));
        let inputs = call
            .args
            .iter()
            .map(|arg| subst_map(arg, &values))
            .collect();
        Ok((argument, inputs))
    }

    fn alias(&self, name: &str) -> Option<(usize, &'a Expr)> {
        self.bindings
            .iter()
            .copied()
            .enumerate()
            .rev()
            .find_map(|(i, binding)| {
                let value = match binding {
                    Expr::Let { name: n, value, .. } if n == name => value,
                    Expr::ParLet { name1, val1, .. } if name1 == name => val1,
                    Expr::ParLet { name2, val2, .. } if name2 == name => val2,
                    _ => return None,
                };
                Some((i, value.as_ref()))
            })
    }

    fn check_call(
        &mut self,
        ctx: &BuildCtx,
        callee: &FuncDecl,
        args: &'a [Expr],
        sites: &[Site],
        out: &mut Vec<Obligation>,
    ) -> Result<(), String> {
        if callee.preconditions.is_empty() && sites.is_empty() {
            return Ok(());
        }
        let actual = callee
            .params
            .iter()
            .zip(args)
            .map(|((name, _), arg)| (name.clone(), self.local(arg)))
            .collect();
        self.require(callee, &actual, out);
        for site in sites {
            let origin = &ctx.functions[site.source];
            let depth = self.path.len();
            let count = self.step_inputs.len();
            let (i, inputs) = self.callback_inputs(callee, origin, site, &actual)?;
            self.invoke(ctx, &args[i], inputs, out)?;
            self.path.truncate(depth);
            self.step_inputs.truncate(count);
        }
        Ok(())
    }

    fn invoke(
        &mut self,
        ctx: &BuildCtx,
        callback: &'a Expr,
        args: Vec<Expr>,
        out: &mut Vec<Obligation>,
    ) -> Result<(), String> {
        match callback {
            Expr::FuncRef(index) => {
                // These inputs already include their original lexical bindings.
                let mut nested = self.nested();
                let sites = ctx.callback_calls.get(index).map_or(&[][..], Vec::as_slice);
                nested.check_call(ctx, &ctx.functions[*index], &args, sites, out)?;
                self.invocations.extend(nested.invocations);
            }
            Expr::Var(name) => {
                // A local alias sees the scope before the binding was introduced.
                if let Some((i, value)) = self.alias(name) {
                    let later = self.bindings.split_off(i);
                    self.invoke(ctx, value, args, out)?;
                    self.bindings.extend(later);
                    return Ok(());
                }
                if let Some(value) = self.witnesses.get(name).or_else(|| {
                    self.arguments.get(name).filter(|_| name.starts_with("$arg"))
                }) {
                    let mut nested = self.nested();
                    nested.invoke(ctx, value, args, out)?;
                    self.invocations.extend(nested.invocations);
                    return Ok(());
                }
                let call = Invocation {
                    parameter: name.clone(),
                    path: self.path.clone(),
                    step_inputs: self.step_inputs.clone(),
                    args,
                };
                if !self.invocations.contains(&call) {
                    self.invocations.push(call);
                }
            }
            Expr::Let { body, .. } | Expr::ParLet { body, .. } => {
                // A callback passed to another callback keeps its local aliases.
                self.bindings.push(callback);
                self.invoke(ctx, body, args, out)?;
                self.bindings.pop();
            }
            Expr::Lambda { params, body, .. } => {
                // Keep callback inputs outside captured lets, even if a parameter
                // shadows a local name. '$' cannot appear in source identifiers.
                let mut nested = self.lexical_scope();
                let mut rename = HashMap::new();
                for ((name, _), arg) in params.iter().zip(args) {
                    let fresh = format!("$arg{}", nested.arguments.len());
                    nested.arguments.insert(fresh.clone(), arg);
                    rename.insert(name.clone(), Expr::Var(fresh));
                }
                let body = subst_map(body, &rename);
                nested.visit(ctx, &body, out)?;
                self.invocations.extend(nested.invocations);
            }
            Expr::Call { func_idx, args: captures, .. }
                if matches!(ctx.functions[*func_idx].ret_ty, Type::OnceFn(_)) =>
            {
                let factory = &ctx.functions[*func_idx];
                let FuncBody::Expr(closure @ Expr::Lambda { .. }) = &factory.body else {
                    return Err(format!("cannot resolve the callback returned by '{}'", factory.name));
                };
                // Factory parameters are bound at creation. The callback's own
                // arguments already have the scope of the later invocation.
                let mut nested = self.nested();
                for ((name, _), value) in factory.params.iter().zip(captures) {
                    nested.arguments.insert(name.clone(), self.local(value));
                }
                nested.invoke(ctx, closure, args, out)?;
                for call in nested.invocations {
                    let Some(i) = factory.params.iter().position(|(n, _)| n == &call.parameter) else {
                        return Err(format!("cannot resolve callback '{}' in '{}'", call.parameter, factory.name));
                    };
                    let mut caller = self.lexical_scope();
                    caller.path = call.path;
                    caller.step_inputs = call.step_inputs;
                    caller.invoke(ctx, &captures[i], call.args, out)?;
                    self.invocations.extend(caller.invocations);
                }
            }
            Expr::If {
                cond,
                then_br,
                else_br,
            } => {
                self.path.push(self.condition(cond, true));
                self.invoke(ctx, then_br, args.clone(), out)?;
                self.path.pop();
                self.path.push(self.condition(cond, false));
                self.invoke(ctx, else_br, args, out)?;
                self.path.pop();
            }
            _ => {
                return Err("cannot verify this callback's inputs. Pass a named function or an inline callback directly".into())
            }
        }
        Ok(())
    }

    fn branches(
        &mut self,
        ctx: &BuildCtx,
        cond: &'a Expr,
        yes: &'a Expr,
        no: &'a Expr,
        out: &mut Vec<Obligation>,
    ) -> Result<(), String> {
        self.visit(ctx, cond, out)?;
        for (branch, expected) in [(yes, true), (no, false)] {
            self.path.push(self.condition(cond, expected));
            self.visit(ctx, branch, out)?;
            self.path.pop();
        }
        Ok(())
    }

    fn check_forward(&self, f: &FuncDecl, index: usize, arg: &Expr) -> Result<(), String> {
        let (name, ty) = &f.params[index];
        if matches!(ty, Type::Fn(_) | Type::OnceFn(_))
            && (!matches!(arg, Expr::Var(n) if n == name) || self.alias(name).is_some())
        {
            return Err(format!(
                "recursive call to '{}' must forward callback '{name}' unchanged",
                f.name
            ));
        }
        Ok(())
    }

    fn visit_binding(
        &mut self,
        ctx: &BuildCtx,
        binding: &'a Expr,
        values: &[(&str, Type, &'a Expr)],
        body: &'a Expr,
        out: &mut Vec<Obligation>,
    ) -> Result<(), String> {
        let opaque = |ty: Type, value: &Expr| {
            !matches!(ty, Type::Fn(_) | Type::OnceFn(_))
                && (matches!(value, Expr::Fork { .. })
                    || matches!(value, Expr::Call { func_idx, .. } if ctx.functions[*func_idx].is_io))
        };
        if !values.iter().any(|(_, ty, value)| opaque(*ty, value)) {
            for &(_, _, value) in values {
                self.visit(ctx, value, out)?;
            }
            self.bindings.push(binding);
            self.visit(ctx, body, out)?;
            self.bindings.pop();
            return Ok(());
        }

        // Proofs cannot run effects or resume a bend frame. Check each
        // call's inputs and prove the continuation for any returned value.
        let mut nested = self.lexical_scope();
        let mut results = HashMap::new();
        let mut other = None;
        for &(name, ty, value) in values {
            if opaque(ty, value) {
                self.visit(ctx, value, out)?;
                let input = nested.fresh_input(&format!("result.{name}"), ty);
                results.insert(name.to_owned(), input);
            } else {
                other = Some((name, ty, value));
            }
        }
        let mut rest = subst_map(body, &results);
        if let Some((name, ty, value)) = other {
            rest = Expr::Let {
                name: name.to_owned(),
                ty,
                value: Box::new(value.clone()),
                body: Box::new(rest),
            };
        }
        nested.visit(ctx, &rest, out)?;
        self.invocations.extend(nested.invocations);
        Ok(())
    }

    fn visit(
        &mut self,
        ctx: &BuildCtx,
        expr: &'a Expr,
        out: &mut Vec<Obligation>,
    ) -> Result<(), String> {
        match expr {
            Expr::Call { func_idx, type_args, args } => {
                for arg in args {
                    self.visit(ctx, arg, out)?;
                }
                let callee = &ctx.functions[*func_idx];
                // Only expression bodies participate in link_recursive. Contracts
                // and implicit fold calls must keep their original callbacks.
                if !self.link_recursive_calls
                    && callee.is_recursive()
                    && self.owner == Some(*func_idx)
                {
                    for (i, arg) in args.iter().enumerate() {
                        self.check_forward(callee, i, arg)?;
                    }
                }
                // Peer callbacks are linked once the entire group has been checked.
                let peer = matches!(callee.recursion, Recursion::Mutual { first, last, .. }
                    if self.owner.is_some_and(|i| (first..=last).contains(&i)));
                let sites = if peer {
                    None
                } else {
                    ctx.callback_instances
                        .get(&(*func_idx, type_args.clone()))
                        .or_else(|| ctx.callback_calls.get(func_idx))
                };
                self.check_call(ctx, callee, args, sites.map_or(&[], Vec::as_slice), out)?;
            }
            Expr::Apply { callee, args } => {
                for arg in args {
                    self.visit(ctx, arg, out)?;
                }
                let inputs = args.iter().map(|v| self.local(v)).collect();
                self.invoke(ctx, callee, inputs, out)?;
            }
            Expr::If {
                cond,
                then_br,
                else_br,
            } => {
                self.branches(ctx, cond, then_br, else_br, out)?;
            }
            Expr::Fork { args } => {
                let f = &ctx.functions[self.owner.ok_or("fork outside a function")?];
                let FuncBody::Bend { state_params, .. } = &f.body else {
                    return Err("fork outside a bend block".into());
                };
                // A fork replaces the listed state and forwards the original
                // values of all other parameters, even under a shadowing let.
                let mut actual: HashMap<_, _> = f.params.iter()
                    .map(|(name, _)| (name.clone(), Expr::Var(name.clone())))
                    .collect();
                for (&i, arg) in state_params.iter().zip(args) {
                    self.visit(ctx, arg, out)?;
                    self.check_forward(f, i, arg)?;
                    actual.insert(f.params[i].0.clone(), self.local(arg));
                }
                self.require(f, &actual, out);
            }
            Expr::Print { value, body, .. } => {
                if let Some(value) = value {
                    self.visit(ctx, value, out)?;
                }
                self.visit(ctx, body, out)?;
            }
            Expr::Match { scrutinee, scrut_type_args, arms, .. } => {
                self.visit(ctx, scrutinee, out)?;
                for arm in arms {
                    let Pattern::Ctor { data_idx, ctor_idx, bindings } = &arm.pattern else {
                        self.visit(ctx, &arm.body, out)?;
                        continue;
                    };
                    let ctor = &ctx.types[*data_idx].constructors[*ctor_idx];
                    let mut nested = self.lexical_scope();
                    let mut rename = HashMap::new();
                    let mut fields = Vec::new();
                    for (name, (field, ty)) in bindings.iter().zip(ctor.fields_for(scrut_type_args)) {
                        let value = nested.fresh_input(&format!("{}.{field}", ctor.name), ty);
                        if name != "_" {
                            rename.insert(name.clone(), value.clone());
                        }
                        fields.push(value);
                    }
                    nested.path.push(Expr::BinOp(
                        BinOp::Eq,
                        Box::new(self.local(scrutinee)),
                        Box::new(Expr::Ctor {
                            data_idx: *data_idx,
                            ctor_idx: *ctor_idx,
                            type_args: scrut_type_args.clone(),
                            args: fields,
                        }),
                    ));
                    let body = subst_map(&arm.body, &rename);
                    nested.visit(ctx, &body, out)?;
                    // A stored callback was checked at construction. Only forward
                    // calls to the surrounding function's callback parameters.
                    self.invocations.extend(nested.invocations.into_iter().filter(|call| {
                        !rename.values().any(|v| matches!(v, Expr::Var(n) if *n == call.parameter))
                    }));
                }
            }
            Expr::Ctor { data_idx, ctor_idx, type_args, args } => {
                let ctor = &ctx.types[*data_idx].constructors[*ctor_idx];
                for (arg, (field, ty)) in args.iter().zip(ctor.fields_for(type_args)) {
                    self.visit(ctx, arg, out)?;
                    // A stored callback can escape to a caller with any input
                    // of its declared type. Prove its conditions before packing.
                    if let Type::OnceFn(sig) = ty {
                        let count = self.step_inputs.len();
                        let mut inputs = Vec::new();
                        for (i, &ty) in ctx.fn_types[sig].0.iter().enumerate() {
                            let label = format!("{}.{field}.arg{}", ctor.name, i + 1);
                            inputs.push(self.fresh_input(&label, ty));
                        }
                        self.invoke(ctx, arg, inputs, out)?;
                        self.step_inputs.truncate(count);
                    }
                }
            }
            Expr::BinOp(op, left, right) => {
                self.visit(ctx, left, out)?;
                self.visit(ctx, right, out)?;
                // Equality can close by reflexivity without evaluating either side.
                // Establish definedness before the expression reaches the prover.
                if matches!(op, BinOp::Div | BinOp::Mod)
                    && !matches!(right.as_ref(), Expr::Int(n) if *n != 0)
                {
                    let predicate = Expr::BinOp(
                        BinOp::Ne,
                        Box::new(self.local(right)),
                        Box::new(Expr::Int(0)),
                    );
                    out.push(Obligation {
                        callee: if *op == BinOp::Div { "division" } else { "remainder" }.into(),
                        condition: "The divisor must be nonzero on this path.".into(),
                        path: self.path.clone(),
                        step_inputs: self.step_inputs.clone(),
                        predicate,
                    });
                }
            }
            Expr::UnOp(_, arg) => self.visit(ctx, arg, out)?,
            Expr::Let { name, ty, value, body } => {
                self.visit_binding(ctx, expr, &[(name, *ty, value)], body, out)?;
            }
            Expr::ParLet { name1, name2, types, val1, val2, body } => {
                self.visit_binding(ctx, expr, &[(name1, types.0, val1), (name2, types.1, val2)], body, out)?;
            }
            Expr::Int(_) | Expr::Bool(_) | Expr::Var(_) | Expr::FuncRef(_) | Expr::Lambda { .. } => {}
        }
        Ok(())
    }

    fn condition(&self, expr: &Expr, expected: bool) -> Expr {
        use BinOp::*;
        if let Expr::UnOp(UnOp::Not, inner) = expr {
            return self.condition(inner, !expected);
        }
        if let Expr::BinOp(op, a, b) = expr {
            if matches!((op, expected), (And, true) | (Or, false)) {
                return Expr::BinOp(
                    And,
                    Box::new(self.condition(a, expected)),
                    Box::new(self.condition(b, expected)),
                );
            }
            let test = match (op, expected) {
                (Eq, false) => Ne,
                (Ne, false) => Eq,
                (Lt, false) => Ge,
                (Ge, false) => Lt,
                (Le, false) => Gt,
                (Gt, false) => Le,
                (_, true) => *op,
                _ => return Expr::UnOp(UnOp::Not, Box::new(self.local(expr))),
            };
            return Expr::BinOp(test, Box::new(self.local(a)), Box::new(self.local(b)));
        }
        Expr::BinOp(
            Eq,
            Box::new(self.local(expr)),
            Box::new(Expr::Bool(expected)),
        )
    }
}
