//! Check templates as ordinary higher-order functions. Only executable targets
//! need separate copies with the leading callback parameters removed.
use super::{walk, BuildCtx, ExprParser};
use crate::lean::{ast::*, prover::subst_map};
use std::collections::{HashMap, HashSet};

pub(super) fn check_arguments(
    parser: &ExprParser<'_>,
    index: usize,
    args: &[(Expr, Type)],
) -> Result<(), String> {
    let ctx = &parser.ctx;
    let f = &ctx.functions[index];
    let owner = ctx.mutual_member.unwrap_or(ctx.declaration_start);
    let recursive = index >= ctx.declaration_start;
    for (i, ((name, _), (arg, _))) in f.params.iter().zip(args).enumerate() {
        let template = i < f.template_count();
        let inline_step = recursive && matches!(arg, Expr::Lambda { .. });
        if !template && !inline_step {
            continue;
        }
        let line = parser.line_no;
        let kind = if template { "template input" } else { "recursive callback" };
        let message = || format!("line {line}: {kind} '{name}' of '{}'", f.name);
        let mut checked = match arg {
            Expr::FuncRef(_) => arg.clone(),
            Expr::Lambda { .. } => {
                // Mark only free references. A lambda may reuse a caller's name.
                let markers = parser
                    .env
                    .keys()
                    .map(|n| (n.clone(), Expr::Var(format!("$capture.{n}"))))
                    .collect();
                subst_map(arg, &markers)
            }
            Expr::Var(n)
                if ctx.functions.get(owner).is_some_and(|owner| {
                    owner
                        .params
                        .iter()
                        .take(owner.template_count())
                        .any(|(param, _)| param == n)
                }) =>
            {
                continue
            }
            _ => {
                return Err(format!(
                    "{} needs a named function or a callback without captures",
                    message()
                ))
            }
        };
        walk(&mut checked, &mut |node| match node {
            Expr::Var(n) if n.starts_with("$capture.") => {
                let local = &n["$capture.".len()..];
                if !template && ctx.reusable_value(parser.env[local]) {
                    return Ok(());
                }
                let hint = if recursive {
                    "Pass the value separately or use a callback parameter"
                } else {
                    "Pass it as a runtime input or use an ordinary callback"
                };
                Err(format!("{} captures '{local}'. {hint}", message()))
            }
            Expr::Call { func_idx: i, .. } | Expr::FuncRef(i) if ctx.functions[*i].is_io => {
                Err(format!("{} cannot use IO", message()))
            }
            Expr::Call { func_idx, .. } if recursive && *func_idx >= ctx.declaration_start => {
                Err(format!(
                    "{} cannot call '{}' inside its own recursive group",
                    message(), ctx.functions[*func_idx].name
                ))
            }
            Expr::Fork { .. } => Err(format!("{} cannot use the caller's fork", message())),
            _ => Ok(()),
        })?;
    }
    Ok(())
}

// A forwarded template must refer to the original parameter, even when
// a let, lambda or pattern introduces another variable of the same name.
pub(super) fn check_forwarding(ctx: &BuildCtx, index: usize) -> Result<(), String> {
    let source = &ctx.functions[index];
    if source.template_count() == 0 {
        return Ok(());
    }
    let mut f = source.clone();
    expressions(&mut f, |expr, shadowed| {
        let markers = source
            .params
            .iter()
            .take(source.template_count())
            .filter(|(n, _)| !shadowed.contains(n))
            .map(|(n, _)| (n.clone(), Expr::Var(format!("$template.{n}"))))
            .collect();
        walk(&mut subst_map(expr, &markers), &mut |node| {
            if let Expr::Call {
                func_idx,
                args,
                type_args,
            } = node
            {
                let target = &ctx.functions[*func_idx];
                for arg in args.iter().take(target.template_count()) {
                    if let Expr::Var(n) = arg {
                        if !n.starts_with("$template.") {
                            return Err(format!("line {}: '{n}' hides a template input in '{}'. Use a different local name", ctx.function_lines[index], source.name));
                        }
                    }
                }
                if *func_idx == index
                    && !type_args.iter().copied().eq(source
                        .type_params
                        .iter()
                        .copied()
                        .map(Type::TypeVar))
                {
                    return Err(format!(
                        "recursive template '{}' must keep the same type arguments",
                        source.name
                    ));
                }
            }
            Ok(())
        })
    })
}

struct Instance {
    original: usize,
    types: Vec<Type>,
    callbacks: Vec<usize>,
    index: usize,
}

struct Compiler {
    ctx: BuildCtx,
    instances: Vec<Instance>,
    helpers: HashMap<Expr, usize>,
    names: HashSet<String>,
}

// Append instances to a work list. Registering a copy before visiting its
// body lets a recursive call reuse it when its callbacks match. A different
// assignment goes through the same lookup as a call to another template.
pub fn specialize(program: &mut Program, entry: Option<&mut Expr>) -> Result<(), String> {
    if !program.functions.iter().any(|f| f.template_count() > 0) {
        return Ok(());
    }
    let mut ctx = BuildCtx::new();
    ctx.functions = std::mem::take(&mut program.functions);
    ctx.type_apps = std::mem::take(&mut program.type_apps);
    ctx.fn_types = std::mem::take(&mut program.fn_types);
    let mut names = HashSet::new();
    for data in &program.types {
        names.extend(data.constructors.iter().map(|c| c.name.clone()));
    }
    let mut globals = HashSet::new();
    for f in &mut ctx.functions {
        globals.extend(crate::lean::codegen::function_names(&f.name));
        names.insert(f.name.clone());
        local_names(f, |name| {
            names.insert(name.clone());
        })?;
    }
    let mut compiler = Compiler {
        ctx,
        instances: Vec::new(),
        helpers: HashMap::new(),
        names,
    };
    if let Some(expr) = entry {
        walk(expr, &mut |e| compiler.call(e))?;
    }
    for refinement in &mut program.refinements {
        walk(&mut refinement.pred, &mut |e| compiler.call(e))?;
    }
    let mut i = 0;
    while i < compiler.ctx.functions.len() {
        let mut f = compiler.ctx.functions[i].clone();
        if f.template_count() == 0 {
            expressions(&mut f, |expr, _| walk(expr, &mut |e| compiler.call(e)))?;
            // Direct calls introduced by specialization must keep referring
            // to the global function even inside a same-named local binding.
            if f.template == Template::Instance {
                let mut renamed = HashMap::new();
                local_names(&mut f, |name| {
                    if globals.contains(name) {
                        let replacement = renamed
                            .entry(name.clone())
                            .or_insert_with(|| compiler.fresh_name(format!("bean_local_{name}")));
                        name.clone_from(replacement);
                    }
                })?;
            }
            compiler.ctx.functions[i] = f;
        }
        i += 1;
    }
    program.functions = compiler.ctx.functions;
    program.type_apps = compiler.ctx.type_apps;
    program.fn_types = compiler.ctx.fn_types;
    Ok(())
}

// Visit each binding and each reference using the same name mapping.
fn local_names(f: &mut FuncDecl, mut visit: impl FnMut(&mut String)) -> Result<(), String> {
    for (name, _) in &mut f.params {
        visit(name);
    }
    expressions(f, |expr, fields| {
        fields.iter_mut().for_each(&mut visit);
        walk(expr, &mut |node| {
            match node {
                Expr::Var(n) | Expr::Let { name: n, .. } => visit(n),
                Expr::ParLet { name1, name2, .. } => {
                    visit(name1);
                    visit(name2);
                }
                Expr::Lambda { params, .. } => {
                    for (n, _) in params {
                        visit(n);
                    }
                }
                Expr::Match { arms, .. } => {
                    for arm in arms {
                        if let Pattern::Ctor { bindings, .. } = &mut arm.pattern {
                            bindings.iter_mut().for_each(&mut visit);
                        }
                    }
                }
                _ => {}
            }
            Ok(())
        })
    })
}

fn expressions(
    f: &mut FuncDecl,
    mut visit: impl FnMut(&mut Expr, &mut [String]) -> Result<(), String>,
) -> Result<(), String> {
    for guard in &mut f.preconditions {
        visit(&mut guard.predicate, &mut [])?;
    }
    match &mut f.body {
        FuncBody::Expr(e) => visit(e, &mut [])?,
        FuncBody::Fold { arms, .. } => {
            for arm in arms {
                visit(&mut arm.body, &mut arm.bindings)?;
            }
        }
        FuncBody::Bend { cond, base, step, .. } => {
            for e in [cond, base, step] {
                visit(e, &mut [])?;
            }
        }
    }
    Ok(())
}

impl Compiler {
    fn fresh_name(&mut self, mut name: String) -> String {
        while self.names.contains(&name)
            || self.names.contains(&format!("{name}_par"))
            || self.names.contains(&format!("{name}Par"))
        {
            name.push('x');
        }
        self.names.insert(name.clone());
        name
    }

    // A generic caller can still supply an abstract type to a template.
    fn type_parameters(&self, params: &[(String, Type)], ret: Type) -> Vec<usize> {
        let mut pending = vec![ret];
        pending.extend(params.iter().rev().map(|(_, ty)| *ty));
        let mut vars = Vec::new();
        while let Some(ty) = pending.pop() {
            match ty {
                Type::TypeVar(v) if !vars.contains(&v) => vars.push(v),
                Type::App(i) => pending.extend(&self.ctx.type_apps[i].1),
                Type::Fn(i) | Type::OnceFn(i) => {
                    let (inputs, output) = &self.ctx.fn_types[i];
                    pending.push(*output);
                    pending.extend(inputs);
                }
                _ => {}
            }
        }
        vars
    }

    // A recursive step can pass a previous helper alongside a fresh lambda.
    // Give each closed lambda one identity before looking up the combination.
    fn callback(&mut self, original: usize, slot: usize, expr: Expr) -> Result<usize, String> {
        if let Expr::FuncRef(index) = expr {
            return Ok(index);
        }
        if let Some(&index) = self.helpers.get(&expr) {
            return Ok(index);
        }
        let f = &self.ctx.functions[original];
        let param = &f.params[slot].0;
        let Expr::Lambda { params, ret_ty, body, .. } = &expr else {
            return Err(format!("template input '{param}' of '{}' must be fixed at compile time", f.name));
        };
        let number = self.helpers.len() + 1;
        let name = self.fresh_name(format!("bean_callback_{}_{number}_{param}", f.name));
        let index = self.ctx.functions.len();
        self.ctx.functions.push(FuncDecl {
            name,
            params: params.clone(),
            ret_ty: *ret_ty,
            body: FuncBody::Expr(*body.clone()),
            type_params: self.type_parameters(params, *ret_ty),
            preconditions: Vec::new(),
            recursion: Recursion::None,
            template: Template::Instance,
            is_io: false,
        });
        self.helpers.insert(expr, index);
        Ok(index)
    }

    fn call(&mut self, expr: &mut Expr) -> Result<(), String> {
        let Expr::Call {
            func_idx,
            args,
            type_args,
        } = expr
        else {
            return Ok(());
        };
        let count = self.ctx.functions[*func_idx].template_count();
        if count == 0 {
            return Ok(());
        }
        let callbacks = args
            .drain(..count)
            .enumerate()
            .map(|(slot, arg)| self.callback(*func_idx, slot, arg))
            .collect::<Result<Vec<_>, _>>()?;
        let types = std::mem::take(type_args);
        if let Some(instance) = self.instances.iter().find(|i| {
            i.original == *func_idx && i.types == types && i.callbacks == callbacks
        }) {
            *func_idx = instance.index;
            return Ok(());
        }
        let original = *func_idx;
        let number = self
            .instances
            .iter()
            .filter(|i| i.original == original)
            .count()
            + 1;
        let index = self.instantiate(original, number, &types, &callbacks)?;
        self.instances.push(Instance {
            original,
            types,
            callbacks,
            index,
        });
        *func_idx = index;
        Ok(())
    }

    fn instantiate(
        &mut self,
        original: usize,
        number: usize,
        types: &[Type],
        callbacks: &[usize],
    ) -> Result<usize, String> {
        let mut f = self.ctx.functions[original].clone();
        let count = f.template_count();
        let subst = f
            .type_params
            .drain(..)
            .zip(types.iter().copied())
            .collect::<HashMap<_, _>>();
        let bindings: HashMap<_, _> = f.params
            .drain(..count)
            .zip(callbacks)
            .map(|((name, _), &index)| (name, Expr::FuncRef(index)))
            .collect();
        let index = self.ctx.functions.len();
        f.name = self.fresh_name(format!("bean_template_{}_{number}", f.name));
        f.template = Template::Instance;
        // The source group indices and parameter positions belong to the proof program.
        if matches!(f.recursion, Recursion::Mutual { .. }) {
            f.recursion = Recursion::Structural;
        }
        for (_, ty) in &mut f.params {
            *ty = self.ctx.subst_type(*ty, &subst);
        }
        f.ret_ty = self.ctx.subst_type(f.ret_ty, &subst);
        f.type_params = self.type_parameters(&f.params, f.ret_ty);
        let mut removed = Vec::new();
        match &mut f.body {
            FuncBody::Expr(_) => {}
            FuncBody::Fold { scrutinee, .. } => *scrutinee -= count,
            FuncBody::Bend { state_params, .. } => {
                for (i, &p) in state_params.iter().enumerate() {
                    if p < count {
                        removed.push(i);
                    }
                }
                state_params.retain(|p| *p >= count);
                for p in state_params {
                    *p -= count;
                }
            }
        }
        expressions(&mut f, |expr, shadowed| {
            let mut active = bindings.clone();
            for name in shadowed.iter() {
                active.remove(name);
            }
            *expr = subst_map(expr, &active);
            walk(expr, &mut |e| {
                self.ctx.subst_node_types(e, &subst);
                match e {
                    Expr::Apply { callee, args } => {
                        if let Expr::FuncRef(i) = **callee {
                            *e = Expr::Call {
                                func_idx: i,
                                type_args: Vec::new(),
                                args: std::mem::take(args),
                            };
                        }
                    }
                    Expr::Fork { args } => {
                        for &i in removed.iter().rev() {
                            args.remove(i);
                        }
                    }
                    _ => {}
                }
                Ok(())
            })
        })?;
        self.ctx.functions.push(f);
        Ok(index)
    }
}
