//! Compiles verified Bean Lean+Bend programs (inductive data types, total functions,
//! and parallel `bend`/`fold` computations) into idiomatic Rust, Go, and TypeScript.
//!
//! - Rust: `enum` + `Arc<T>` + `std::thread::scope` parallel `bend`/`fold`
//! - Go: sealed interfaces + value structs + goroutine (`sync.WaitGroup`) parallel `bend`/`fold`
//! - TypeScript: strict discriminated unions + exhaustive `switch`

use std::collections::HashSet;
use std::fmt::Write;

use super::ast::*;
use crate::generate::Target;
use crate::text::quote;

pub fn generate_program(program: &Program, target: Target) -> Result<String, String> {
    let checked = |f: &FuncDecl| f.template == Template::Source(0) && !f.preconditions.is_empty();
    if !target.is_shader()
        && program.functions.iter().any(checked)
    {
        let ident = |name: &str| match target {
            Target::Go => pascal_case(name),
            Target::TypeScript => ts_ident(name),
            _ => name.to_owned(),
        };
        let mut names: HashSet<_> = program.functions.iter().map(|f| ident(&f.name)).collect();
        for (i, data) in program.types.iter().enumerate() {
            if matches!(target, Target::Go) {
                names.insert(pascal_case(&data.name));
            }
            for j in 0..data.constructors.len() {
                names.insert(match target {
                    Target::Rust => rust_ctor_fn(program, i, j),
                    Target::TypeScript => ts_ctor_fn(program, i, j),
                    Target::Go => go_ctor_type(program, i, j),
                    Target::Wgsl | Target::Metal | Target::Cuda => unreachable!(),
                });
            }
        }
        for function in program.functions.iter().filter(|f| checked(f)) {
            if matches!(target, Target::Rust) && !names.insert(rust_body(function)) {
                return Err(format!("cannot emit '{}': the internal name '{}' is already in use",
                    function.name, rust_body(function)));
            }
            let checked = ident(&format!("try_{}", function.name));
            if !names.insert(checked.clone()) {
                return Err(format!(
                    "cannot emit a checked call for '{}': the name '{checked}' is already in use",
                    function.name
                ));
            }
        }
    }
    Ok(match target {
        Target::Rust => generate_rust(program),
        Target::Go => generate_go(program),
        Target::TypeScript => generate_typescript(program),
        Target::Wgsl => generate_wgsl(program),
        Target::Metal => generate_device_kernels(program, Shader::Metal)?,
        Target::Cuda => generate_device_kernels(program, Shader::Cuda)?,
    })
}

pub(super) fn function_names(name: &str) -> [String; 3] {
    [name.to_owned(), pascal_case(name), ts_ident(name)]
}

fn pascal_case(s: &str) -> String {
    let mut out = String::new();
    let mut cap = true;
    for ch in s.chars() {
        if ch == '_' || ch == ' ' {
            cap = true;
        } else if cap {
            out.push(ch.to_ascii_uppercase());
            cap = false;
        } else {
            out.push(ch);
        }
    }
    out
}

fn is_shared_ctor_name(program: &Program, cname: &str) -> bool {
    program
        .types
        .iter()
        .filter(|t| t.constructors.iter().any(|c| c.name == cname))
        .count()
        > 1
}

fn rust_ctor_fn(program: &Program, data_idx: usize, ctor_idx: usize) -> String {
    let data = &program.types[data_idx];
    let ctor = &data.constructors[ctor_idx];
    if is_shared_ctor_name(program, &ctor.name) {
        format!("{}_{}", data.name.to_ascii_lowercase(), ctor.name)
    } else {
        ctor.name.clone()
    }
}

fn go_ctor_type(program: &Program, data_idx: usize, ctor_idx: usize) -> String {
    let data = &program.types[data_idx];
    let ctor = &data.constructors[ctor_idx];
    if is_shared_ctor_name(program, &ctor.name) {
        format!("{}{}", pascal_case(&data.name), pascal_case(&ctor.name))
    } else {
        pascal_case(&ctor.name)
    }
}

fn ts_ctor_fn(program: &Program, data_idx: usize, ctor_idx: usize) -> String {
    let data = &program.types[data_idx];
    let ctor = &data.constructors[ctor_idx];
    if is_shared_ctor_name(program, &ctor.name) {
        format!("{}_{}", data.name.to_ascii_lowercase(), ctor.name)
    } else {
        ctor.name.clone()
    }
}

fn contains_expr(expr: &Expr, test: fn(&Expr) -> bool) -> bool {
    if test(expr) {
        return true;
    }
    let has = |child: &Expr| contains_expr(child, test);
    match expr {
        Expr::Int(_) | Expr::Bool(_) | Expr::Var(_) | Expr::FuncRef(_) => false,
        Expr::Lambda { body, .. } | Expr::UnOp(_, body) => has(body),
        Expr::Ctor { args, .. } | Expr::Call { args, .. } | Expr::Fork { args } => args.iter().any(has),
        Expr::Apply { callee, args } => has(callee) || args.iter().any(has),
        Expr::BinOp(_, a, b) => has(a) || has(b),
        Expr::If { cond, then_br, else_br } => has(cond) || has(then_br) || has(else_br),
        Expr::Let { value, body, .. } => has(value) || has(body),
        Expr::ParLet { val1, val2, body, .. } => has(val1) || has(val2) || has(body),
        Expr::Print { value, body, .. } => value.as_deref().is_some_and(has) || has(body),
        Expr::Match { scrutinee, arms, .. } => has(scrutinee) || arms.iter().any(|arm| has(&arm.body)),
    }
}

fn contains_fork(expr: &Expr) -> bool {
    contains_expr(expr, |e| matches!(e, Expr::Fork { .. }))
}

// ============================================================================
// RUST CODEGEN (Arc-backed ADTs + std::thread::scope parallel bend/fold)
// ============================================================================

fn rust_ty(program: &Program, ty: Type) -> String {
    match ty {
        Type::Int => "i64".to_string(),
        Type::Bool => "bool".to_string(),
        Type::Data(i) => {
            let dname = pascal_case(&program.types[i].name);
            if program.types[i].is_unique {
                format!("Box<{dname}>")
            } else {
                format!("std::sync::Arc<{dname}>")
            }
        }
        Type::TypeVar(v) => program.type_var_names[v].clone(),
        Type::App(i) => {
            let (didx, args) = &program.type_apps[i];
            let rendered: Vec<String> = args.iter().map(|t| rust_ty(program, *t)).collect();
            let ptr = if program.types[*didx].is_unique {
                "Box"
            } else {
                "std::sync::Arc"
            };
            format!(
                "{ptr}<{}<{}>>",
                pascal_case(&program.types[*didx].name),
                rendered.join(", ")
            )
        }
        Type::Fn(i) => format!("&(dyn Fn{} + Sync)", rust_signature(program, i)),
        Type::OnceFn(i) => format!("impl FnOnce{} + Send", rust_signature(program, i)),
    }
}

fn rust_signature(program: &Program, index: usize) -> String {
    let (params, ret) = &program.fn_types[index];
    let ps: Vec<String> = params.iter().map(|t| rust_ty(program, *t)).collect();
    format!("({}) -> {}", ps.join(", "), rust_ty(program, *ret))
}

fn rust_type_params_decl(program: &Program, params: &[usize], may_compare: bool) -> String {
    if params.is_empty() {
        return String::new();
    }
    let parts: Vec<String> = params
        .iter()
        .map(|&v| {
            let name = &program.type_var_names[v];
            if program.single_use_vars.contains(&v) {
                let comparison = if may_compare { "PartialEq + " } else { "" };
                format!("{name}: {comparison}Send")
            } else {
                format!("{name}: Clone + PartialEq + Send + Sync")
            }
        })
        .collect();
    format!("<{}>", parts.join(", "))
}

fn rust_type_params_use(program: &Program, params: &[usize]) -> String {
    if params.is_empty() {
        return String::new();
    }
    let parts: Vec<&str> = params
        .iter()
        .map(|&v| program.type_var_names[v].as_str())
        .collect();
    format!("<{}>", parts.join(", "))
}

fn rust_body(func: &FuncDecl) -> String {
    format!("__bean_body_{}", func.name)
}

fn generate_rust(program: &Program) -> String {
    let mut out = String::new();
    writeln!(out, "// Generated by Bean (Lean + Bend) from program '{}'.", program.name).unwrap();
    writeln!(out, "#![allow(dead_code, unused_variables, unused_parens, noop_method_call, non_snake_case, clippy::all)]\n").unwrap();

    // Data types & constructor helpers
    for (data_idx, data) in program.types.iter().enumerate() {
        let dname = pascal_case(&data.name);
        let tparams = rust_type_params_use(program, &data.type_params);
        // A closure has no structural equality, including through an outer enum.
        if !Type::Data(data_idx).stores_callback(&program.types, &program.type_apps) {
            let clone = if data.is_unique { "" } else { ", Clone" };
            writeln!(out, "#[derive(Debug{clone}, PartialEq, Eq)]").unwrap();
        }
        writeln!(out, "pub enum {dname}{tparams} {{").unwrap();
        for ctor in &data.constructors {
            let cname = pascal_case(&ctor.name);
            if ctor.fields.is_empty() {
                writeln!(out, "    {cname},").unwrap();
            } else {
                let ftys: Vec<String> = ctor
                    .fields
                    .iter()
                    .map(|(_, t)| match t {
                        Type::OnceFn(i) => format!("Box<dyn FnOnce{} + Send>", rust_signature(program, *i)),
                        _ => rust_ty(program, *t),
                    })
                    .collect();
                writeln!(out, "    {cname}({}),", ftys.join(", ")).unwrap();
            }
        }
        writeln!(out, "}}\n").unwrap();

        let (ptr_ty, ptr_new) = if data.is_unique {
            ("Box", "Box::new")
        } else {
            ("std::sync::Arc", "std::sync::Arc::new")
        };
        for (ctor_idx, ctor) in data.constructors.iter().enumerate() {
            let cname = pascal_case(&ctor.name);
            let fn_name = rust_ctor_fn(program, data_idx, ctor_idx);
            let args: Vec<String> = ctor
                .fields
                .iter()
                .map(|(fnm, fty)| {
                    let lifetime = if matches!(fty, Type::OnceFn(_)) { " + 'static" } else { "" };
                    format!("{fnm}: {}{lifetime}", rust_ty(program, *fty))
                })
                .collect();
            let names: Vec<_> = ctor.fields.iter().map(|(name, ty)| match ty {
                Type::OnceFn(_) => format!("Box::new({name})"),
                _ => name.clone(),
            }).collect();
            writeln!(
                out,
                "pub fn {fn_name}{tparams}({}) -> {ptr_ty}<{dname}{tparams}> {{",
                args.join(", ")
            )
            .unwrap();
            if names.is_empty() {
                writeln!(out, "    {ptr_new}({dname}::{cname})").unwrap();
            } else {
                writeln!(
                    out,
                    "    {ptr_new}({dname}::{cname}({}))",
                    names.join(", ")
                )
                .unwrap();
            }
            writeln!(out, "}}\n").unwrap();
        }
    }

    // Functions
    for (f_idx, func) in program.functions.iter().enumerate() {
        if func.template_count() != 0 { continue; }
        let mut visibility = if func.template == Template::Instance { "" } else { "pub " };
        let f_unique_vars: HashSet<String> = func
            .params
            .iter()
            .filter(|(_, t)| program.is_type_unique(*t))
            .map(|(n, _)| n.clone())
            .collect();
        // A forwarding helper can move an opaque callback. Keep the equality
        // bound if the helper can compare values directly or through a callee.
        let may_compare = !func.type_params.is_empty() && match &func.body {
            FuncBody::Expr(body) if func.preconditions.is_empty() => contains_expr(body, |e| {
                matches!(e, Expr::BinOp(BinOp::Eq | BinOp::Ne, ..) | Expr::Call { .. })
            }),
            _ => true,
        };
        let f_tdecl = rust_type_params_decl(program, &func.type_params, may_compare);
        let f_turbo = if func.type_params.is_empty() {
            String::new()
        } else {
            format!("::{}", rust_type_params_use(program, &func.type_params))
        };
        let factory = matches!(func.ret_ty, Type::OnceFn(_));
        let stores = !factory && func.ret_ty.stores_callback(&program.types, &program.type_apps);
        let params: Vec<String> = func
            .params
            .iter()
            .map(|(n, t)| match t {
                Type::Fn(i) if factory => format!("{n}: impl Fn{} + Send + Sync", rust_signature(program, *i)),
                Type::Fn(i) if stores => format!("{n}: impl Fn{} + Clone + Send + Sync + 'static", rust_signature(program, *i)),
                Type::OnceFn(_) if stores => format!("{n}: {} + 'static", rust_ty(program, *t)),
                _ => format!("{n}: {}", rust_ty(program, *t)),
            })
            .collect();
        let ret = rust_ty(program, func.ret_ty);

        let mut body_name = func.name.clone();
        if func.template != Template::Instance && !func.preconditions.is_empty() {
            body_name = rust_body(func);
            visibility = "";
            let args = func.params.iter().map(|(name, _)| name.as_str()).collect::<Vec<_>>().join(", ");
            writeln!(out, "pub fn {}{f_tdecl}({}) -> {ret} {{", func.name, params.join(", ")).unwrap();
            writeln!(out, "    self::try_{}{f_turbo}({args}).expect(\"invalid input to {}\")\n}}\n", func.name, func.name).unwrap();
            writeln!(out, "pub fn try_{}{f_tdecl}({}) -> std::option::Option<{ret}> {{", func.name, params.join(", ")).unwrap();
            for input in &func.preconditions {
                let predicate = emit_rust_expr(program, &input.predicate, None, &f_unique_vars);
                writeln!(out, "    if !({predicate}) {{ return std::option::Option::None; }}").unwrap();
            }
            writeln!(out, "    std::option::Option::Some(self::{body_name}{f_turbo}({args}))\n}}\n").unwrap();
        }

        match &func.body {
            FuncBody::Expr(expr) => {
                writeln!(out, "{visibility}fn {body_name}{f_tdecl}({}) -> {ret} {{", params.join(", ")).unwrap();
                let body = if factory {
                    rust_closure(program, expr, None, &f_unique_vars, Some(&func.params))
                } else {
                    emit_rust_expr(program, expr, None, &f_unique_vars)
                };
                writeln!(out, "    {body}").unwrap();
                writeln!(out, "}}\n").unwrap();
            }
            FuncBody::Fold {
                scrutinee,
                data_idx,
                arms,
            } => {
                let pnames: Vec<&str> = func.params.iter().map(|(n, _)| n.as_str()).collect();
                writeln!(out, "{visibility}fn {body_name}{f_tdecl}({}) -> {ret} {{", params.join(", ")).unwrap();
                writeln!(
                    out,
                    "    {}_par{f_turbo}({}, 4)",
                    func.name,
                    pnames.join(", ")
                )
                .unwrap();
                writeln!(out, "}}\n").unwrap();

                let par_params = if params.is_empty() {
                    "__par_depth: usize".to_string()
                } else {
                    format!("{}, __par_depth: usize", params.join(", "))
                };
                writeln!(out, "fn {}_par{f_tdecl}({par_params}) -> {ret} {{", func.name).unwrap();
                let dname = pascal_case(&program.types[*data_idx].name);
                let scrut_name = &func.params[*scrutinee].0;
                let owned = program.types[*data_idx].is_unique;
                let field = |i: usize| {
                    if owned { format!("__raw_{i}") } else { format!("__raw_{i}.clone()") }
                };
                if owned {
                    writeln!(out, "    match *{scrut_name} {{").unwrap();
                } else {
                    writeln!(out, "    match {scrut_name}.as_ref() {{").unwrap();
                }
                for arm in arms {
                    let ctor = &program.types[*data_idx].constructors[arm.ctor_idx];
                    let cname = pascal_case(&ctor.name);
                    if arm.bindings.is_empty() {
                        writeln!(out, "        {dname}::{cname} => {{").unwrap();
                    } else {
                        let pat_vars: Vec<String> = arm
                            .bindings
                            .iter()
                            .enumerate()
                            .map(|(i, b)| {
                                if b == "_" {
                                    format!("__unused_{i}")
                                } else {
                                    format!("__raw_{i}")
                                }
                            })
                            .collect();
                        writeln!(
                            out,
                            "        {dname}::{cname}({}) => {{",
                            pat_vars.join(", ")
                        )
                        .unwrap();
                    }

                    let rec_indices: Vec<usize> = arm
                        .is_recursive_field
                        .iter()
                        .enumerate()
                        .filter_map(|(i, &r)| r.then_some(i))
                        .collect();

                    let mut arm_unique = f_unique_vars.clone();
                    for (i, (b, &is_rec)) in arm
                        .bindings
                        .iter()
                        .zip(&arm.is_recursive_field)
                        .enumerate()
                    {
                        if b == "_" {
                            continue;
                        }
                        let ty = if is_rec { func.ret_ty } else { ctor.fields[i].1 };
                        if program.is_type_unique(ty) {
                            arm_unique.insert(b.clone());
                        } else {
                            arm_unique.remove(b);
                        }
                        if !is_rec {
                            writeln!(out, "            let {b} = {};", field(i)).unwrap();
                        }
                    }

                    // Bind recursive fields (in parallel with std::thread::scope if >= 2!)
                    if rec_indices.len() == 2 {
                        let i0 = rec_indices[0];
                        let i1 = rec_indices[1];
                        let b0 = if arm.bindings[i0] == "_" {
                            "__r0".to_string()
                        } else {
                            arm.bindings[i0].clone()
                        };
                        let b1 = if arm.bindings[i1] == "_" {
                            "__r1".to_string()
                        } else {
                            arm.bindings[i1].clone()
                        };
                        let call0 = rust_fold_rec_call(program, func, *scrutinee, &field(i0), "__par_depth - 1");
                        let call1 = rust_fold_rec_call(program, func, *scrutinee, &field(i1), "__par_depth - 1");
                        let seq0 = rust_fold_rec_call(program, func, *scrutinee, &field(i0), "0");
                        let seq1 = rust_fold_rec_call(program, func, *scrutinee, &field(i1), "0");
                        writeln!(out, "            let ({b0}, {b1}) = if __par_depth > 0 {{").unwrap();
                        writeln!(out, "                std::thread::scope(|__s| {{").unwrap();
                        writeln!(out, "                    let __h = __s.spawn(|| {call0});").unwrap();
                        writeln!(out, "                    let __v1 = {call1};").unwrap();
                        writeln!(out, "                    (__h.join().unwrap(), __v1)").unwrap();
                        writeln!(out, "                }})").unwrap();
                        writeln!(out, "            }} else {{").unwrap();
                        writeln!(out, "                ({seq0}, {seq1})").unwrap();
                        writeln!(out, "            }};").unwrap();
                    } else {
                        for i in rec_indices {
                            let b = if arm.bindings[i] == "_" {
                                format!("__r_{i}")
                            } else {
                                arm.bindings[i].clone()
                            };
                            let call = rust_fold_rec_call(program, func, *scrutinee, &field(i), "__par_depth");
                            writeln!(out, "            let {b} = {call};").unwrap();
                        }
                    }

                    writeln!(
                        out,
                        "            {}",
                        emit_rust_expr(program, &arm.body, None, &arm_unique)
                    )
                    .unwrap();
                    writeln!(out, "        }}").unwrap();
                }
                writeln!(out, "    }}").unwrap();
                writeln!(out, "}}\n").unwrap();
            }
            FuncBody::Bend {
                state_params,
                cond,
                base,
                step,
            } => {
                let pnames: Vec<&str> = func.params.iter().map(|(n, _)| n.as_str()).collect();
                writeln!(out, "{visibility}fn {body_name}{f_tdecl}({}) -> {ret} {{", params.join(", ")).unwrap();
                writeln!(out, "    {}_par{f_turbo}({}, 4)", func.name, pnames.join(", ")).unwrap();
                writeln!(out, "}}\n").unwrap();

                let par_params = format!("{}, __par_depth: usize", params.join(", "));
                writeln!(out, "fn {}_par{f_tdecl}({par_params}) -> {ret} {{", func.name).unwrap();
                writeln!(
                    out,
                    "    if {} {{",
                    emit_rust_expr(program, cond, None, &f_unique_vars)
                )
                .unwrap();
                writeln!(
                    out,
                    "        {}",
                    emit_rust_expr(program, base, None, &f_unique_vars)
                )
                .unwrap();
                writeln!(out, "    }} else {{").unwrap();
                writeln!(
                    out,
                    "        {}",
                    emit_rust_expr(
                        program,
                        step,
                        Some((f_idx, state_params.as_slice())),
                        &f_unique_vars
                    )
                )
                .unwrap();
                writeln!(out, "    }}").unwrap();
                writeln!(out, "}}\n").unwrap();
            }
        }
    }
    let empty_u = HashSet::new();
    for rf in &program.refinements {
        let lower = rf.name.to_ascii_lowercase();
        let tdecl = rust_type_params_decl(program, &rf.type_params, true);
        let turbo = if rf.type_params.is_empty() {
            String::new()
        } else {
            format!("::{}", rust_type_params_use(program, &rf.type_params))
        };
        let bty = rust_ty(program, rf.base_ty);
        let pred = emit_rust_expr(program, &rf.pred, None, &empty_u);
        let mut sig_params: Vec<String> = rf
            .index_params
            .iter()
            .map(|(n, t)| format!("{n}: {}", rust_ty(program, *t)))
            .collect();
        sig_params.push(format!("{}: {bty}", rf.var_name));
        let mut call_args: Vec<String> = rf
            .index_params
            .iter()
            .map(|(n, _)| format!("{n}.clone()"))
            .collect();
        call_args.push(format!("{}.clone()", rf.var_name));
        writeln!(out, "pub fn is_{lower}{tdecl}({}) -> bool {{", sig_params.join(", ")).unwrap();
        writeln!(out, "    {pred}").unwrap();
        writeln!(out, "}}\n").unwrap();
        writeln!(
            out,
            "pub fn check_{lower}{tdecl}({}) -> std::option::Option<{bty}> {{",
            sig_params.join(", ")
        )
        .unwrap();
        writeln!(
            out,
            "    is_{lower}{turbo}({}).then_some({})",
            call_args.join(", "),
            rf.var_name
        )
        .unwrap();
        writeln!(out, "}}\n").unwrap();
    }
    out
}

fn rust_fold_rec_call(
    program: &Program,
    func: &FuncDecl,
    scrut_idx: usize,
    new_scrut: &str,
    depth_expr: &str,
) -> String {
    let mut args = Vec::new();
    for (i, (pname, ty)) in func.params.iter().enumerate() {
        if i == scrut_idx {
            args.push(new_scrut.to_string());
        } else if program.is_type_unique(*ty) {
            args.push(pname.clone());
        } else {
            args.push(format!("{pname}.clone()"));
        }
    }
    args.push(depth_expr.to_string());
    let turbo = if func.type_params.is_empty() {
        String::new()
    } else {
        format!("::{}", rust_type_params_use(program, &func.type_params))
    };
    format!("{}_par{turbo}({})", func.name, args.join(", "))
}

fn rust_closure(
    program: &Program,
    expr: &Expr,
    bend_ctx: Option<(usize, &[usize])>,
    unique_vars: &HashSet<String>,
    captures: Option<&[(String, Type)]>,
) -> String {
    let Expr::Lambda { params, ret_ty, body, single_use } = expr else {
        unreachable!("the parser requires a direct closure")
    };
    let mut inner = unique_vars.clone();
    let mut inputs = Vec::new();
    for (name, ty) in params {
        inputs.push(format!("{name}: {}", rust_ty(program, *ty)));
        if program.is_type_unique(*ty) {
            inner.insert(name.clone());
        } else {
            inner.remove(name);
        }
    }
    // A returned closure owns its callbacks. Borrow them only inside its body.
    let mut bindings = String::new();
    for (name, ty) in captures.unwrap_or_default() {
        if matches!(ty, Type::Fn(_)) && !params.iter().any(|(p, _)| p == name) {
            write!(bindings, "let {name}: {} = &{name}; ", rust_ty(program, *ty)).unwrap();
        }
    }
    let body = emit_rust_expr(program, body, bend_ctx, &inner);
    let closure = format!("|{}| -> {} {{ {bindings}{body} }}", inputs.join(", "), rust_ty(program, *ret_ty));
    if captures.is_some() {
        format!("move {closure}")
    } else if *single_use {
        closure
    } else {
        // The callee borrows a reusable callback for this call. Its captured
        // values may also be arguments of the same call.
        format!("&({closure})")
    }
}

fn emit_rust_expr(
    program: &Program,
    expr: &Expr,
    bend_ctx: Option<(usize, &[usize])>,
    unique_vars: &HashSet<String>,
) -> String {
    match expr {
        Expr::Int(n) => format!("{n}i64"),
        Expr::Bool(b) => format!("{b}"),
        Expr::Var(v) => {
            if unique_vars.contains(v) {
                v.clone()
            } else {
                format!("{v}.clone()")
            }
        }
        Expr::Ctor {
            data_idx,
            ctor_idx,
            type_args,
            args,
        } => {
            let cname = rust_ctor_fn(program, *data_idx, *ctor_idx);
            let turbo = if type_args.is_empty() {
                String::new()
            } else {
                let ts: Vec<String> = type_args.iter().map(|t| rust_ty(program, *t)).collect();
                format!("::<{}>", ts.join(", "))
            };
            if bend_ctx.is_some()
                && args.len() == 2
                && contains_fork(&args[0])
                && contains_fork(&args[1])
            {
                let a0 = emit_rust_expr(program, &args[0], bend_ctx, unique_vars);
                let a1 = emit_rust_expr(program, &args[1], bend_ctx, unique_vars);
                let s0 = emit_rust_expr_seq(program, &args[0], bend_ctx, unique_vars);
                let s1 = emit_rust_expr_seq(program, &args[1], bend_ctx, unique_vars);
                return format!(
                    "{{ let (__a0, __a1) = if __par_depth > 0 {{ std::thread::scope(|__s| {{ let __h = __s.spawn(|| {a0}); let __v1 = {a1}; (__h.join().unwrap(), __v1) }}) }} else {{ ({s0}, {s1}) }}; {cname}{turbo}(__a0, __a1) }}"
                );
            }
            let fields = &program.types[*data_idx].constructors[*ctor_idx].fields;
            let rendered: Vec<String> = args.iter().zip(fields).map(|(arg, (_, ty))| {
                if matches!(ty, Type::OnceFn(_)) && matches!(arg, Expr::Lambda { .. }) {
                    rust_closure(program, arg, bend_ctx, unique_vars, Some(&[]))
                } else {
                    emit_rust_expr(program, arg, bend_ctx, unique_vars)
                }
            }).collect();
            format!("{cname}{turbo}({})", rendered.join(", "))
        }
        Expr::Call { func_idx, args, .. } => {
            let function = &program.functions[*func_idx];
            let factory = function.ret_ty.stores_callback(&program.types, &program.type_apps);
            let rendered: Vec<String> = args
                .iter()
                .map(|a| {
                    if factory && matches!(a, Expr::Lambda { .. }) {
                        rust_closure(program, a, bend_ctx, unique_vars, Some(&[]))
                    } else {
                        emit_rust_expr(program, a, bend_ctx, unique_vars)
                    }
                })
                .collect();
            format!("{}({})", function.name, rendered.join(", "))
        }
        Expr::FuncRef(func_idx) => format!("&{}", program.functions[*func_idx].name),
        Expr::Lambda { .. } => rust_closure(program, expr, bend_ctx, unique_vars, None),
        Expr::Apply { callee, args } => {
            let c = emit_rust_expr(program, callee, bend_ctx, unique_vars);
            let rendered: Vec<String> = args
                .iter()
                .map(|a| emit_rust_expr(program, a, bend_ctx, unique_vars))
                .collect();
            format!("({c})({})", rendered.join(", "))
        }
        Expr::Fork { args } => {
            let (f_idx, state_params) = bend_ctx.expect("fork outside bend");
            let func = &program.functions[f_idx];
            let mut call_args = Vec::new();
            for (i, (pname, _)) in func.params.iter().enumerate() {
                if let Some(pos) = state_params.iter().position(|&sp| sp == i) {
                    call_args.push(emit_rust_expr(program, &args[pos], None, unique_vars));
                } else {
                    call_args.push(format!("{pname}.clone()"));
                }
            }
            call_args.push("__par_depth.saturating_sub(1)".to_string());
            let turbo = if func.type_params.is_empty() {
                String::new()
            } else {
                format!("::{}", rust_type_params_use(program, &func.type_params))
            };
            format!("{}_par{turbo}({})", func.name, call_args.join(", "))
        }
        Expr::BinOp(op, a, b) => {
            let left = emit_rust_expr(program, a, bend_ctx, unique_vars);
            let right = emit_rust_expr(program, b, bend_ctx, unique_vars);
            if let Some(method) = arithmetic(*op) {
                format!("i64::checked_{method}({left}, {right}).expect(\"invalid integer {method}\")")
            } else {
                format!("({left} {} {right})", rust_binop(*op))
            }
        }
        Expr::UnOp(UnOp::Neg, a) => {
            format!("i64::checked_neg({}).expect(\"integer overflow in negation\")", emit_rust_expr(program, a, bend_ctx, unique_vars))
        }
        Expr::UnOp(UnOp::Not, a) => {
            format!("(!({}))", emit_rust_expr(program, a, bend_ctx, unique_vars))
        }
        Expr::If {
            cond,
            then_br,
            else_br,
        } => format!(
            "(if {} {{ {} }} else {{ {} }})",
            emit_rust_expr(program, cond, bend_ctx, unique_vars),
            emit_rust_expr(program, then_br, bend_ctx, unique_vars),
            emit_rust_expr(program, else_br, bend_ctx, unique_vars)
        ),
        Expr::Let { ty, name, value, body } => {
            let mut inner_u = unique_vars.clone();
            if program.is_type_unique(*ty) {
                inner_u.insert(name.clone());
            } else {
                inner_u.remove(name);
            }
            format!(
                "{{ let {name} = {}; {} }}",
                emit_rust_expr(program, value, bend_ctx, unique_vars),
                emit_rust_expr(program, body, bend_ctx, &inner_u)
            )
        }
        Expr::ParLet {
            types,
            name1,
            val1,
            name2,
            val2,
            body,
        } => {
            let mut inner_u = unique_vars.clone();
            if program.is_type_unique(types.0) {
                inner_u.insert(name1.clone());
            } else {
                inner_u.remove(name1);
            }
            if program.is_type_unique(types.1) {
                inner_u.insert(name2.clone());
            } else {
                inner_u.remove(name2);
            }
            let e1 = emit_rust_expr(program, val1, bend_ctx, unique_vars);
            let e2 = emit_rust_expr(program, val2, bend_ctx, unique_vars);
            let b = emit_rust_expr(program, body, bend_ctx, &inner_u);
            format!(
                "{{ let ({name1}, {name2}) = std::thread::scope(|__s| {{ let __h = __s.spawn(|| {e1}); let __v2 = {e2}; (__h.join().unwrap(), __v2) }}); {b} }}"
            )
        }
        Expr::Print { msg, value, body } => {
            let b = emit_rust_expr(program, body, bend_ctx, unique_vars);
            match (msg, value) {
                (Some(m), Some(v)) => format!(
                    "{{ println!(\"{{}} {{:?}}\", {:?}, {}); {b} }}",
                    m,
                    emit_rust_expr(program, v, bend_ctx, unique_vars)
                ),
                (Some(m), None) => format!("{{ println!(\"{{}}\", {:?}); {b} }}", m),
                (None, Some(v)) => format!(
                    "{{ println!(\"{{:?}}\", {}); {b} }}",
                    emit_rust_expr(program, v, bend_ctx, unique_vars)
                ),
                (None, None) => format!("{{ println!(); {b} }}"),
            }
        }
        Expr::Match {
            scrutinee,
            data_idx,
            arms,
            ..
        } => {
            let data = &program.types[*data_idx];
            let dname = pascal_case(&data.name);
            let mut s = if data.is_unique {
                format!(
                    "match *({}) {{ ",
                    emit_rust_expr(program, scrutinee, bend_ctx, unique_vars)
                )
            } else {
                format!(
                    "match ({}).as_ref() {{ ",
                    emit_rust_expr(program, scrutinee, bend_ctx, unique_vars)
                )
            };
            for arm in arms {
                match &arm.pattern {
                    Pattern::Ctor {
                        ctor_idx, bindings, ..
                    } => {
                        let ctor = &data.constructors[*ctor_idx];
                        let cname = pascal_case(&ctor.name);
                        let mut inner_u = unique_vars.clone();
                        for (b, (_, fty)) in bindings.iter().zip(&ctor.fields) {
                            if b == "_" {
                                continue;
                            }
                            if program.is_type_unique(*fty) {
                                inner_u.insert(b.clone());
                            } else {
                                inner_u.remove(b);
                            }
                        }
                        if bindings.is_empty() {
                            write!(
                                s,
                                "{dname}::{cname} => {}, ",
                                emit_rust_expr(program, &arm.body, bend_ctx, &inner_u)
                            )
                            .unwrap();
                        } else {
                            let pat = bindings.join(", ");
                            let mut body = emit_rust_expr(program, &arm.body, bend_ctx, &inner_u);
                            // Bind owned field values before a move closure can
                            // carry them beyond the lifetime of the match.
                            if !data.is_unique && contains_expr(&arm.body, |e| matches!(e, Expr::Lambda { .. })) {
                                let mut owned = String::new();
                                for name in bindings.iter().filter(|n| *n != "_") {
                                    write!(owned, "let {name} = {name}.clone(); ").unwrap();
                                }
                                body = format!("{{ {owned}{body} }}");
                            }
                            write!(
                                s,
                                "{dname}::{cname}({pat}) => {body}, "
                            )
                            .unwrap();
                        }
                    }
                    Pattern::Wildcard => {
                        write!(
                            s,
                            "_ => {}, ",
                            emit_rust_expr(program, &arm.body, bend_ctx, unique_vars)
                        )
                        .unwrap();
                    }
                }
            }
            s.push('}');
            s
        }
    }
}

fn emit_rust_expr_seq(
    program: &Program,
    expr: &Expr,
    bend_ctx: Option<(usize, &[usize])>,
    unique_vars: &HashSet<String>,
) -> String {
    match expr {
        Expr::Fork { args } => {
            let (f_idx, state_params) = bend_ctx.expect("fork outside bend");
            let func = &program.functions[f_idx];
            let mut call_args = Vec::new();
            for (i, (pname, _)) in func.params.iter().enumerate() {
                if let Some(pos) = state_params.iter().position(|&sp| sp == i) {
                    call_args.push(emit_rust_expr(program, &args[pos], None, unique_vars));
                } else {
                    call_args.push(format!("{pname}.clone()"));
                }
            }
            call_args.push("0".to_string());
            let turbo = if func.type_params.is_empty() {
                String::new()
            } else {
                format!("::{}", rust_type_params_use(program, &func.type_params))
            };
            format!("{}_par{turbo}({})", func.name, call_args.join(", "))
        }
        other => emit_rust_expr(program, other, bend_ctx, unique_vars),
    }
}

fn arithmetic(op: BinOp) -> Option<&'static str> {
    match op {
        BinOp::Add => Some("add"),
        BinOp::Sub => Some("sub"),
        BinOp::Mul => Some("mul"),
        BinOp::Div => Some("div"),
        BinOp::Mod => Some("rem"),
        _ => None,
    }
}

fn rust_binop(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::Div => "/",
        BinOp::Mod => "%",
        BinOp::Eq => "==",
        BinOp::Ne => "!=",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Gt => ">",
        BinOp::Ge => ">=",
        BinOp::And => "&&",
        BinOp::Or => "||",
    }
}

// ============================================================================
// GO CODEGEN (Sealed Interfaces + Value Structs + Goroutine Parallel bend/fold)
// ============================================================================

fn go_ty(program: &Program, ty: Type) -> String {
    match ty {
        Type::Int => "int64".to_string(),
        Type::Bool => "bool".to_string(),
        Type::Data(i) => pascal_case(&program.types[i].name),
        Type::TypeVar(v) => program.type_var_names[v].clone(),
        Type::App(i) => {
            let (didx, args) = &program.type_apps[i];
            let rendered: Vec<String> = args.iter().map(|t| go_ty(program, *t)).collect();
            format!(
                "{}[{}]",
                pascal_case(&program.types[*didx].name),
                rendered.join(", ")
            )
        }
        Type::Fn(i) | Type::OnceFn(i) => {
            let (params, ret) = &program.fn_types[i];
            let ps: Vec<String> = params.iter().map(|t| go_ty(program, *t)).collect();
            format!("func({}) {}", ps.join(", "), go_ty(program, *ret))
        }
    }
}

fn go_ty_subst(program: &Program, ty: Type, type_params: &[usize], type_args: &[Type]) -> String {
    if type_params.is_empty() || type_args.is_empty() {
        return go_ty(program, ty);
    }
    match ty {
        Type::Int => "int64".to_string(),
        Type::Bool => "bool".to_string(),
        Type::Data(i) => pascal_case(&program.types[i].name),
        Type::TypeVar(v) => {
            if let Some(pos) = type_params.iter().position(|&p| p == v) {
                if let Some(&arg) = type_args.get(pos) {
                    return go_ty(program, arg);
                }
            }
            program.type_var_names[v].clone()
        }
        Type::App(i) => {
            let (didx, args) = &program.type_apps[i];
            let rendered: Vec<String> = args
                .iter()
                .map(|t| go_ty_subst(program, *t, type_params, type_args))
                .collect();
            format!(
                "{}[{}]",
                pascal_case(&program.types[*didx].name),
                rendered.join(", ")
            )
        }
        Type::Fn(i) | Type::OnceFn(i) => {
            let (params, ret) = &program.fn_types[i];
            let ps: Vec<String> = params
                .iter()
                .map(|t| go_ty_subst(program, *t, type_params, type_args))
                .collect();
            format!(
                "func({}) {}",
                ps.join(", "),
                go_ty_subst(program, *ret, type_params, type_args)
            )
        }
    }
}

fn go_type_params_decl(program: &Program, params: &[usize]) -> String {
    if params.is_empty() {
        return String::new();
    }
    let parts: Vec<String> = params
        .iter()
        .map(|&v| format!("{} any", program.type_var_names[v]))
        .collect();
    format!("[{}]", parts.join(", "))
}

fn go_type_params_use(program: &Program, params: &[usize]) -> String {
    if params.is_empty() {
        return String::new();
    }
    let parts: Vec<&str> = params
        .iter()
        .map(|&v| program.type_var_names[v].as_str())
        .collect();
    format!("[{}]", parts.join(", "))
}

fn expr_contains_print(expr: &Expr) -> bool {
    contains_expr(expr, |e| matches!(e, Expr::Print { .. }))
}

fn program_uses_print(program: &Program) -> bool {
    program.functions.iter().any(|f| f.template_count() == 0 && match &f.body {
        FuncBody::Expr(e) => expr_contains_print(e),
        FuncBody::Fold { arms, .. } => arms.iter().any(|a| expr_contains_print(&a.body)),
        FuncBody::Bend {
            cond, base, step, ..
        } => expr_contains_print(cond) || expr_contains_print(base) || expr_contains_print(step),
    })
}

fn go_function(func: &FuncDecl) -> String {
    if func.template == Template::Instance {
        func.name.clone()
    } else {
        pascal_case(&func.name)
    }
}

fn go_body(func: &FuncDecl) -> String {
    let name = go_function(func);
    if func.template == Template::Instance || func.preconditions.is_empty() {
        name
    } else {
        format!("beanBody{name}")
    }
}

fn go_params(program: &Program, params: &[(String, Type)]) -> Vec<String> {
    params.iter().map(|(n, t)| format!("{n} {}", go_ty(program, *t))).collect()
}

// Only callbacks that escape through a constructor or return value need a
// runtime guard. Other calls are checked in Bean before code generation.
fn escaping_callbacks(program: &Program) -> impl Iterator<Item = usize> + '_ {
    let fields = program.types.iter().flat_map(|d| &d.constructors)
        .flat_map(|ctor| ctor.fields.iter().map(|(_, ty)| *ty));
    fields.chain(program.functions.iter().map(|f| f.ret_ty)).filter_map(|ty| {
        if let Type::OnceFn(i) = ty { Some(program.fn_types[i].0.len()) } else { None }
    })
}

fn go_guard(program: &Program, ty: Type, value: String) -> String {
    if let Type::OnceFn(i) = ty {
        format!("beanOnce{}({value})", program.fn_types[i].0.len())
    } else {
        value
    }
}

fn unique_data(program: &Program, ty: Type) -> Option<String> {
    let (index, _) = program.data_idx_of(ty)?;
    let data = &program.types[index];
    data.is_unique.then(|| pascal_case(&data.name))
}

fn go_moves(out: &mut String, program: &Program, inputs: &[(String, Type)]) {
    for (name, ty) in inputs {
        if unique_data(program, *ty).is_some() {
            writeln!(out, "\t{name} = {name}.beanMove()").unwrap();
        }
    }
}

fn generate_go(program: &Program) -> String {
    let mut out = String::new();
    writeln!(out, "// Generated by Bean (Lean + Bend) from program '{}'.", program.name).unwrap();
    writeln!(out, "package bean\n").unwrap();
    if program_uses_print(program) {
        writeln!(out, "import (\n\t\"fmt\"\n\t\"sync\"\n)\n").unwrap();
    } else {
        writeln!(out, "import \"sync\"\n").unwrap();
    }
    writeln!(out, "var _ sync.WaitGroup\n").unwrap();
    out.push_str(r#"func bean_add(a, b int64) int64 {
    n := a + b
    if (b > 0 && n < a) || (b < 0 && n > a) { panic("integer overflow in addition") }
    return n
}
func bean_sub(a, b int64) int64 {
    n := a - b
    if (b > 0 && n > a) || (b < 0 && n < a) { panic("integer overflow in subtraction") }
    return n
}
func bean_mul(a, b int64) int64 {
    n := a * b
    if (a == -1 && b == -1<<63) || (a != 0 && n/a != b) { panic("integer overflow in multiplication") }
    return n
}
func bean_div(a, b int64) int64 {
    if a == -1<<63 && b == -1 { panic("integer overflow in division") }
    return a / b
}
func bean_rem(a, b int64) int64 {
    if a == -1<<63 && b == -1 { panic("integer overflow in remainder") }
    return a % b
}

"#);
    for arity in escaping_callbacks(program).collect::<std::collections::BTreeSet<_>>() {
        let types = (0..arity).map(|i| format!("A{i}")).collect::<Vec<_>>().join(", ");
        let inputs = (0..arity).map(|i| format!("a{i} A{i}")).collect::<Vec<_>>().join(", ");
        let args = (0..arity).map(|i| format!("a{i}")).collect::<Vec<_>>().join(", ");
        let params = if arity == 0 { "R".into() } else { format!("{types}, R") };
        writeln!(out, r#"func beanOnce{arity}[{params} any](call func({types}) R) func({types}) R {{
    var once sync.Once
    return func({inputs}) R {{
        first := false
        once.Do(func() {{ first = true }})
        if !first {{ panic("single-use callback already called") }}
        return call({args})
    }}
}}
"#).unwrap();
    }

    for (data_idx, data) in program.types.iter().enumerate() {
        let dname = pascal_case(&data.name);
        let tdecl = go_type_params_decl(program, &data.type_params);
        let tuse = go_type_params_use(program, &data.type_params);
        let marker_params: String = data
            .type_params
            .iter()
            .map(|&v| program.type_var_names[v].as_str())
            .collect::<Vec<_>>()
            .join(", ");
        let move_method = if data.is_unique {
            format!("; beanMove() {dname}{tuse}")
        } else {
            String::new()
        };
        writeln!(out, "type {dname}{tdecl} interface {{ is{dname}({marker_params}){move_method} }}\n").unwrap();
        for (ctor_idx, ctor) in data.constructors.iter().enumerate() {
            let cname = go_ctor_type(program, data_idx, ctor_idx);
            let mut fields: Vec<String> = ctor
                .fields
                .iter()
                .map(|(fnm, fty)| format!("{} {}", pascal_case(fnm), go_ty(program, *fty)))
                .collect();
            if data.is_unique {
                fields.push("beanUsed *sync.Once".into());
            }
            if fields.is_empty() {
                writeln!(out, "type {cname}{tdecl} struct{{}}").unwrap();
            } else {
                writeln!(out, "type {cname}{tdecl} struct {{ {} }}", fields.join("; ")).unwrap();
            }
            writeln!(out, "func ({cname}{tuse}) is{dname}({marker_params}) {{}}\n").unwrap();
            if data.is_unique {
                // Value copies share the original token. Only the winning move
                // returns a value with a new token, including across goroutines.
                writeln!(out, r#"func (v {cname}{tuse}) beanMove() {dname}{tuse} {{
    if v.beanUsed == nil {{ panic("invalid single-use value") }}
    first := false
    v.beanUsed.Do(func() {{ first = true }})
    if !first {{ panic("single-use value already consumed") }}
    v.beanUsed = new(sync.Once)
    return v
}}
"#).unwrap();
            }

            let fn_args: Vec<String> = ctor
                .fields
                .iter()
                .map(|(fnm, fty)| format!("{fnm} {}", go_ty(program, *fty)))
                .collect();
            let mut init_fields: Vec<String> = ctor
                .fields
                .iter()
                .map(|(name, ty)| format!("{}: {}", pascal_case(name), go_guard(program, *ty, name.clone())))
                .collect();
            if data.is_unique {
                init_fields.push("beanUsed: new(sync.Once)".into());
            }
            writeln!(out, "func New{cname}{tdecl}({}) {dname}{tuse} {{", fn_args.join(", ")).unwrap();
            go_moves(&mut out, program, &ctor.fields);
            writeln!(out, "\treturn {cname}{tuse}{{{}}}\n}}\n", init_fields.join(", ")).unwrap();
        }
    }

    for (f_idx, func) in program.functions.iter().enumerate() {
        if func.template_count() != 0 { continue; }
        let fname = go_function(func);
        let f_tdecl = go_type_params_decl(program, &func.type_params);
        let f_tuse = go_type_params_use(program, &func.type_params);
        let in_generic = !func.type_params.is_empty();
        let params = go_params(program, &func.params);
        let ret = go_ty(program, func.ret_ty);

        if func.template != Template::Instance && !func.preconditions.is_empty() {
            let args = func.params.iter().map(|(name, _)| name.as_str()).collect::<Vec<_>>().join(", ");
            writeln!(out, "func {fname}{f_tdecl}({}) {ret} {{", params.join(", ")).unwrap();
            writeln!(out, "\t__result, __valid := Try{fname}{f_tuse}({args})").unwrap();
            writeln!(out, "\tif !__valid {{ panic(\"invalid input to {fname}\") }}\n\treturn __result\n}}\n").unwrap();
            writeln!(out, "func Try{fname}{f_tdecl}({}) ({ret}, bool) {{", params.join(", ")).unwrap();
            for input in &func.preconditions {
                let predicate = emit_go_expr(program, &input.predicate, None, "bool", in_generic);
                writeln!(out, "\tif !({predicate}) {{ var zero {ret}; return zero, false }}").unwrap();
            }
            writeln!(out, "\treturn {}{f_tuse}({args}), true\n}}\n", go_body(func)).unwrap();
        }

        let fname = go_body(func);
        match &func.body {
            FuncBody::Expr(expr) => {
                writeln!(out, "func {fname}{f_tdecl}({}) {ret} {{", params.join(", ")).unwrap();
                go_moves(&mut out, program, &func.params);
                let value = emit_go_expr(program, expr, None, &ret, in_generic);
                writeln!(out, "\treturn {}", go_guard(program, func.ret_ty, value)).unwrap();
                writeln!(out, "}}\n").unwrap();
            }
            FuncBody::Fold {
                scrutinee,
                data_idx,
                arms,
            } => {
                let pnames: Vec<&str> = func.params.iter().map(|(n, _)| n.as_str()).collect();
                writeln!(out, "func {fname}{f_tdecl}({}) {ret} {{", params.join(", ")).unwrap();
                writeln!(out, "\treturn {fname}Par{f_tuse}({}, 4)", pnames.join(", ")).unwrap();
                writeln!(out, "}}\n").unwrap();

                let par_params = format!("{}, __parDepth int", params.join(", "));
                writeln!(out, "func {fname}Par{f_tdecl}({par_params}) {ret} {{").unwrap();
                go_moves(&mut out, program, &func.params);
                let scrut_name = &func.params[*scrutinee].0;
                let scrut_targs_str = match func.params[*scrutinee].1 {
                    Type::App(app_idx) => {
                        let (_, ref targs) = program.type_apps[app_idx];
                        let rendered: Vec<String> =
                            targs.iter().map(|t| go_ty(program, *t)).collect();
                        format!("[{}]", rendered.join(", "))
                    }
                    _ => String::new(),
                };
                writeln!(out, "\tswitch __v := {scrut_name}.(type) {{").unwrap();
                for arm in arms {
                    let ctor = &program.types[*data_idx].constructors[arm.ctor_idx];
                    let cname = go_ctor_type(program, *data_idx, arm.ctor_idx);
                    writeln!(out, "\tcase {cname}{scrut_targs_str}:").unwrap();
                    writeln!(out, "\t\t_ = __v").unwrap();
                    let rec_indices: Vec<usize> = arm
                        .is_recursive_field
                        .iter()
                        .enumerate()
                        .filter_map(|(i, &r)| r.then_some(i))
                        .collect();

                    for (i, (b, &is_rec)) in arm
                        .bindings
                        .iter()
                        .zip(&arm.is_recursive_field)
                        .enumerate()
                    {
                        if !is_rec && b != "_" {
                            let gfield = pascal_case(&ctor.fields[i].0);
                            writeln!(out, "\t\t{b} := __v.{gfield}").unwrap();
                            writeln!(out, "\t\t_ = {b}").unwrap();
                        }
                    }

                    if rec_indices.len() == 2 {
                        let i0 = rec_indices[0];
                        let i1 = rec_indices[1];
                        let f0 = format!("__v.{}", pascal_case(&ctor.fields[i0].0));
                        let f1 = format!("__v.{}", pascal_case(&ctor.fields[i1].0));
                        let b0 = if arm.bindings[i0] == "_" { "__r0" } else { &arm.bindings[i0] };
                        let b1 = if arm.bindings[i1] == "_" { "__r1" } else { &arm.bindings[i1] };
                        let c0 = go_fold_rec_call(program, func, *scrutinee, &f0, "__parDepth-1");
                        let c1 = go_fold_rec_call(program, func, *scrutinee, &f1, "__parDepth-1");
                        let s0 = go_fold_rec_call(program, func, *scrutinee, &f0, "0");
                        let s1 = go_fold_rec_call(program, func, *scrutinee, &f1, "0");
                        writeln!(out, "\t\tvar {b0}, {b1} {ret}").unwrap();
                        writeln!(out, "\t\tif __parDepth > 0 {{").unwrap();
                        writeln!(out, "\t\t\tvar __wg sync.WaitGroup").unwrap();
                        writeln!(out, "\t\t\t__wg.Add(1)").unwrap();
                        writeln!(out, "\t\t\tgo func() {{ defer __wg.Done(); {b0} = {c0} }}()").unwrap();
                        writeln!(out, "\t\t\t{b1} = {c1}").unwrap();
                        writeln!(out, "\t\t\t__wg.Wait()").unwrap();
                        writeln!(out, "\t\t}} else {{").unwrap();
                        writeln!(out, "\t\t\t{b0} = {s0}").unwrap();
                        writeln!(out, "\t\t\t{b1} = {s1}").unwrap();
                        writeln!(out, "\t\t}}").unwrap();
                        writeln!(out, "\t\t_ = {b0}; _ = {b1}").unwrap();
                    } else {
                        for i in rec_indices {
                            let f = format!("__v.{}", pascal_case(&ctor.fields[i].0));
                            let b = if arm.bindings[i] == "_" { "__r" } else { &arm.bindings[i] };
                            let c = go_fold_rec_call(program, func, *scrutinee, &f, "__parDepth");
                            writeln!(out, "\t\t{b} := {c}; _ = {b}").unwrap();
                        }
                    }

                    writeln!(
                        out,
                        "\t\treturn {}",
                        emit_go_expr(program, &arm.body, None, &ret, in_generic)
                    )
                    .unwrap();
                }
                writeln!(out, "\tdefault:\n\t\tpanic(\"unreachable\")\n\t}}").unwrap();
                writeln!(out, "}}\n").unwrap();
            }
            FuncBody::Bend {
                state_params,
                cond,
                base,
                step,
            } => {
                let pnames: Vec<&str> = func.params.iter().map(|(n, _)| n.as_str()).collect();
                writeln!(out, "func {fname}{f_tdecl}({}) {ret} {{", params.join(", ")).unwrap();
                writeln!(out, "\treturn {fname}Par{f_tuse}({}, 4)", pnames.join(", ")).unwrap();
                writeln!(out, "}}\n").unwrap();

                let par_params = format!("{}, __parDepth int", params.join(", "));
                writeln!(out, "func {fname}Par{f_tdecl}({par_params}) {ret} {{").unwrap();
                go_moves(&mut out, program, &func.params);
                writeln!(
                    out,
                    "\tif {} {{",
                    emit_go_expr(program, cond, None, "bool", in_generic)
                )
                .unwrap();
                writeln!(
                    out,
                    "\t\treturn {}",
                    emit_go_expr(program, base, None, &ret, in_generic)
                )
                .unwrap();
                writeln!(out, "\t}}").unwrap();
                writeln!(
                    out,
                    "\treturn {}",
                    emit_go_expr(
                        program,
                        step,
                        Some((f_idx, state_params.as_slice())),
                        &ret,
                        in_generic
                    )
                )
                .unwrap();
                writeln!(out, "}}\n").unwrap();
            }
        }
    }

    for rf in &program.refinements {
        let pname = pascal_case(&rf.name);
        let tdecl = go_type_params_decl(program, &rf.type_params);
        let tuse = go_type_params_use(program, &rf.type_params);
        let bty = go_ty(program, rf.base_ty);
        let in_gen = !rf.type_params.is_empty();
        let pred = emit_go_expr(program, &rf.pred, None, "bool", in_gen);
        let mut sig_params: Vec<String> = rf
            .index_params
            .iter()
            .map(|(n, t)| format!("{n} {}", go_ty(program, *t)))
            .collect();
        sig_params.push(format!("{} {bty}", rf.var_name));
        let mut call_args: Vec<String> = rf.index_params.iter().map(|(n, _)| n.clone()).collect();
        call_args.push(rf.var_name.clone());
        writeln!(out, "func Is{pname}{tdecl}({}) bool {{", sig_params.join(", ")).unwrap();
        writeln!(out, "\treturn {pred}").unwrap();
        writeln!(out, "}}\n").unwrap();
        writeln!(
            out,
            "func Check{pname}{tdecl}({}) ({bty}, bool) {{",
            sig_params.join(", ")
        )
        .unwrap();
        writeln!(
            out,
            "\tif Is{pname}{tuse}({}) {{ return {}, true }}",
            call_args.join(", "),
            rf.var_name
        )
        .unwrap();
        writeln!(out, "\tvar zero {bty}; return zero, false").unwrap();
        writeln!(out, "}}\n").unwrap();
    }

    out
}

fn go_fold_rec_call(
    program: &Program,
    func: &FuncDecl,
    scrut_idx: usize,
    new_scrut: &str,
    depth_expr: &str,
) -> String {
    let mut args = Vec::new();
    for (i, (pname, _)) in func.params.iter().enumerate() {
        if i == scrut_idx {
            args.push(new_scrut.to_string());
        } else {
            args.push(pname.clone());
        }
    }
    args.push(depth_expr.to_string());
    let tuse = go_type_params_use(program, &func.type_params);
    format!("{}Par{tuse}({})", go_body(func), args.join(", "))
}

fn emit_go_expr(
    program: &Program,
    expr: &Expr,
    bend_ctx: Option<(usize, &[usize])>,
    fallback_ty: &str,
    in_generic: bool,
) -> String {
    match expr {
        Expr::Int(n) => format!("int64({n})"),
        Expr::Bool(b) => format!("{b}"),
        Expr::Var(v) => v.clone(),
        Expr::Ctor {
            data_idx,
            ctor_idx,
            type_args,
            args,
        } => {
            let data = &program.types[*data_idx];
            let ctor = &data.constructors[*ctor_idx];
            let cname = go_ctor_type(program, *data_idx, *ctor_idx);
            let dname = pascal_case(&data.name);
            let targs_str = if type_args.is_empty() {
                String::new()
            } else {
                let ts: Vec<String> = type_args.iter().map(|t| go_ty(program, *t)).collect();
                format!("[{}]", ts.join(", "))
            };
            if bend_ctx.is_some()
                && args.len() == 2
                && contains_fork(&args[0])
                && contains_fork(&args[1])
            {
                let t0 = go_ty_subst(program, ctor.fields[0].1, &data.type_params, type_args);
                let t1 = go_ty_subst(program, ctor.fields[1].1, &data.type_params, type_args);
                let a0 = emit_go_expr(program, &args[0], bend_ctx, &t0, in_generic);
                let a1 = emit_go_expr(program, &args[1], bend_ctx, &t1, in_generic);
                let s0 = emit_go_expr_seq(program, &args[0], bend_ctx, &t0, in_generic);
                let s1 = emit_go_expr_seq(program, &args[1], bend_ctx, &t1, in_generic);
                return format!(
                    "func() {dname}{targs_str} {{ var __a0 {t0}; var __a1 {t1}; if __parDepth > 0 {{ var __wg sync.WaitGroup; __wg.Add(1); go func() {{ defer __wg.Done(); __a0 = {a0} }}(); __a1 = {a1}; __wg.Wait() }} else {{ __a0 = {s0}; __a1 = {s1} }}; return New{cname}{targs_str}(__a0, __a1) }}()"
                );
            }
            let rendered: Vec<String> = args
                .iter()
                .zip(&ctor.fields)
                .map(|(a, (_, fty))| {
                    let ft = go_ty_subst(program, *fty, &data.type_params, type_args);
                    emit_go_expr(program, a, bend_ctx, &ft, in_generic)
                })
                .collect();
            format!("New{cname}{targs_str}({})", rendered.join(", "))
        }
        Expr::Call { func_idx, args, type_args } => {
            let func = &program.functions[*func_idx];
            let fname = go_function(func);
            let rendered: Vec<String> = args
                .iter()
                .zip(&func.params)
                .map(|(a, (_, pty))| {
                    let pt = go_ty_subst(program, *pty, &func.type_params, type_args);
                    emit_go_expr(program, a, bend_ctx, &pt, in_generic)
                })
                .collect();
            format!("{fname}({})", rendered.join(", "))
        }
        Expr::FuncRef(func_idx) => go_function(&program.functions[*func_idx]),
        Expr::Lambda {
            params,
            ret_ty,
            body,
            ..
        } => {
            let ps = go_params(program, params);
            let rt = go_ty(program, *ret_ty);
            let b = emit_go_expr(program, body, bend_ctx, &rt, in_generic);
            format!("func({}) {rt} {{ return {b} }}", ps.join(", "))
        }
        Expr::Apply { callee, args } => {
            let c = emit_go_expr(program, callee, bend_ctx, "", in_generic);
            let rendered: Vec<String> = args
                .iter()
                .map(|a| emit_go_expr(program, a, bend_ctx, "int64", in_generic))
                .collect();
            format!("{c}({})", rendered.join(", "))
        }
        Expr::Fork { args } => {
            let (f_idx, state_params) = bend_ctx.expect("fork outside bend");
            let func = &program.functions[f_idx];
            let mut call_args = Vec::new();
            for (i, (pname, pty)) in func.params.iter().enumerate() {
                if let Some(pos) = state_params.iter().position(|&sp| sp == i) {
                    let pt = go_ty(program, *pty);
                    call_args.push(emit_go_expr(program, &args[pos], None, &pt, in_generic));
                } else {
                    call_args.push(pname.clone());
                }
            }
            call_args.push("__parDepth - 1".to_string());
            let tuse = go_type_params_use(program, &func.type_params);
            format!("{}Par{tuse}({})", go_body(func), call_args.join(", "))
        }
        Expr::BinOp(op, a, b) => {
            let lhs = emit_go_expr(program, a, bend_ctx, "int64", in_generic);
            let rhs = emit_go_expr(program, b, bend_ctx, "int64", in_generic);
            if let Some(method) = arithmetic(*op) {
                format!("bean_{method}({lhs}, {rhs})")
            } else if in_generic && matches!(op, BinOp::Eq | BinOp::Ne) {
                format!("(any({lhs}) {} any({rhs}))", rust_binop(*op))
            } else {
                format!("({lhs} {} {rhs})", rust_binop(*op))
            }
        }
        Expr::UnOp(UnOp::Neg, a) => {
            format!("bean_sub(0, {})", emit_go_expr(program, a, bend_ctx, "int64", in_generic))
        }
        Expr::UnOp(UnOp::Not, a) => {
            format!("(!({}))", emit_go_expr(program, a, bend_ctx, "bool", in_generic))
        }
        Expr::If {
            cond,
            then_br,
            else_br,
        } => {
            let rty = infer_go_ret_ty(program, then_br, fallback_ty);
            format!(
                "func() {rty} {{ if {} {{ return {} }}; return {} }}()",
                emit_go_expr(program, cond, bend_ctx, "bool", in_generic),
                emit_go_expr(program, then_br, bend_ctx, &rty, in_generic),
                emit_go_expr(program, else_br, bend_ctx, &rty, in_generic)
            )
        }
        Expr::Let { name, value, body, .. } => {
            let vty = infer_go_ret_ty(program, value, "int64");
            let bty = infer_go_ret_ty(program, body, fallback_ty);
            format!(
                "func() {bty} {{ {name} := {}; _ = {name}; return {} }}()",
                emit_go_expr(program, value, bend_ctx, &vty, in_generic),
                emit_go_expr(program, body, bend_ctx, &bty, in_generic)
            )
        }
        Expr::ParLet {
            name1,
            val1,
            name2,
            val2,
            body,
            ..
        } => {
            let t1 = infer_go_ret_ty(program, val1, "int64");
            let t2 = infer_go_ret_ty(program, val2, "int64");
            let bty = infer_go_ret_ty(program, body, fallback_ty);
            let e1 = emit_go_expr(program, val1, bend_ctx, &t1, in_generic);
            let e2 = emit_go_expr(program, val2, bend_ctx, &t2, in_generic);
            let b = emit_go_expr(program, body, bend_ctx, &bty, in_generic);
            format!(
                "func() {bty} {{ var {name1} {t1}; var {name2} {t2}; var __wg sync.WaitGroup; __wg.Add(1); go func() {{ defer __wg.Done(); {name1} = {e1} }}(); {name2} = {e2}; __wg.Wait(); _ = {name1}; _ = {name2}; return {b} }}()"
            )
        }
        Expr::Print { msg, value, body } => {
            let bty = infer_go_ret_ty(program, body, fallback_ty);
            let b = emit_go_expr(program, body, bend_ctx, &bty, in_generic);
            match (msg, value) {
                (Some(m), Some(v)) => {
                    let vty = infer_go_ret_ty(program, v, "int64");
                    let ve = emit_go_expr(program, v, bend_ctx, &vty, in_generic);
                    format!("func() {bty} {{ fmt.Println({}, {ve}); return {b} }}()", quote(m))
                }
                (Some(m), None) => format!("func() {bty} {{ fmt.Println({}); return {b} }}()", quote(m)),
                (None, Some(v)) => {
                    let vty = infer_go_ret_ty(program, v, "int64");
                    let ve = emit_go_expr(program, v, bend_ctx, &vty, in_generic);
                    format!("func() {bty} {{ fmt.Println({ve}); return {b} }}()")
                }
                (None, None) => format!("func() {bty} {{ fmt.Println(); return {b} }}()"),
            }
        }
        Expr::Match {
            scrutinee,
            data_idx,
            scrut_type_args,
            arms,
        } => {
            let rty = infer_go_ret_ty(program, &arms[0].body, fallback_ty);
            let scrut_targs_str = if scrut_type_args.is_empty() {
                String::new()
            } else {
                let ts: Vec<String> = scrut_type_args.iter().map(|t| go_ty(program, *t)).collect();
                format!("[{}]", ts.join(", "))
            };
            let scrut_ty = format!("{}{scrut_targs_str}", pascal_case(&program.types[*data_idx].name));
            let take = if program.types[*data_idx].is_unique { ".beanMove()" } else { "" };
            let mut s = format!(
                "func() {rty} {{ switch __m := ({}){take}.(type) {{ ",
                emit_go_expr(program, scrutinee, bend_ctx, &scrut_ty, in_generic)
            );
            for arm in arms {
                match &arm.pattern {
                    Pattern::Ctor {
                        ctor_idx, bindings, ..
                    } => {
                        let ctor = &program.types[*data_idx].constructors[*ctor_idx];
                        let cname = go_ctor_type(program, *data_idx, *ctor_idx);
                        write!(s, "case {cname}{scrut_targs_str}: _ = __m; ").unwrap();
                        for (i, b) in bindings.iter().enumerate() {
                            if b != "_" {
                                let gfield = pascal_case(&ctor.fields[i].0);
                                write!(s, "{b} := __m.{gfield}; _ = {b}; ").unwrap();
                            }
                        }
                        write!(
                            s,
                            "return {}; ",
                            emit_go_expr(program, &arm.body, bend_ctx, &rty, in_generic)
                        )
                        .unwrap();
                    }
                    Pattern::Wildcard => {
                        write!(
                            s,
                            "default: return {}; ",
                            emit_go_expr(program, &arm.body, bend_ctx, &rty, in_generic)
                        )
                        .unwrap();
                    }
                }
            }
            if !arms.iter().any(|a| matches!(a.pattern, Pattern::Wildcard)) {
                s.push_str("default: panic(\"unreachable\") ");
            }
            s.push_str("} }()");
            s
        }
    }
}

fn emit_go_expr_seq(
    program: &Program,
    expr: &Expr,
    bend_ctx: Option<(usize, &[usize])>,
    fallback_ty: &str,
    in_generic: bool,
) -> String {
    match expr {
        Expr::Fork { args } => {
            let (f_idx, state_params) = bend_ctx.expect("fork outside bend");
            let func = &program.functions[f_idx];
            let mut call_args = Vec::new();
            for (i, (pname, pty)) in func.params.iter().enumerate() {
                if let Some(pos) = state_params.iter().position(|&sp| sp == i) {
                    let pt = go_ty(program, *pty);
                    call_args.push(emit_go_expr(program, &args[pos], None, &pt, in_generic));
                } else {
                    call_args.push(pname.clone());
                }
            }
            call_args.push("0".to_string());
            let tuse = go_type_params_use(program, &func.type_params);
            format!("{}Par{tuse}({})", go_body(func), call_args.join(", "))
        }
        other => emit_go_expr(program, other, bend_ctx, fallback_ty, in_generic),
    }
}

fn infer_go_ret_ty(program: &Program, expr: &Expr, fallback: &str) -> String {
    match expr {
        Expr::Int(_) => "int64".to_string(),
        Expr::Bool(_) => "bool".to_string(),
        Expr::Ctor {
            data_idx,
            type_args,
            ..
        } => {
            let dname = pascal_case(&program.types[*data_idx].name);
            if type_args.is_empty() {
                dname
            } else {
                let ts: Vec<String> = type_args.iter().map(|t| go_ty(program, *t)).collect();
                format!("{dname}[{}]", ts.join(", "))
            }
        }
        Expr::Call { func_idx, .. } => {
            let func = &program.functions[*func_idx];
            if func.type_params.is_empty() {
                go_ty(program, func.ret_ty)
            } else {
                fallback.to_string()
            }
        }
        Expr::Let { body, .. } | Expr::ParLet { body, .. } | Expr::Print { body, .. } => {
            infer_go_ret_ty(program, body, fallback)
        }
        Expr::BinOp(
            BinOp::Eq
            | BinOp::Ne
            | BinOp::Lt
            | BinOp::Le
            | BinOp::Gt
            | BinOp::Ge
            | BinOp::And
            | BinOp::Or,
            _,
            _,
        ) => "bool".to_string(),
        Expr::BinOp(..) | Expr::UnOp(UnOp::Neg, _) => "int64".to_string(),
        Expr::UnOp(UnOp::Not, _) => "bool".to_string(),
        Expr::If { then_br, else_br, .. } => {
            let t = infer_go_ret_ty(program, then_br, "");
            if t.is_empty() {
                infer_go_ret_ty(program, else_br, fallback)
            } else {
                t
            }
        }
        Expr::Match { arms, .. } => {
            for arm in arms {
                let t = infer_go_ret_ty(program, &arm.body, "");
                if !t.is_empty() {
                    return t;
                }
            }
            fallback.to_string()
        }
        _ => fallback.to_string(),
    }
}

// ============================================================================
// TYPESCRIPT CODEGEN (Strict Discriminated Unions + Exhaustive Switch)
// ============================================================================

fn ts_ident(name: &str) -> String {
    const TS_RESERVED: &[&str] = &[
        "eval", "arguments", "break", "case", "catch", "class", "const", "continue", "debugger",
        "default", "delete", "do", "else", "enum", "export", "extends", "false", "finally", "for",
        "function", "if", "import", "in", "instanceof", "new", "null", "return", "super", "switch",
        "this", "throw", "true", "try", "typeof", "var", "void", "while", "with", "yield", "let",
        "static", "implements", "interface", "package", "private", "protected", "public",
    ];
    if TS_RESERVED.contains(&name) {
        format!("{name}_")
    } else {
        name.to_string()
    }
}

fn ts_ty(program: &Program, ty: Type) -> String {
    match ty {
        Type::Int => "number".to_string(),
        Type::Bool => "boolean".to_string(),
        Type::Data(i) => pascal_case(&program.types[i].name),
        Type::TypeVar(v) => program.type_var_names[v].clone(),
        Type::App(i) => {
            let (didx, args) = &program.type_apps[i];
            let rendered: Vec<String> = args.iter().map(|t| ts_ty(program, *t)).collect();
            format!(
                "{}<{}>",
                pascal_case(&program.types[*didx].name),
                rendered.join(", ")
            )
        }
        Type::Fn(i) | Type::OnceFn(i) => {
            let (params, ret) = &program.fn_types[i];
            let ps: Vec<String> = params
                .iter()
                .enumerate()
                .map(|(idx, t)| format!("a{idx}: {}", ts_ty(program, *t)))
                .collect();
            format!("({}) => {}", ps.join(", "), ts_ty(program, *ret))
        }
    }
}

fn ts_type_params(program: &Program, params: &[usize]) -> String {
    if params.is_empty() {
        return String::new();
    }
    let parts: Vec<&str> = params
        .iter()
        .map(|&v| program.type_var_names[v].as_str())
        .collect();
    format!("<{}>", parts.join(", "))
}

fn ts_guard(ty: Type, value: String) -> String {
    if matches!(ty, Type::OnceFn(_)) { format!("$beanOnce({value})") } else { value }
}

fn ts_inputs(out: &mut String, program: &Program, inputs: &[(String, Type)]) {
    for (name, ty) in inputs {
        let name = ts_ident(name);
        if *ty == Type::Int {
            writeln!(out, "  $beanInt({name});").unwrap();
        } else if let Some(kind) = unique_data(program, *ty) {
            writeln!(out, "  {name} = $beanMove({name}, \"{kind}\");").unwrap();
        }
    }
}

fn generate_typescript(program: &Program) -> String {
    let mut out = String::new();
    writeln!(out, "// Generated by Bean (Lean + Bend) from program '{}'.", program.name).unwrap();
    out.push_str(
        r#"function beanEqual(a: unknown, b: unknown): boolean {
  if (a === b) return true;
  if (typeof a !== "object" || a === null || typeof b !== "object" || b === null) return false;
  const oa = a as Record<string, unknown>;
  const ob = b as Record<string, unknown>;
  const ka = Object.keys(oa);
  const kb = Object.keys(ob);
  if (ka.length !== kb.length) return false;
  return ka.every((k) => beanEqual(oa[k], ob[k]));
}
void beanEqual;

function $beanInt(value: number): number {
  if (!Number.isSafeInteger(value)) throw new RangeError("expected a safe integer");
  return value === 0 ? 0 : value;
}
void $beanInt;
"#,
    );
    if program.types.iter().any(|d| d.is_unique) {
        out.push_str(r#"
const $beanLive = new WeakMap<object, string>();
function $beanIssue<T extends object>(value: T, kind: string): T {
  $beanLive.set(value, kind);
  return Object.freeze(value);
}
function $beanMove<T extends object>(value: T, kind: string): T {
  if ($beanLive.get(value) !== kind) throw new Error("invalid or consumed single-use value");
  $beanLive.delete(value);
  return $beanIssue({ ...value }, kind);
}
void $beanMove;
"#);
    }
    if escaping_callbacks(program).next().is_some() {
        out.push_str(r#"
function $beanOnce<Args extends unknown[], R>(call: (...args: Args) => R): (...args: Args) => R {
  let used = false;
  return (...args) => {
    if (used) throw new Error("single-use callback already called");
    used = true;
    return call(...args);
  };
}
"#);
    }
    writeln!(out).unwrap();

    for (data_idx, data) in program.types.iter().enumerate() {
        let dname = pascal_case(&data.name);
        let tparams = ts_type_params(program, &data.type_params);
        writeln!(out, "export type {dname}{tparams} =").unwrap();
        for ctor in &data.constructors {
            let mut props = vec![format!("readonly tag: \"{}\"", ctor.name)];
            for (fnm, fty) in &ctor.fields {
                props.push(format!("readonly {fnm}: {}", ts_ty(program, *fty)));
            }
            writeln!(out, "  | {{ {} }}", props.join("; ")).unwrap();
        }
        writeln!(out, ";\n").unwrap();

        for (ctor_idx, ctor) in data.constructors.iter().enumerate() {
            let raw_name = ts_ctor_fn(program, data_idx, ctor_idx);
            let safe_name = ts_ident(&raw_name);
            let args: Vec<String> = ctor
                .fields
                .iter()
                .map(|(fnm, fty)| format!("{}: {}", ts_ident(fnm), ts_ty(program, *fty)))
                .collect();
            let mut inits = vec![format!("tag: \"{}\"", ctor.name)];
            for (name, ty) in &ctor.fields {
                inits.push(format!("{name}: {}", ts_guard(*ty, ts_ident(name))));
            }
            let visibility = if safe_name == raw_name { "export " } else { "" };
            writeln!(out, "{visibility}function {safe_name}{tparams}({}): {dname}{tparams} {{", args.join(", ")).unwrap();
            ts_inputs(&mut out, program, &ctor.fields);
            let value = format!("{{ {} }}", inits.join(", "));
            if data.is_unique {
                writeln!(out, "  return $beanIssue<{dname}{tparams}>({value}, \"{dname}\");").unwrap();
            } else {
                writeln!(out, "  return {value};").unwrap();
            }
            writeln!(out, "}}").unwrap();
            if safe_name != raw_name {
                writeln!(out, "export {{ {safe_name} as {raw_name} }};").unwrap();
            }
        }
        writeln!(out).unwrap();
    }

    for (f_idx, func) in program.functions.iter().enumerate() {
        if func.template_count() != 0 { continue; }
        let safe_fname = ts_ident(&func.name);
        let f_tparams = ts_type_params(program, &func.type_params);
        let params: Vec<String> = func
            .params
            .iter()
            .map(|(n, t)| format!("{}: {}", ts_ident(n), ts_ty(program, *t)))
            .collect();
        let ret = ts_ty(program, func.ret_ty);
        let checked = func.template != Template::Instance && !func.preconditions.is_empty();
        if checked {
            let args = func.params.iter().map(|(name, _)| ts_ident(name)).collect::<Vec<_>>().join(", ");
            writeln!(out, "export function try_{}{f_tparams}({}): ({ret}) | undefined {{", func.name, params.join(", ")).unwrap();
            for (name, ty) in &func.params {
                if *ty == Type::Int {
                    writeln!(out, "  if (!Number.isSafeInteger({})) return undefined;", ts_ident(name)).unwrap();
                }
            }
            for input in &func.preconditions {
                let predicate = emit_ts_expr(program, &input.predicate, None);
                writeln!(out, "  if (!({predicate})) return undefined;").unwrap();
            }
            writeln!(out, "  return $beanBody_{safe_fname}{f_tparams}({args});\n}}\n").unwrap();
        }
        if safe_fname == func.name && func.template != Template::Instance {
            writeln!(
                out,
                "export function {safe_fname}{f_tparams}({}): {ret} {{",
                params.join(", ")
            )
            .unwrap();
        } else {
            writeln!(
                out,
                "function {safe_fname}{f_tparams}({}): {ret} {{",
                params.join(", ")
            )
            .unwrap();
        }
        if checked {
            let args = func.params.iter().map(|(name, _)| ts_ident(name)).collect::<Vec<_>>().join(", ");
            writeln!(out, "  const $result = try_{}{f_tparams}({args});", func.name).unwrap();
            writeln!(out, "  if ($result === undefined) throw new RangeError(\"invalid input to {}\");", func.name).unwrap();
            writeln!(out, "  return $result;\n}}\n").unwrap();
            writeln!(out, "function $beanBody_{safe_fname}{f_tparams}({}): {ret} {{", params.join(", ")).unwrap();
        }
        ts_inputs(&mut out, program, &func.params);
        match &func.body {
            FuncBody::Expr(expr) => {
                let value = emit_ts_expr(program, expr, None);
                writeln!(out, "  return {};", ts_guard(func.ret_ty, value)).unwrap();
            }
            FuncBody::Fold {
                scrutinee,
                data_idx,
                arms,
            } => {
                let scrut_name = ts_ident(&func.params[*scrutinee].0);
                writeln!(out, "  switch ({scrut_name}.tag) {{").unwrap();
                for arm in arms {
                    let ctor = &program.types[*data_idx].constructors[arm.ctor_idx];
                    writeln!(out, "    case \"{}\": {{", ctor.name).unwrap();
                    for (i, (b, &is_rec)) in arm
                        .bindings
                        .iter()
                        .zip(&arm.is_recursive_field)
                        .enumerate()
                    {
                        if b == "_" {
                            continue;
                        }
                        let fprop = &ctor.fields[i].0;
                        let sb = ts_ident(b);
                        if is_rec {
                            let mut rec_args = Vec::new();
                            for (pi, (pn, _)) in func.params.iter().enumerate() {
                                if pi == *scrutinee {
                                    rec_args.push(format!("{scrut_name}.{fprop}"));
                                } else {
                                    rec_args.push(ts_ident(pn));
                                }
                            }
                            writeln!(
                                out,
                                "      const {sb} = {safe_fname}({});",
                                rec_args.join(", ")
                            )
                            .unwrap();
                        } else {
                            writeln!(out, "      const {sb} = {scrut_name}.{fprop};").unwrap();
                        }
                    }
                    writeln!(
                        out,
                        "      return {};",
                        emit_ts_expr(program, &arm.body, None)
                    )
                    .unwrap();
                    writeln!(out, "    }}").unwrap();
                }
                writeln!(out, "  }}").unwrap();
            }
            FuncBody::Bend {
                state_params,
                cond,
                base,
                step,
            } => {
                writeln!(out, "  if ({}) {{", emit_ts_expr(program, cond, None)).unwrap();
                writeln!(out, "    return {};", emit_ts_expr(program, base, None)).unwrap();
                writeln!(out, "  }}").unwrap();
                writeln!(
                    out,
                    "  return {};",
                    emit_ts_expr(program, step, Some((f_idx, state_params.as_slice())))
                )
                .unwrap();
            }
        }
        writeln!(out, "}}").unwrap();
        if safe_fname != func.name {
            writeln!(out, "export {{ {safe_fname} as {} }};", func.name).unwrap();
        }
        writeln!(out).unwrap();
    }
    for rf in &program.refinements {
        let lower = rf.name.to_ascii_lowercase();
        let tparams = ts_type_params(program, &rf.type_params);
        let bty = ts_ty(program, rf.base_ty);
        let v = ts_ident(&rf.var_name);
        let pred = emit_ts_expr(program, &rf.pred, None);
        let mut sig_params: Vec<String> = rf
            .index_params
            .iter()
            .map(|(n, t)| format!("{}: {}", ts_ident(n), ts_ty(program, *t)))
            .collect();
        sig_params.push(format!("{v}: {bty}"));
        let mut call_args: Vec<String> = rf
            .index_params
            .iter()
            .map(|(n, _)| ts_ident(n))
            .collect();
        call_args.push(v.clone());
        writeln!(
            out,
            "export function is_{lower}{tparams}({}): boolean {{",
            sig_params.join(", ")
        )
        .unwrap();
        for (name, ty) in &rf.index_params {
            if *ty == Type::Int {
                writeln!(out, "  if (!Number.isSafeInteger({})) return false;", ts_ident(name)).unwrap();
            }
        }
        if rf.base_ty == Type::Int {
            writeln!(out, "  if (!Number.isSafeInteger({v})) return false;").unwrap();
        }
        writeln!(out, "  return {pred};").unwrap();
        writeln!(out, "}}\n").unwrap();
        writeln!(
            out,
            "export function check_{lower}{tparams}({}): {bty} | undefined {{",
            sig_params.join(", ")
        )
        .unwrap();
        writeln!(
            out,
            "  return is_{lower}({}) ? {v} : undefined;",
            call_args.join(", ")
        )
        .unwrap();
        writeln!(out, "}}\n").unwrap();
    }
    out
}

fn emit_ts_expr(
    program: &Program,
    expr: &Expr,
    bend_ctx: Option<(usize, &[usize])>,
) -> String {
    match expr {
        Expr::Int(n) if n.unsigned_abs() >= 1 << 53 => format!("$beanInt({n})"),
        Expr::Int(n) => format!("{n}"),
        Expr::Bool(b) => format!("{b}"),
        Expr::Var(v) => ts_ident(v),
        Expr::Ctor {
            data_idx,
            ctor_idx,
            type_args,
            args,
        } => {
            let cname = ts_ident(&ts_ctor_fn(program, *data_idx, *ctor_idx));
            let targs_str = if type_args.is_empty() {
                String::new()
            } else {
                let ts: Vec<String> = type_args.iter().map(|t| ts_ty(program, *t)).collect();
                format!("<{}>", ts.join(", "))
            };
            let rendered: Vec<String> = args
                .iter()
                .map(|a| emit_ts_expr(program, a, bend_ctx))
                .collect();
            format!("{cname}{targs_str}({})", rendered.join(", "))
        }
        Expr::Call { func_idx, args, .. } => {
            let fname = ts_ident(&program.functions[*func_idx].name);
            let rendered: Vec<String> = args
                .iter()
                .map(|a| emit_ts_expr(program, a, bend_ctx))
                .collect();
            format!("{fname}({})", rendered.join(", "))
        }
        Expr::FuncRef(func_idx) => ts_ident(&program.functions[*func_idx].name),
        Expr::Lambda {
            params,
            ret_ty,
            body,
            ..
        } => {
            let ps: Vec<String> = params
                .iter()
                .map(|(n, t)| format!("{n}: {}", ts_ty(program, *t)))
                .collect();
            let rt = ts_ty(program, *ret_ty);
            let b = emit_ts_expr(program, body, bend_ctx);
            format!("(({}): {rt} => ({b}))", ps.join(", "))
        }
        Expr::Apply { callee, args } => {
            let c = emit_ts_expr(program, callee, bend_ctx);
            let rendered: Vec<String> = args
                .iter()
                .map(|a| emit_ts_expr(program, a, bend_ctx))
                .collect();
            format!("({c})({})", rendered.join(", "))
        }
        Expr::Fork { args } => {
            let (f_idx, state_params) = bend_ctx.expect("fork outside bend");
            let func = &program.functions[f_idx];
            let mut call_args = Vec::new();
            for (i, (pname, _)) in func.params.iter().enumerate() {
                if let Some(pos) = state_params.iter().position(|&sp| sp == i) {
                    call_args.push(emit_ts_expr(program, &args[pos], None));
                } else {
                    call_args.push(ts_ident(pname));
                }
            }
            format!("{}({})", ts_ident(&func.name), call_args.join(", "))
        }
        Expr::BinOp(op, a, b) if arithmetic(*op).is_some() => {
            let left = emit_ts_expr(program, a, bend_ctx);
            let right = emit_ts_expr(program, b, bend_ctx);
            let symbol = rust_binop(*op);
            if matches!(op, BinOp::Div | BinOp::Mod) {
                format!("$beanInt(Number(BigInt($beanInt({left})) {symbol} BigInt($beanInt({right}))))")
            } else {
                format!("$beanInt($beanInt({left}) {symbol} $beanInt({right}))")
            }
        }
        Expr::BinOp(BinOp::Eq, a, b) => format!(
            "beanEqual({}, {})",
            emit_ts_expr(program, a, bend_ctx),
            emit_ts_expr(program, b, bend_ctx)
        ),
        Expr::BinOp(BinOp::Ne, a, b) => format!(
            "!beanEqual({}, {})",
            emit_ts_expr(program, a, bend_ctx),
            emit_ts_expr(program, b, bend_ctx)
        ),
        Expr::BinOp(op, a, b) => format!(
            "({} {} {})",
            emit_ts_expr(program, a, bend_ctx),
            rust_binop(*op),
            emit_ts_expr(program, b, bend_ctx)
        ),
        Expr::UnOp(UnOp::Neg, a) => format!("$beanInt(-$beanInt({}))", emit_ts_expr(program, a, bend_ctx)),
        Expr::UnOp(UnOp::Not, a) => format!("(!({}))", emit_ts_expr(program, a, bend_ctx)),
        Expr::If {
            cond,
            then_br,
            else_br,
        } => format!(
            "({} ? {} : {})",
            emit_ts_expr(program, cond, bend_ctx),
            emit_ts_expr(program, then_br, bend_ctx),
            emit_ts_expr(program, else_br, bend_ctx)
        ),
        Expr::Let { name, value, body, .. } => {
            let sname = ts_ident(name);
            format!(
                "(() => {{ const {sname} = {}; return {}; }})()",
                emit_ts_expr(program, value, bend_ctx),
                emit_ts_expr(program, body, bend_ctx)
            )
        }
        Expr::ParLet {
            name1,
            val1,
            name2,
            val2,
            body,
            ..
        } => {
            let s1 = ts_ident(name1);
            let s2 = ts_ident(name2);
            format!(
                "(() => {{ const {s1} = {}; const {s2} = {}; return {}; }})()",
                emit_ts_expr(program, val1, bend_ctx),
                emit_ts_expr(program, val2, bend_ctx),
                emit_ts_expr(program, body, bend_ctx)
            )
        }
        Expr::Print { msg, value, body } => {
            let b = emit_ts_expr(program, body, bend_ctx);
            match (msg, value) {
                (Some(m), Some(v)) => format!(
                    "(() => {{ console.log(\"%s\", {}, {}); return {b}; }})()",
                    quote(m),
                    emit_ts_expr(program, v, bend_ctx)
                ),
                (Some(m), None) => format!("(() => {{ console.log({}); return {b}; }})()", quote(m)),
                (None, Some(v)) => format!(
                    "(() => {{ console.log({}); return {b}; }})()",
                    emit_ts_expr(program, v, bend_ctx)
                ),
                (None, None) => format!("(() => {{ console.log(); return {b}; }})()"),
            }
        }
        Expr::Match {
            scrutinee,
            data_idx,
            arms,
            ..
        } => {
            let mut s = format!(
                "((__m) => {{ switch (__m.tag) {{ "
            );
            for arm in arms {
                match &arm.pattern {
                    Pattern::Ctor {
                        ctor_idx, bindings, ..
                    } => {
                        let ctor = &program.types[*data_idx].constructors[*ctor_idx];
                        write!(s, "case \"{}\": {{ ", ctor.name).unwrap();
                        for (i, b) in bindings.iter().enumerate() {
                            if b != "_" {
                                let fprop = &ctor.fields[i].0;
                                write!(s, "const {b} = __m.{fprop}; ").unwrap();
                            }
                        }
                        write!(s, "return {}; }} ", emit_ts_expr(program, &arm.body, bend_ctx))
                            .unwrap();
                    }
                    Pattern::Wildcard => {
                        write!(
                            s,
                            "default: return {}; ",
                            emit_ts_expr(program, &arm.body, bend_ctx)
                        )
                        .unwrap();
                    }
                }
            }
            let value = emit_ts_expr(program, scrutinee, bend_ctx);
            let data = &program.types[*data_idx];
            if data.is_unique {
                write!(s, "}} }})($beanMove({value}, \"{}\"))", pascal_case(&data.name)).unwrap();
            } else {
                write!(s, "}} }})({value})").unwrap();
            }
            s
        }
    }
}

// ============================================================================
// Scalar compute shaders for WebGPU export and native OpenGL ES dispatch
// ============================================================================

fn wgsl_scalar_ty(ty: Type) -> Option<&'static str> {
    match ty {
        Type::Int => Some("i32"),
        Type::Bool => Some("bool"),
        _ => None,
    }
}

fn is_shader_expr(expr: &Expr, eligible: &HashSet<usize>, statement: bool) -> bool {
    let scalar = |e: &Expr| is_shader_expr(e, eligible, false);
    match expr {
        Expr::Int(n) => i32::try_from(*n).is_ok(),
        Expr::Bool(_) | Expr::Var(_) => true,
        Expr::Call { func_idx, args, .. } => eligible.contains(func_idx) && args.iter().all(scalar),
        Expr::BinOp(_, a, b) => scalar(a) && scalar(b),
        Expr::UnOp(_, a) => scalar(a),
        Expr::If { cond, then_br, else_br } => {
            scalar(cond)
                && is_shader_expr(then_br, eligible, statement)
                && is_shader_expr(else_br, eligible, statement)
        }
        Expr::Let { value, body, .. } if statement => {
            scalar(value) && is_shader_expr(body, eligible, true)
        }
        Expr::ParLet { val1, val2, body, .. } if statement => {
            scalar(val1) && scalar(val2) && is_shader_expr(body, eligible, true)
        }
        _ => false,
    }
}

fn shader_binop(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::Div => "/",
        BinOp::Mod => "%",
        BinOp::Eq => "==",
        BinOp::Ne => "!=",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Gt => ">",
        BinOp::Ge => ">=",
        BinOp::And => "&&",
        BinOp::Or => "||",
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Shader {
    Wgsl,
    Glsl,
    OpenCl,
    Metal,
    Cuda,
}

impl Shader {
    fn var(self, n: &str) -> String {
        match self {
            Self::Wgsl => n.into(),
            _ => format!("v_{n}"),
        }
    }
    fn ty(self, t: Type) -> &'static str {
        if self != Self::Wgsl && t == Type::Int {
            "int"
        } else {
            wgsl_scalar_ty(t).unwrap()
        }
    }
    fn function(self, program: &Program, idx: usize) -> String {
        match self {
            Self::Wgsl => program.functions[idx].name.clone(),
            _ => format!("f{idx}"),
        }
    }
    fn local(self, n: &str, t: Type) -> String {
        let kind = if self == Self::Wgsl {
            "let"
        } else {
            self.ty(t)
        };
        format!("{kind} {}", self.var(n))
    }
    fn expr(self, program: &Program, expr: &Expr) -> String {
        match expr {
            Expr::Int(n) if self != Self::Wgsl => n.to_string(),
            Expr::Int(n) => format!("{n}i"),
            Expr::Bool(b) => if *b { "true" } else { "false" }.to_string(),
            Expr::Var(v) => self.var(v),
            Expr::Call { func_idx, args, .. } => {
                let fname = self.function(program, *func_idx);
                let rendered: Vec<String> = args.iter().map(|a| self.expr(program, a)).collect();
                format!("{fname}({})", rendered.join(", "))
            }
            Expr::BinOp(op, a, b) => format!(
                "({} {} {})",
                self.expr(program, a),
                shader_binop(*op),
                self.expr(program, b)
            ),
            Expr::UnOp(UnOp::Neg, a) => format!("(-({}))", self.expr(program, a)),
            Expr::UnOp(UnOp::Not, a) => format!("(!({}))", self.expr(program, a)),
            Expr::If {
                cond,
                then_br,
                else_br,
            } if self != Self::Wgsl => format!(
                "({} ? {} : {})",
                self.expr(program, cond),
                self.expr(program, then_br),
                self.expr(program, else_br)
            ),
            Expr::If {
                cond,
                then_br,
                else_br,
            } => format!(
                "select({}, {}, {})",
                self.expr(program, else_br),
                self.expr(program, then_br),
                self.expr(program, cond)
            ),
            _ => unreachable!("only eligible scalar expressions reach shader emission"),
        }
    }

    fn statement(self, program: &Program, expr: &Expr, indent: usize, out: &mut String) {
        let pad = " ".repeat(indent);
        match expr {
            Expr::Let {
                name,
                value,
                body,
                ty,
            } => {
                writeln!(
                    out,
                    "{pad}{} = {};",
                    self.local(name, *ty),
                    self.expr(program, value)
                )
                .unwrap();
                self.statement(program, body, indent, out);
            }
            Expr::ParLet {
                types,
                name1,
                val1,
                name2,
                val2,
                body,
                ..
            } => {
                writeln!(
                    out,
                    "{pad}{} = {};",
                    self.local(name1, types.0),
                    self.expr(program, val1)
                )
                .unwrap();
                writeln!(
                    out,
                    "{pad}{} = {};",
                    self.local(name2, types.1),
                    self.expr(program, val2)
                )
                .unwrap();
                self.statement(program, body, indent, out);
            }
            Expr::If {
                cond,
                then_br,
                else_br,
            } => {
                writeln!(out, "{pad}if ({}) {{", self.expr(program, cond)).unwrap();
                self.statement(program, then_br, indent + 2, out);
                writeln!(out, "{pad}}} else {{").unwrap();
                self.statement(program, else_br, indent + 2, out);
                writeln!(out, "{pad}}}").unwrap();
            }
            other => {
                writeln!(out, "{pad}return {};", self.expr(program, other)).unwrap();
            }
        }
    }

    fn helpers(self, program: &Program, emitted_order: &[usize], out: &mut String) {
        // Emit pure helper functions
        for &idx in emitted_order {
            let func = &program.functions[idx];
            let params: Vec<_> = func
                .params
                .iter()
                .map(|(n, t)| match self {
                    Self::Wgsl => format!("{n}: {}", self.ty(*t)),
                    _ => self.local(n, *t),
                })
                .collect();
            let ret = self.ty(func.ret_ty);
            let id = self.function(program, idx);
            let params = params.join(", ");
            match self {
                Self::Wgsl => writeln!(out, "fn {id}({params}) -> {ret} {{"),
                Self::Cuda => writeln!(out, "__device__ {ret} {id}({params}) {{"),
                _ => writeln!(out, "{ret} {id}({params}) {{"),
            }
            .unwrap();
            if let FuncBody::Expr(expr) = &func.body {
                self.statement(program, expr, 2, out);
            }
            writeln!(out, "}}\n").unwrap();
        }
    }
}

fn shader_functions(program: &Program) -> Vec<usize> {
    // A template instance can follow its caller. Emit dependencies first.
    let mut eligible = HashSet::new();
    let mut order = Vec::new();
    loop {
        let before = order.len();
        for (i, f) in program.functions.iter().enumerate() {
            if eligible.contains(&i) || f.is_io || f.is_recursive() || !f.type_params.is_empty()
                || wgsl_scalar_ty(f.ret_ty).is_none()
                || f.params.iter().any(|(_, ty)| wgsl_scalar_ty(*ty).is_none())
            {
                continue;
            }
            if let FuncBody::Expr(expr) = &f.body {
                if is_shader_expr(expr, &eligible, true) {
                    eligible.insert(i);
                    order.push(i);
                }
            }
        }
        if before == order.len() {
            return order;
        }
    }
}

fn native_shader(program: &Program, idx: usize, dialect: Shader) -> Result<String, String> {
    let order = shader_functions(program);
    let func = &program.functions[idx];
    if !order.contains(&idx) {
        return Err(format!("'{}' cannot run on WebGPU or native compute. Use a pure, non-recursive scalar function",func.name));
    }
    let mut out = match dialect {
        Shader::OpenCl => String::new(),
        Shader::Wgsl | Shader::Metal | Shader::Cuda => unreachable!(),
        Shader::Glsl => String::from(
            r#"#version 310 es
precision highp int;
layout(local_size_x=64) in;
layout(std430,binding=0) readonly buffer Source { int src[]; };
layout(std430,binding=1) writeonly buffer Destination { int dst[]; };
layout(location=0) uniform uint count;
"#,
        ),
    };
    dialect.helpers(program, &order, &mut out);
    if dialect == Shader::OpenCl {
        out.push_str("__kernel void bean_batch(__global const int *src, __global int *dst, uint count) {\n  uint i = get_global_id(0);\n");
    } else {
        out.push_str("void main() {\n  uint i = gl_GlobalInvocationID.x;\n");
    }
    batch_body(&mut out, idx, func.params.len() == 1);
    Ok(out)
}

fn batch_body(out: &mut String, idx: usize, map: bool) {
    if map {
        writeln!(out, "  if (i < count) dst[i] = f{idx}(src[i]);").unwrap();
    } else {
        out.push_str("  if (i >= count / 2u + count % 2u) return;\n  uint j = 2u * i;\n");
        writeln!(out, "  dst[i] = j+1u < count ? f{idx}(src[j],src[j+1u]) : src[j];").unwrap();
    }
    out.push_str("}\n");
}

fn generate_device_kernels(program: &Program, dialect: Shader) -> Result<String, String> {
    let order = shader_functions(program);
    let mut out = match dialect {
        Shader::Metal => String::from("#include <metal_stdlib>\nusing namespace metal;\n"),
        Shader::Cuda => String::from("typedef unsigned int uint;\n"),
        _ => unreachable!(),
    };
    dialect.helpers(program, &order, &mut out);
    let mut emitted = false;
    for idx in order {
        let func = &program.functions[idx];
        if func.template == Template::Instance || func.ret_ty != Type::Int
            || !func.params.iter().all(|(_, ty)| *ty == Type::Int) {
            continue;
        }
        let operation = match func.params.len() {
            1 => "map",
            2 => "reduce",
            _ => continue,
        };
        let entry = format!("{operation}_{}", func.name);
        match dialect {
            Shader::Metal => writeln!(out, "kernel void {entry}(device const int *src [[buffer(0)]], device int *dst [[buffer(1)]], constant uint &count [[buffer(2)]], uint i [[thread_position_in_grid]]) {{"),
            Shader::Cuda => writeln!(out, "extern \"C\" __global__ void {entry}(const int *src, int *dst, uint count) {{\n  uint i = blockIdx.x * blockDim.x + threadIdx.x;"),
            _ => unreachable!(),
        }.unwrap();
        batch_body(&mut out, idx, func.params.len() == 1);
        emitted = true;
    }
    if !emitted {
        return Err("no pure scalar functions to export as map or reduction kernels".into());
    }
    Ok(out)
}

pub fn generate_glsl(program: &Program, idx: usize) -> Result<String, String> {
    native_shader(program, idx, Shader::Glsl)
}

pub fn generate_opencl(program: &Program, idx: usize) -> Result<String, String> {
    native_shader(program, idx, Shader::OpenCl)
}

fn generate_wgsl(program: &Program) -> String {
    let mut out = String::new();
    writeln!(
        out,
        "// Generated by Bean (WebGPU WGSL Compute Shaders) from program '{}'.",
        program.name
    )
    .unwrap();
    writeln!(
        out,
        "// Pure scalar functions use 32-bit integers. Input conditions are checked by bean gpu.\n"
    )
    .unwrap();
    writeln!(
        out,
        "@group(0) @binding(0) var<storage, read> input_buf: array<i32>;"
    )
    .unwrap();
    writeln!(
        out,
        "@group(0) @binding(1) var<storage, read_write> output_buf: array<i32>;"
    )
    .unwrap();
    writeln!(out, "var<workgroup> shared_reduce: array<i32, 64>;\n").unwrap();

    let emitted_order = shader_functions(program);
    Shader::Wgsl.helpers(program, &emitted_order, &mut out);

    // Auto-emit @compute map kernels for every unary Int -> Int pure function
    for &idx in &emitted_order {
        let func = &program.functions[idx];
        if func.template == Template::Instance { continue; }
        if func.params.len() == 1 && func.params[0].1 == Type::Int && func.ret_ty == Type::Int {
            writeln!(out, "@compute @workgroup_size(64)").unwrap();
            writeln!(
                out,
                "fn map_{}(@builtin(global_invocation_id) gid: vec3<u32>) {{",
                func.name
            )
            .unwrap();
            writeln!(out, "  let idx = gid.x;").unwrap();
            writeln!(
                out,
                "  if (idx < arrayLength(&input_buf) && idx < arrayLength(&output_buf)) {{"
            )
            .unwrap();
            writeln!(out, "    output_buf[idx] = {}(input_buf[idx]);", func.name).unwrap();
            writeln!(out, "  }}").unwrap();
            writeln!(out, "}}\n").unwrap();
        }
    }

    // Auto-emit parallel shared-memory tree reduction kernels for binary (Int, Int) -> Int functions
    let mut emitted_reducer = false;
    for &idx in &emitted_order {
        let func = &program.functions[idx];
        if func.template == Template::Instance { continue; }
        if func.params.len() == 2
            && func.params[0].1 == Type::Int
            && func.params[1].1 == Type::Int
            && func.ret_ty == Type::Int
        {
            emitted_reducer = true;
            emit_wgsl_reduce_kernel(&mut out, &format!("reduce_{}", func.name), Some(&func.name));
        }
    }
    if !emitted_reducer {
        emit_wgsl_reduce_kernel(&mut out, "reduce_sum", None);
    }

    out
}

fn emit_wgsl_reduce_kernel(out: &mut String, kernel_name: &str, combine_fn: Option<&str>) {
    writeln!(out, "@compute @workgroup_size(64)").unwrap();
    writeln!(out, "fn {kernel_name}(").unwrap();
    writeln!(out, "  @builtin(global_invocation_id) gid: vec3<u32>,").unwrap();
    writeln!(out, "  @builtin(local_invocation_id) lid: vec3<u32>,").unwrap();
    writeln!(out, "  @builtin(workgroup_id) wid: vec3<u32>,").unwrap();
    writeln!(out, ") {{").unwrap();
    writeln!(out, "  let idx = gid.x;").unwrap();
    writeln!(out, "  let tid = lid.x;").unwrap();
    writeln!(out, "  if (idx < arrayLength(&input_buf)) {{").unwrap();
    writeln!(out, "    shared_reduce[tid] = input_buf[idx];").unwrap();
    writeln!(out, "  }}").unwrap();
    // Pair adjacent values. An unmatched tail advances without an invented identity.
    writeln!(out, "  workgroupBarrier();").unwrap();
    writeln!(out, "  for (var stride = 1u; stride < 64u; stride *= 2u) {{").unwrap();
    writeln!(out, "    let left = tid * 2u * stride;").unwrap();
    writeln!(out, "    let right = left + stride;").unwrap();
    writeln!(out, "    if (right < 64u && wid.x * 64u + right < arrayLength(&input_buf)) {{").unwrap();
    match combine_fn {
        Some(f) => writeln!(
            out,
            "      shared_reduce[left] = {f}(shared_reduce[left], shared_reduce[right]);"
        )
        .unwrap(),
        None => writeln!(
            out,
            "      shared_reduce[left] = shared_reduce[left] + shared_reduce[right];"
        )
        .unwrap(),
    }
    writeln!(out, "    }}").unwrap();
    writeln!(out, "    workgroupBarrier();").unwrap();
    writeln!(out, "  }}").unwrap();
    writeln!(out, "  if (tid == 0u && wid.x < arrayLength(&output_buf)) {{").unwrap();
    writeln!(out, "    output_buf[wid.x] = shared_reduce[0u];").unwrap();
    writeln!(out, "  }}").unwrap();
    writeln!(out, "}}\n").unwrap();
}
