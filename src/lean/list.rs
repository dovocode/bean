//! A stable, one-line index of the checked program and its imports.
use super::ast::{Program, Type};
use std::fmt::Write;

pub fn declarations(program: &Program) -> String {
    let generics = |vars: &[usize]| {
        if vars.is_empty() {
            return String::new();
        }
        let names = vars
            .iter()
            .map(|&i| {
                let name = &program.type_var_names[i];
                if program.single_use_vars.contains(&i) {
                    format!("single-use {name}")
                } else {
                    name.clone()
                }
            })
            .collect::<Vec<_>>();
        format!("<{}>", names.join(", "))
    };
    let inputs = |fields: &[(String, Type)]| {
        let args = fields
            .iter()
            .map(|(name, ty)| format!("{name}: {}", program.type_name(*ty)))
            .collect::<Vec<_>>();
        format!("({})", args.join(", "))
    };
    let mut out = format!("program {}\n", program.name);
    for ty in &program.types {
        let mode = if ty.is_unique { "single-use " } else { "" };
        writeln!(out, "{mode}enum {}{}", ty.name, generics(&ty.type_params)).unwrap();
        for ctor in &ty.constructors {
            let fields = if ctor.fields.is_empty() {
                String::new()
            } else {
                inputs(&ctor.fields)
            };
            writeln!(out, "  {}{fields}", ctor.name).unwrap();
        }
    }
    for ty in &program.refinements {
        writeln!(
            out,
            "refinement {}{}{} of {}",
            ty.name,
            generics(&ty.type_params),
            inputs(&ty.index_params),
            program.type_name(ty.base_ty)
        )
        .unwrap();
    }
    for f in &program.functions {
        let mode = if f.is_io { "io " } else { "" };
        write!(
            out,
            "{mode}function {}{}{} -> {}",
            f.name,
            generics(&f.type_params),
            inputs(&f.params),
            program.type_name(f.ret_ty)
        )
        .unwrap();
        if !f.preconditions.is_empty() {
            write!(out, " [preconditions = {}]", f.preconditions.len()).unwrap();
        }
        out.push('\n');
    }
    for law in &program.theorems {
        let kind = if law.is_law { "law" } else { "guarantee" };
        writeln!(
            out,
            "{kind} {}{}{}",
            law.name,
            generics(&law.type_params),
            inputs(&law.params)
        )
        .unwrap();
    }
    out
}
