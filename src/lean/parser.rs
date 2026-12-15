use std::collections::{HashMap, HashSet};
use std::path::Path;

use super::ast::*;

mod calls;
mod positivity;
mod templates;
pub use templates::specialize;

#[derive(Debug, Clone, PartialEq, Eq)]
enum Tok {
    Word(String),
    Int(i64),
    LParen,
    RParen,
    Comma,
    Colon,
    Dot,
    Arrow,    // ->
    FatArrow, // =>
    Pipe,     // |>
    Assign,   // =
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Underscore,
}

impl Tok {
    fn is_word(&self, s: &str) -> bool {
        matches!(self, Tok::Word(w) if w == s)
    }
}

fn tokenize(text: &str, line_no: usize) -> Result<Vec<Tok>, String> {
    let mut out = Vec::new();
    let bytes = text.as_bytes();
    let mut i = 0;
    while i < text.len() {
        let slice = &text[i..];
        let ch = slice.chars().next().unwrap();
        if ch.is_whitespace() {
            i += ch.len_utf8();
            continue;
        }
        if slice.starts_with("->") {
            out.push(Tok::Arrow);
            i += 2;
        } else if slice.starts_with("=>") {
            out.push(Tok::FatArrow);
            i += 2;
        } else if slice.starts_with("|>") {
            out.push(Tok::Pipe);
            i += 2;
        } else if slice.starts_with("==") {
            out.push(Tok::Eq);
            i += 2;
        } else if slice.starts_with("!=") {
            out.push(Tok::Ne);
            i += 2;
        } else if slice.starts_with("<=") {
            out.push(Tok::Le);
            i += 2;
        } else if slice.starts_with(">=") {
            out.push(Tok::Ge);
            i += 2;
        } else if ch == '=' {
            out.push(Tok::Assign);
            i += 1;
        } else if ch == '<' {
            out.push(Tok::Lt);
            i += 1;
        } else if ch == '>' {
            out.push(Tok::Gt);
            i += 1;
        } else if ch == '(' {
            out.push(Tok::LParen);
            i += 1;
        } else if ch == ')' {
            out.push(Tok::RParen);
            i += 1;
        } else if ch == ',' {
            out.push(Tok::Comma);
            i += 1;
        } else if ch == ':' {
            out.push(Tok::Colon);
            i += 1;
        } else if ch == '.' {
            out.push(Tok::Dot);
            i += 1;
        } else if ch == '+' {
            out.push(Tok::Plus);
            i += 1;
        } else if ch == '-' {
            out.push(Tok::Minus);
            i += 1;
        } else if ch == '*' {
            out.push(Tok::Star);
            i += 1;
        } else if ch == '/' {
            out.push(Tok::Slash);
            i += 1;
        } else if ch == '%' {
            out.push(Tok::Percent);
            i += 1;
        } else if ch == '_'
            && !bytes
                .get(i + 1)
                .is_some_and(|b| b.is_ascii_alphanumeric() || *b == b'_')
        {
            out.push(Tok::Underscore);
            i += 1;
        } else if ch.is_ascii_digit() {
            let start = i;
            while i < bytes.len() && bytes[i].is_ascii_digit() {
                i += 1;
            }
            let num: i64 = text[start..i]
                .parse()
                .map_err(|_| format!("line {line_no}: invalid integer '{}'", &text[start..i]))?;
            out.push(Tok::Int(num));
        } else if ch.is_ascii_alphabetic() || ch == '_' {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            out.push(Tok::Word(text[start..i].to_string()));
        } else {
            return Err(format!("line {line_no}: unexpected character '{ch}'"));
        }
    }
    Ok(out)
}

struct Line<'a> {
    no: usize,
    indent: usize,
    text: &'a str,
}

fn preprocess_lines(source: &str) -> Result<Vec<Line<'_>>, String> {
    let source = source.strip_prefix('\u{feff}').unwrap_or(source);
    let mut lines = Vec::new();
    for (idx, raw) in source.lines().enumerate() {
        let no = idx + 1;
        if let Some(ch) = raw.chars().find(|&c| {
            matches!(
                c,
                '\r' | '\u{000b}' | '\u{000c}' | '\u{0085}' | '\u{2028}' | '\u{2029}'
            )
        }) {
            return Err(format!(
                "line {no}: unsupported line break character U+{:04X}",
                ch as u32
            ));
        }
        let stripped = crate::text::before_comment(raw).trim_end();
        if stripped.trim().is_empty() {
            continue;
        }
        let mut indent = 0;
        for ch in stripped.chars() {
            match ch {
                ' ' => indent += 1,
                '\t' => {
                    return Err(format!(
                        "line {no}: tabs are not allowed for indentation; use spaces"
                    ));
                }
                c if c.is_whitespace() => {
                    return Err(format!(
                        "line {no}: unsupported whitespace U+{:04X} in indentation",
                        c as u32
                    ));
                }
                _ => break,
            }
        }
        lines.push(Line {
            no,
            indent,
            text: &stripped[indent..],
        });
    }
    Ok(lines)
}

/// Splits an arm line at `=>` or `->` (preferring `=>` so `->` inside bodies isn't mis-split).
fn split_arm_arrow(text: &str) -> Option<(&str, &str)> {
    text.split_once("=>").or_else(|| text.split_once("->"))
}

struct ReusableArgument {
    line: usize,
    function: usize,
    parameter: usize,
    actual: Type,
}

struct BuildCtx {
    types: Vec<DataDecl>,
    type_names: HashMap<String, usize>,
    refinements: Vec<RefinementDecl>,
    refinement_names: HashMap<String, usize>,
    type_var_names: Vec<String>,
    single_use_vars: HashSet<usize>,
    reusable_args: Vec<ReusableArgument>,
    type_apps: Vec<(usize, Vec<Type>)>,
    active_type_vars: HashMap<String, usize>,
    fn_types: Vec<(Vec<Type>, Type)>,
    /// Unqualified ctor_name -> all `(data_idx, ctor_idx)` pairs sharing that name
    ctors: HashMap<String, Vec<(usize, usize)>>,
    functions: Vec<FuncDecl>,
    function_lines: Vec<usize>,
    callback_calls: HashMap<usize, Vec<calls::Site>>,
    callback_instances: HashMap<(usize, Vec<Type>), Vec<calls::Site>>,
    declaration_start: usize,
    mutual_member: Option<usize>,
    func_names: HashMap<String, usize>,
    theorems: Vec<TheoremDecl>,
    thm_names: HashMap<String, usize>,
    in_io_fn: bool,
}

impl Type {
    // A caller can give a reusable function to a helper that calls it at most once.
    fn for_input(self, expected: Type) -> Type {
        match (self, expected) {
            (Type::Fn(sig), Type::OnceFn(_)) => Type::OnceFn(sig),
            _ => self,
        }
    }
}

impl BuildCtx {
    fn new() -> Self {
        Self {
            types: Vec::new(),
            type_names: HashMap::new(),
            refinements: Vec::new(),
            refinement_names: HashMap::new(),
            type_var_names: Vec::new(),
            single_use_vars: HashSet::new(),
            reusable_args: Vec::new(),
            type_apps: Vec::new(),
            active_type_vars: HashMap::new(),
            fn_types: Vec::new(),
            ctors: HashMap::new(),
            functions: Vec::new(),
            function_lines: Vec::new(),
            callback_calls: HashMap::new(),
            callback_instances: HashMap::new(),
            declaration_start: 0,
            mutual_member: None,
            func_names: HashMap::new(),
            theorems: Vec::new(),
            thm_names: HashMap::new(),
            in_io_fn: false,
        }
    }

    fn intern_type_var(&mut self, name: &str, single_use: bool) -> usize {
        if let Some(idx) = self.type_var_names.iter().enumerate()
            .position(|(i, n)| n == name && self.single_use_vars.contains(&i) == single_use)
        {
            idx
        } else {
            let idx = self.type_var_names.len();
            self.type_var_names.push(name.to_string());
            if single_use {
                self.single_use_vars.insert(idx);
            }
            idx
        }
    }

    fn intern_type_app(&mut self, data_idx: usize, args: Vec<Type>) -> Type {
        if args.is_empty() {
            return Type::Data(data_idx);
        }
        if let Some(idx) = self
            .type_apps
            .iter()
            .position(|(d, a)| *d == data_idx && *a == args)
        {
            Type::App(idx)
        } else {
            let idx = self.type_apps.len();
            self.type_apps.push((data_idx, args));
            Type::App(idx)
        }
    }

    fn data_idx_of(&self, ty: Type) -> Option<(usize, Vec<Type>)> {
        match ty {
            Type::Data(d) => Some((d, Vec::new())),
            Type::App(idx) => Some(self.type_apps[idx].clone()),
            _ => None,
        }
    }

    fn infer_single_use(&mut self) {
        loop {
            let mut changed = false;
            for i in 0..self.types.len() {
                let data = &self.types[i];
                if !data.is_unique && data.constructors.iter()
                    .flat_map(|ctor| &ctor.fields)
                    .any(|(_, ty)| self.is_type_unique(*ty))
                {
                    self.types[i].is_unique = true;
                    changed = true;
                }
            }
            if !changed {
                return;
            }
        }
    }

    fn check_reusable_args(&self) -> Result<(), String> {
        for &ReusableArgument { line, function, parameter, actual } in &self.reusable_args {
            if self.is_type_unique(actual) {
                let name = &self.functions[function].name;
                let var = &self.type_var_names[parameter];
                return Err(format!(
                    "line {line}: '{name}' can copy '{var}', but '{}' is single-use. Declare 'single-use {var}' to check that '{name}' uses it at most once",
                    self.type_name(actual)
                ));
            }
        }
        Ok(())
    }

    fn reusable_value(&self, ty: Type) -> bool {
        !matches!(ty, Type::Fn(_) | Type::OnceFn(_)) && !self.is_type_unique(ty)
    }

    fn is_type_unique(&self, ty: Type) -> bool {
        match ty {
            Type::OnceFn(_) => true,
            Type::TypeVar(v) => self.single_use_vars.contains(&v),
            Type::Data(d) => self.types[d].is_unique,
            Type::App(i) => {
                let (d, ref args) = self.type_apps[i];
                self.types[d].is_unique || args.iter().any(|&a| self.is_type_unique(a))
            }
            _ => false,
        }
    }

    fn subst_type(&mut self, ty: Type, subst: &HashMap<usize, Type>) -> Type {
        match ty {
            Type::TypeVar(v) => subst.get(&v).copied().unwrap_or(ty),
            Type::App(idx) => {
                let (d, args) = self.type_apps[idx].clone();
                let new_args: Vec<Type> = args
                    .into_iter()
                    .map(|a| self.subst_type(a, subst))
                    .collect();
                self.intern_type_app(d, new_args)
            }
            Type::Fn(idx) | Type::OnceFn(idx) => {
                let (params, ret) = self.fn_types[idx].clone();
                let new_params: Vec<Type> = params
                    .into_iter()
                    .map(|p| self.subst_type(p, subst))
                    .collect();
                let new_ret = self.subst_type(ret, subst);
                let fidx = self.intern_fn_type(new_params, new_ret);
                if matches!(ty, Type::OnceFn(_)) { Type::OnceFn(fidx) } else { Type::Fn(fidx) }
            }
            other => other,
        }
    }

    // Called by walk for both proof obligations and executable template bodies.
    fn subst_node_types(&mut self, node: &mut Expr, subst: &HashMap<usize, Type>) {
        let mut resolve = |ty: &mut Type| *ty = self.subst_type(*ty, subst);
        match node {
            Expr::Call { type_args, .. }
            | Expr::Ctor { type_args, .. }
            | Expr::Match { scrut_type_args: type_args, .. } => {
                type_args.iter_mut().for_each(resolve);
            }
            Expr::Lambda { params, ret_ty, .. } => {
                for (_, ty) in params {
                    resolve(ty);
                }
                resolve(ret_ty);
            }
            Expr::Let { ty, .. } => resolve(ty),
            Expr::ParLet { types, .. } => {
                resolve(&mut types.0);
                resolve(&mut types.1);
            }
            _ => {}
        }
    }

    fn unify_type(&self, pat: Type, actual: Type, subst: &mut HashMap<usize, Type>) -> bool {
        match (pat, actual) {
            (Type::TypeVar(v), _) => {
                if let Some(&prev) = subst.get(&v) {
                    prev == actual
                } else {
                    subst.insert(v, actual);
                    true
                }
            }
            (Type::App(pi), Type::App(ai)) => {
                let (pd, ref pargs) = self.type_apps[pi];
                let (ad, ref aargs) = self.type_apps[ai];
                pd == ad
                    && pargs.len() == aargs.len()
                    && pargs
                        .iter()
                        .zip(aargs)
                        .all(|(&p, &a)| self.unify_type(p, a, subst))
            }
            (Type::Fn(pi), Type::Fn(ai)) | (Type::OnceFn(pi), Type::OnceFn(ai)) => {
                let (ref pp, pr) = self.fn_types[pi];
                let (ref ap, ar) = self.fn_types[ai];
                pp.len() == ap.len()
                    && pp
                        .iter()
                        .zip(ap)
                        .all(|(&p, &a)| self.unify_type(p, a, subst))
                    && self.unify_type(pr, ar, subst)
            }
            (a, b) => a == b,
        }
    }

    fn ctor_field_types(&mut self, data_idx: usize, ctor_idx: usize, type_args: &[Type]) -> Vec<Type> {
        let ctor = &self.types[data_idx].constructors[ctor_idx];
        if let Some(fields) = ctor.instances.get(type_args) {
            return fields.clone();
        }
        let tparams = self.types[data_idx].type_params.clone();
        let fields: Vec<Type> = ctor.fields
            .iter()
            .map(|(_, t)| *t)
            .collect();
        if tparams.is_empty() || type_args.is_empty() {
            return fields;
        }
        let subst: HashMap<usize, Type> = tparams
            .into_iter()
            .zip(type_args.iter().copied())
            .collect();
        let resolved: Vec<_> = fields
            .into_iter()
            .map(|t| self.subst_type(t, &subst))
            .collect();
        self.types[data_idx].constructors[ctor_idx].instances
            .insert(type_args.to_vec(), resolved.clone());
        resolved
    }

    fn intern_fn_type(&mut self, params: Vec<Type>, ret: Type) -> usize {
        if let Some(idx) = self
            .fn_types
            .iter()
            .position(|(p, r)| *p == params && *r == ret)
        {
            idx
        } else {
            let idx = self.fn_types.len();
            self.fn_types.push((params, ret));
            idx
        }
    }

    fn resolve_type(&self, name: &str, line_no: usize) -> Result<Type, String> {
        match name {
            "Int" => Ok(Type::Int),
            "Bool" => Ok(Type::Bool),
            other => {
                if let Some(&tv) = self.active_type_vars.get(other) {
                    return Ok(Type::TypeVar(tv));
                }
                if let Some(&d_idx) = self.type_names.get(other) {
                    if !self.types[d_idx].type_params.is_empty() {
                        return Err(format!(
                            "line {line_no}: generic type '{other}' requires {} type argument(s), e.g. '{other}<Int>'",
                            self.types[d_idx].type_params.len()
                        ));
                    }
                    return Ok(Type::Data(d_idx));
                }
                if let Some(&r_idx) = self.refinement_names.get(other) {
                    let r = &self.refinements[r_idx];
                    if !r.type_params.is_empty() {
                        return Err(format!(
                            "line {line_no}: generic refinement type '{other}' requires {} type argument(s)",
                            r.type_params.len()
                        ));
                    }
                    return Ok(r.base_ty);
                }
                Err(format!("line {line_no}: unknown type '{other}'"))
            }
        }
    }

    fn signature_type(
        &mut self,
        tokens: &[Tok],
        line: usize,
        env: &HashMap<String, Type>,
    ) -> Result<(Type, Option<(String, String, Expr)>), String> {
        if let [a, Tok::Minus, b, rest @ ..] = tokens {
            if a.is_word("single") && b.is_word("use") {
                let Type::Fn(sig) = self.resolve_type_toks(rest, line)? else {
                    return Err(format!("line {line}: expected 'single-use fn(...) -> Type'"));
                };
                return Ok((Type::OnceFn(sig), None));
            }
        }
        self.resolve_type_toks_refined(tokens, line, env)
    }

    /// Resolves a type token slice (including value-indexed dependent types like
    /// `SizedList<T>(n + m)` or `InRange(lo, hi)`) and returns `(base_ty, Option<(name, var, pred)>)`.
    fn resolve_type_toks_refined(
        &mut self,
        toks: &[Tok],
        line_no: usize,
        env: &HashMap<String, Type>,
    ) -> Result<(Type, Option<(String, String, Expr)>), String> {
        if let Some(Tok::Word(rname)) = toks.first() {
            if let Some(&r_idx) = self.refinement_names.get(rname) {
                let r = self.refinements[r_idx].clone();
                let mut cursor = 1usize;
                let mut targs = Vec::new();
                if matches!(toks.get(cursor), Some(Tok::Lt)) {
                    let mut depth = 0usize;
                    let mut close_gt = None;
                    for (i, t) in toks.iter().enumerate().skip(cursor) {
                        match t {
                            Tok::Lt => depth += 1,
                            Tok::Gt => {
                                depth -= 1;
                                if depth == 0 {
                                    close_gt = Some(i);
                                    break;
                                }
                            }
                            _ => {}
                        }
                    }
                    let Some(gt) = close_gt else {
                        return Err(format!("line {line_no}: unclosed '<' in type '{rname}'"));
                    };
                    let inner = &toks[cursor + 1..gt];
                    for chunk in split_top_level_commas(inner) {
                        targs.push(self.resolve_type_toks(chunk, line_no)?);
                    }
                    cursor = gt + 1;
                }
                if targs.len() != r.type_params.len() {
                    return Err(format!(
                        "line {line_no}: refinement type '{rname}' expects {} type argument(s), got {}",
                        r.type_params.len(),
                        targs.len()
                    ));
                }
                let mut idx_args: Vec<(Expr, Type)> = Vec::new();
                if matches!(toks.get(cursor), Some(Tok::LParen)) {
                    if !matches!(toks.last(), Some(Tok::RParen)) {
                        return Err(format!(
                            "line {line_no}: unclosed '(' in dependent type '{rname}'"
                        ));
                    }
                    let inner = &toks[cursor + 1..toks.len() - 1];
                    if !inner.is_empty() {
                        for chunk in split_top_level_commas(inner) {
                            let mut ep = ExprParser {
                                toks: chunk,
                                pos: 0,
                                line_no,
                                env,
                                fork_ctx: None,
                                expected: None,
                                ctx: self,
                            };
                            let (e, ty) = ep.parse_expr()?;
                            ep.expect_end()?;
                            idx_args.push((e, ty));
                        }
                    }
                    cursor = toks.len();
                }
                if cursor != toks.len() {
                    return Err(format!(
                        "line {line_no}: unexpected trailing tokens in dependent type '{rname}'"
                    ));
                }
                if idx_args.len() != r.index_params.len() {
                    return Err(format!(
                        "line {line_no}: dependent type '{rname}' expects {} index argument(s), got {}",
                        r.index_params.len(),
                        idx_args.len()
                    ));
                }
                let subst: HashMap<usize, Type> =
                    r.type_params.iter().copied().zip(targs).collect();
                let base = self.subst_type(r.base_ty, &subst);
                // Keep caller names out of later substitutions, e.g. Between(high, 1).
                let binder = format!("${}", r.var_name);
                let mut pred = subst_expr_var(&r.pred, &r.var_name, &Expr::Var(binder.clone()));
                for (name, _) in &r.index_params {
                    pred = subst_expr_var(&pred, name, &Expr::Var(format!("${name}")));
                }
                protect_scope(&mut pred, env, self)?;
                for ((arg_expr, arg_ty), (iname, ity)) in idx_args.into_iter().zip(&r.index_params) {
                    let expected_ity = self.subst_type(*ity, &subst);
                    if arg_ty != expected_ity {
                        return Err(format!(
                            "line {line_no}: index '{iname}' of dependent type '{rname}' expects '{}', got '{}'",
                            self.type_name(expected_ity),
                            self.type_name(arg_ty)
                        ));
                    }
                    pred = subst_expr_var(&pred, &format!("${iname}"), &arg_expr);
                }
                return Ok((base, Some((r.name, binder, pred))));
            }
        }
        let ty = self.resolve_type_toks(toks, line_no)?;
        Ok((ty, None))
    }

    fn resolve_type_toks(&mut self, toks: &[Tok], line_no: usize) -> Result<Type, String> {
        match toks {
            [Tok::Word(name)] => self.resolve_type(name, line_no),
            _ if toks.first().is_some_and(|t| t.is_word("fn")) => {
                // `fn(T1, T2) -> Ret`
                if !matches!(toks.get(1), Some(Tok::LParen)) {
                    return Err(format!(
                        "line {line_no}: expected 'fn(Type, ...) -> ReturnType'"
                    ));
                }
                let mut depth = 0usize;
                let mut close_idx = None;
                for (i, t) in toks.iter().enumerate().skip(1) {
                    match t {
                        Tok::LParen => depth += 1,
                        Tok::RParen => {
                            depth -= 1;
                            if depth == 0 {
                                close_idx = Some(i);
                                break;
                            }
                        }
                        _ => {}
                    }
                }
                let Some(ci) = close_idx else {
                    return Err(format!("line {line_no}: unclosed '(' in function type"));
                };
                if !matches!(toks.get(ci + 1), Some(Tok::Arrow)) {
                    return Err(format!(
                        "line {line_no}: expected '-> ReturnType' in function type"
                    ));
                }
                let param_toks = &toks[2..ci];
                let mut param_tys = Vec::new();
                if !param_toks.is_empty() {
                    for chunk in split_top_level_commas(param_toks) {
                        param_tys.push(self.resolve_type_toks(chunk, line_no)?);
                    }
                }
                let ret_ty = self.resolve_type_toks(&toks[ci + 2..], line_no)?;
                let idx = self.intern_fn_type(param_tys, ret_ty);
                Ok(Type::Fn(idx))
            }
            _ if toks.len() >= 4
                && matches!(toks.first(), Some(Tok::Word(_)))
                && matches!(toks.get(1), Some(Tok::Lt))
                && matches!(toks.last(), Some(Tok::Gt)) =>
            {
                let Tok::Word(dname) = &toks[0] else {
                    unreachable!();
                };
                if let Some(&r_idx) = self.refinement_names.get(dname) {
                    let r = self.refinements[r_idx].clone();
                    let inner = &toks[2..toks.len() - 1];
                    let mut targs = Vec::new();
                    for chunk in split_top_level_commas(inner) {
                        targs.push(self.resolve_type_toks(chunk, line_no)?);
                    }
                    if targs.len() != r.type_params.len() {
                        return Err(format!(
                            "line {line_no}: refinement type '{dname}' expects {} type argument(s), got {}",
                            r.type_params.len(),
                            targs.len()
                        ));
                    }
                    let subst: HashMap<usize, Type> = r
                        .type_params
                        .iter()
                        .copied()
                        .zip(targs)
                        .collect();
                    return Ok(self.subst_type(r.base_ty, &subst));
                }
                let &data_idx = self.type_names.get(dname).ok_or_else(|| {
                    format!("line {line_no}: unknown generic type '{dname}'")
                })?;
                let inner = &toks[2..toks.len() - 1];
                let mut targs = Vec::new();
                for chunk in split_top_level_commas(inner) {
                    targs.push(self.resolve_type_toks(chunk, line_no)?);
                }
                let expected = self.types[data_idx].type_params.len();
                if targs.len() != expected {
                    return Err(format!(
                        "line {line_no}: type '{dname}' expects {expected} type argument(s), got {}",
                        targs.len()
                    ));
                }
                Ok(self.intern_type_app(data_idx, targs))
            }
            _ => Err(format!("line {line_no}: invalid type annotation")),
        }
    }

    fn resolve_scoped_ctor(
        &self,
        type_name: &str,
        ctor_name: &str,
        line_no: usize,
    ) -> Result<(usize, usize), String> {
        let &data_idx = self.type_names.get(type_name).ok_or_else(|| {
            format!("line {line_no}: unknown type '{type_name}'")
        })?;
        let ctor_idx = self.types[data_idx]
            .constructors
            .iter()
            .position(|c| c.name == ctor_name)
            .ok_or_else(|| {
                format!("line {line_no}: type '{type_name}' has no constructor '{ctor_name}'")
            })?;
        Ok((data_idx, ctor_idx))
    }

    fn type_name(&self, ty: Type) -> String {
        match ty {
            Type::Int => "Int".to_string(),
            Type::Bool => "Bool".to_string(),
            Type::Data(i) => self.types[i].name.clone(),
            Type::TypeVar(v) => self.type_var_names[v].clone(),
            Type::App(i) => {
                let (d, args) = &self.type_apps[i];
                let rendered: Vec<String> = args.iter().map(|t| self.type_name(*t)).collect();
                format!("{}<{}>", self.types[*d].name, rendered.join(", "))
            }
            Type::Fn(i) | Type::OnceFn(i) => {
                let (params, ret) = &self.fn_types[i];
                let ps: Vec<String> = params.iter().map(|t| self.type_name(*t)).collect();
                let prefix = if matches!(ty, Type::OnceFn(_)) { "single-use " } else { "" };
                format!("{prefix}fn({}) -> {}", ps.join(", "), self.type_name(*ret))
            }
        }
    }
}

fn split_top_level_commas(toks: &[Tok]) -> Vec<&[Tok]> {
    let mut out = Vec::new();
    let mut pdepth = 0usize;
    let mut adepth = 0usize;
    let mut start = 0usize;
    for (i, t) in toks.iter().enumerate() {
        match t {
            Tok::LParen => pdepth += 1,
            Tok::RParen => pdepth = pdepth.saturating_sub(1),
            Tok::Lt => adepth += 1,
            Tok::Gt => adepth = adepth.saturating_sub(1),
            Tok::Comma if pdepth == 0 && adepth == 0 => {
                out.push(&toks[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    out.push(&toks[start..]);
    out
}

fn split_pair_at_top_comma(s: &str) -> Option<(&str, &str)> {
    let mut depth = 0usize;
    let mut split_pos = None;
    for (i, ch) in s.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                if split_pos.is_some() {
                    return None; // more than two arguments
                }
                split_pos = Some(i);
            }
            _ => {}
        }
    }
    let pos = split_pos?;
    Some((&s[..pos], &s[pos + 1..]))
}

fn parse_type_param_list(
    toks: &[Tok],
    line_no: usize,
    ctx: &mut BuildCtx,
) -> Result<(Vec<usize>, usize), String> {
    if !matches!(toks.first(), Some(Tok::Lt)) {
        return Ok((Vec::new(), 0));
    }
    let Some(close) = toks.iter().position(|t| matches!(t, Tok::Gt)) else {
        return Err(format!("line {line_no}: unclosed '<' in type parameter list"));
    };
    let inner = &toks[1..close];
    if inner.is_empty() {
        return Err(format!("line {line_no}: empty type parameter list '<>'"));
    }
    let mut params = Vec::new();
    let mut seen = HashSet::new();
    for chunk in inner.split(|t| matches!(t, Tok::Comma)) {
        let (name, single_use) = match chunk {
            [Tok::Word(name)] => (name, false),
            [a, Tok::Minus, b, Tok::Word(name)] if a.is_word("single") && b.is_word("use") => (name, true),
            _ => return Err(format!("line {line_no}: expected a type name or 'single-use T' inside '<...>'")),
        };
        if !seen.insert(name.clone()) {
            return Err(format!("line {line_no}: duplicate type parameter '{name}'"));
        }
        params.push(ctx.intern_type_var(name, single_use));
    }
    Ok((params, close + 1))
}

pub fn is_program_source(source: &str) -> bool {
    let source = source.strip_prefix('\u{feff}').unwrap_or(source);
    for raw in source.lines() {
        let s = crate::text::before_comment(raw).trim();
        if s.is_empty() {
            continue;
        }
        return s.starts_with("program ")
            || s.starts_with("laws ")
            || s.starts_with("proofs ");
    }
    false
}

pub fn parse_program_from_path(path: &Path) -> Result<Program, String> {
    crate::imports::with_source(path, crate::imports::Kind::Program, parse_program)
}

pub fn parse_program(source: &str) -> Result<Program, String> {
    let mut lines = preprocess_lines(source)?;
    // A pipeline is one expression. Keep physical line numbers for later declarations.
    let mut pipelines = HashMap::new();
    for group in lines.chunk_by(|_, next| next.text.starts_with("|>")) {
        let start = &group[0];
        if start.text.starts_with("|>") {
            return Err(format!("line {}: expected a value before '|>'", start.no));
        }
        for step in &group[1..] {
            if step.indent != start.indent + 2 {
                return Err(format!("line {}: indent each '|>' two spaces past the starting value", step.no));
            }
            let text = pipelines.entry(start.no).or_insert_with(|| start.text.to_string());
            text.push(' ');
            text.push_str(step.text);
        }
    }
    if !pipelines.is_empty() {
        lines.retain(|line| !line.text.starts_with("|>"));
        for line in &mut lines {
            if let Some(text) = pipelines.get(&line.no) {
                line.text = text;
            }
        }
    }
    if lines.is_empty() {
        return Err("empty program file".to_string());
    }
    if lines[0].indent != 0 {
        return Err(format!(
            "line {}: expected top-level 'program NAME', 'laws NAME', or 'proofs NAME' header",
            lines[0].no
        ));
    }
    let Some(prog_name) = lines[0]
        .text
        .strip_prefix("program ")
        .or_else(|| lines[0].text.strip_prefix("laws "))
        .or_else(|| lines[0].text.strip_prefix("proofs "))
    else {
        return Err(format!(
            "line {}: expected 'program NAME', 'laws NAME', or 'proofs NAME' header",
            lines[0].no
        ));
    };
    let name = prog_name.trim().to_string();
    if name.is_empty() {
        return Err(format!("line {}: missing program name", lines[0].no));
    }

    let mut ctx = BuildCtx::new();
    let mut pos = 1usize;

    // First pass: register all `[unique|single-use] enum` / `type` / `data` ADT names (skipping `type Name = ... where ...` refinements)
    for line in &lines[1..] {
        if line.indent == 2 {
            let (is_unique, stripped) = if let Some(r) = line
                .text
                .strip_prefix("unique ")
                .or_else(|| line.text.strip_prefix("single-use "))
            {
                (true, r)
            } else {
                (false, line.text)
            };
            if let Some(rest) = stripped
                .strip_prefix("enum ")
                .or_else(|| stripped.strip_prefix("type "))
                .or_else(|| stripped.strip_prefix("data "))
            {
                if !is_unique && stripped.starts_with("type ") && rest.contains('=') {
                    continue;
                }
                let header = rest.trim().trim_end_matches(':').trim();
                let htoks = tokenize(header, line.no)?;
                let Some(Tok::Word(dname)) = htoks.first() else {
                    return Err(format!("line {}: expected data type name", line.no));
                };
                let (type_params, consumed) = parse_type_param_list(&htoks[1..], line.no, &mut ctx)?;
                if 1 + consumed != htoks.len() {
                    return Err(format!(
                        "line {}: unexpected tokens in data type header '{header}'",
                        line.no
                    ));
                }
                if matches!(dname.as_str(), "Int" | "Bool") || ctx.type_names.contains_key(dname) {
                    return Err(format!("line {}: duplicate type name '{dname}'", line.no));
                }
                let idx = ctx.types.len();
                ctx.type_names.insert(dname.clone(), idx);
                ctx.types.push(DataDecl {
                    name: dname.clone(),
                    is_unique,
                    type_params,
                    constructors: Vec::new(),
                });
            }
        }
    }

    // Second pass: parse declarations in order
    while pos < lines.len() {
        ctx.declaration_start = ctx.functions.len();
        let line = &lines[pos];
        if line.indent != 2 {
            return Err(format!(
                "line {}: expected 2-space indented declaration ('[unique] enum'/'type'/'data', '[parallel] fn'/'function', 'law'/'guarantee'/'theorem', or 'proof NAME')",
                line.no
            ));
        }
        let stripped_unique = line
            .text
            .strip_prefix("unique ")
            .or_else(|| line.text.strip_prefix("single-use "))
            .unwrap_or(line.text);
        let has_unique_prefix = stripped_unique.len() != line.text.len();
        if !has_unique_prefix
            && line
                .text
                .strip_prefix("type ")
                .is_some_and(|r| r.contains('='))
        {
            let rest = line.text.strip_prefix("type ").unwrap();
            let line_no = line.no;
            pos += 1;
            parse_refinement_decl(rest, line_no, &mut ctx)?;
        } else if let Some(rest) = stripped_unique
            .strip_prefix("enum ")
            .or_else(|| stripped_unique.strip_prefix("type "))
            .or_else(|| stripped_unique.strip_prefix("data "))
        {
            let header = rest.trim().trim_end_matches(':').trim();
            let dname = header.split('<').next().unwrap().trim();
            let data_idx = ctx.type_names[dname];
            pos += 1;
            parse_data_ctors(&lines, &mut pos, data_idx, &mut ctx)?;
        } else if line.text == "mutual" || line.text == "mutual:" {
            let hdr_line = line.no;
            pos += 1;
            parse_mutual_block(hdr_line, &lines, &mut pos, &mut ctx)?;
        } else if let Some(rest) = line
            .text
            .strip_prefix("io fn ")
            .or_else(|| line.text.strip_prefix("io function "))
        {
            let hdr_line = line.no;
            pos += 1;
            parse_function(rest, hdr_line, false, true, &lines, &mut pos, &mut ctx)?;
        } else if let Some(rest) = line
            .text
            .strip_prefix("parallel fn ")
            .or_else(|| line.text.strip_prefix("parallel function "))
        {
            let hdr_line = line.no;
            pos += 1;
            parse_function(rest, hdr_line, true, false, &lines, &mut pos, &mut ctx)?;
        } else if let Some(rest) = line
            .text
            .strip_prefix("fn ")
            .or_else(|| line.text.strip_prefix("function "))
        {
            let hdr_line = line.no;
            pos += 1;
            parse_function(rest, hdr_line, false, false, &lines, &mut pos, &mut ctx)?;
        } else if let Some(rest) = line.text.strip_prefix("law ") {
            let hdr_line = line.no;
            pos += 1;
            parse_theorem(rest, hdr_line, true, &lines, &mut pos, &mut ctx)?;
        } else if let Some(rest) = line
            .text
            .strip_prefix("guarantee ")
            .or_else(|| line.text.strip_prefix("prove "))
            .or_else(|| line.text.strip_prefix("theorem "))
        {
            let hdr_line = line.no;
            pos += 1;
            parse_theorem(rest, hdr_line, false, &lines, &mut pos, &mut ctx)?;
        } else if let Some(rest) = line.text.strip_prefix("proof ") {
            let hdr_line = line.no;
            pos += 1;
            parse_detached_proof(rest, hdr_line, &lines, &mut pos, &mut ctx)?;
        } else {
            return Err(format!(
                "line {}: expected 'enum'/'type'/'data', '[parallel] fn'/'function', 'law'/'guarantee'/'theorem', or 'proof NAME'",
                line.no
            ));
        }
    }

    // Resolve ownership after forward references and recursive types are complete.
    positivity::check(&ctx)?;
    ctx.infer_single_use();
    ctx.check_reusable_args()?;
    for (f, &line) in ctx.functions.iter().zip(&ctx.function_lines) {
        check_affine_func_body(f, line, &ctx)?;
    }
    calls::check_claims(&mut ctx)?;
    let mut program = Program {
        name,
        types: ctx.types,
        refinements: ctx.refinements,
        type_var_names: ctx.type_var_names,
        single_use_vars: ctx.single_use_vars,
        type_apps: ctx.type_apps,
        fn_types: ctx.fn_types,
        functions: ctx.functions,
        theorems: ctx.theorems,
    };
    super::prover::infer_differences(&mut program);
    Ok(program)
}

/// Parses a plain-English refinement type:
///   `type Positive = Int where it > 0`
///   `type NonEmptyList<T> = List<T> where list_len(it) > 0`
///   `type Percent = n: Int where n >= 0 and n <= 100`
fn parse_refinement_decl(rest: &str, line_no: usize, ctx: &mut BuildCtx) -> Result<(), String> {
    let Some((lhs_raw, rhs_raw)) = rest.split_once('=') else {
        return Err(format!(
            "line {line_no}: expected 'type Name = BaseType where <condition>'"
        ));
    };
    let lhs_toks = tokenize(lhs_raw.trim(), line_no)?;
    let Some(Tok::Word(rname)) = lhs_toks.first() else {
        return Err(format!("line {line_no}: expected refinement type name"));
    };
    let (type_params, tp_consumed) = parse_type_param_list(&lhs_toks[1..], line_no, ctx)?;
    ctx.active_type_vars.clear();
    for &tv in &type_params {
        let nm = ctx.type_var_names[tv].clone();
        ctx.active_type_vars.insert(nm, tv);
    }
    let rem_lhs = &lhs_toks[1 + tp_consumed..];
    let index_params = if rem_lhs.is_empty() {
        Vec::new()
    } else if rem_lhs.first() == Some(&Tok::LParen) && rem_lhs.last() == Some(&Tok::RParen) {
        let (indices, _) = parse_typed_params_refined(rem_lhs, line_no, None, ctx)?;
        if indices.iter().any(|(_, ty)| matches!(ty, Type::OnceFn(_))) {
            return Err(format!("line {line_no}: a refinement index cannot consume a single-use callback"));
        }
        indices
    } else {
        ctx.active_type_vars.clear();
        return Err(format!(
            "line {line_no}: unexpected tokens in refinement type header '{}'",
            lhs_raw.trim()
        ));
    };
    if matches!(rname.as_str(), "Int" | "Bool")
        || ctx.type_names.contains_key(rname)
        || ctx.refinement_names.contains_key(rname)
    {
        ctx.active_type_vars.clear();
        return Err(format!("line {line_no}: duplicate type name '{rname}'"));
    }

    let Some((ty_part, pred_part)) = rhs_raw.split_once(" where ") else {
        ctx.active_type_vars.clear();
        return Err(format!(
            "line {line_no}: refinement type '{rname}' expects 'where <condition>' (e.g. 'type Positive = Int where it > 0')"
        ));
    };
    let (var_name, base_ty_str) = match ty_part.split_once(':') {
        Some((v, bt)) => (v.trim().to_string(), bt.trim()),
        None => ("it".to_string(), ty_part.trim()),
    };
    if !matches!(tokenize(&var_name, line_no)?.as_slice(), [Tok::Word(_)])
        || index_params.iter().any(|(name, _)| name == &var_name)
    {
        ctx.active_type_vars.clear();
        return Err(format!(
            "line {line_no}: invalid refinement variable name '{var_name}'"
        ));
    }

    let base_toks = tokenize(base_ty_str, line_no)?;
    let base_ty = ctx.resolve_type_toks(&base_toks, line_no)?;
    let mut env = HashMap::new();
    for (iname, ity) in &index_params {
        env.insert(iname.clone(), *ity);
    }
    env.insert(var_name.clone(), base_ty);
    let (pred, pred_ty) = parse_expr_str(pred_part.trim(), line_no, &env, None, ctx)?;
    if pred_ty != Type::Bool {
        ctx.active_type_vars.clear();
        return Err(format!(
            "line {line_no}: refinement condition for '{rname}' must be Bool, got '{}'",
            ctx.type_name(pred_ty)
        ));
    }
    ctx.active_type_vars.clear();

    let idx = ctx.refinements.len();
    ctx.refinement_names.insert(rname.clone(), idx);
    let decl = RefinementDecl {
        name: rname.clone(),
        type_params,
        index_params,
        base_ty,
        var_name,
        pred,
    };
    calls::check_validator(ctx, &decl)?;
    ctx.refinements.push(decl);
    Ok(())
}

fn collect_comparison_conjuncts(expr: &Expr, out: &mut Vec<(GoalOp, Expr, Expr)>) -> bool {
    match expr {
        Expr::BinOp(BinOp::And, a, b) => {
            collect_comparison_conjuncts(a, out) && collect_comparison_conjuncts(b, out)
        }
        Expr::BinOp(op, a, b) => {
            let gop = match op {
                BinOp::Eq => Some(GoalOp::Eq),
                BinOp::Ne => Some(GoalOp::Ne),
                BinOp::Lt => Some(GoalOp::Lt),
                BinOp::Le => Some(GoalOp::Le),
                BinOp::Gt => Some(GoalOp::Gt),
                BinOp::Ge => Some(GoalOp::Ge),
                _ => None,
            };
            if let Some(g) = gop {
                out.push((g, a.as_ref().clone(), b.as_ref().clone()));
                true
            } else {
                false
            }
        }
        _ => false,
    }
}

fn parse_data_ctors(
    lines: &[Line<'_>],
    pos: &mut usize,
    data_idx: usize,
    ctx: &mut BuildCtx,
) -> Result<(), String> {
    ctx.active_type_vars.clear();
    for &tv in &ctx.types[data_idx].type_params {
        let name = ctx.type_var_names[tv].clone();
        ctx.active_type_vars.insert(name, tv);
    }
    let mut ctors = Vec::new();
    let mut seen_in_type = HashSet::new();
    while *pos < lines.len() && lines[*pos].indent > 2 {
        let line = &lines[*pos];
        if line.indent != 4 {
            return Err(format!(
                "line {}: constructor must be indented by 4 spaces",
                line.no
            ));
        }
        let toks = tokenize(line.text, line.no)?;
        let Some(Tok::Word(cname)) = toks.first() else {
            return Err(format!("line {}: expected constructor name", line.no));
        };
        if !seen_in_type.insert(cname.clone()) {
            return Err(format!(
                "line {}: duplicate constructor '{cname}' in type '{}'",
                line.no, ctx.types[data_idx].name
            ));
        }
        let fields = if toks.len() == 1 {
            Vec::new()
        } else {
            parse_typed_params_refined(&toks[1..], line.no, None, ctx)?.0
        };
        let ctor_idx = ctors.len();
        ctx.ctors
            .entry(cname.clone())
            .or_default()
            .push((data_idx, ctor_idx));
        ctors.push(CtorDecl {
            name: cname.clone(),
            fields,
            instances: HashMap::new(),
        });
        *pos += 1;
    }
    if ctors.is_empty() {
        return Err(format!(
            "data type '{}' must declare at least one constructor",
            ctx.types[data_idx].name
        ));
    }
    ctx.types[data_idx].constructors = ctors;
    ctx.active_type_vars.clear();
    Ok(())
}

fn parse_typed_params_refined(
    toks: &[Tok],
    line_no: usize,
    templates: Option<&mut usize>,
    ctx: &mut BuildCtx,
) -> Result<(Vec<(String, Type)>, Vec<InputCondition>), String> {
    if toks.first() != Some(&Tok::LParen) || toks.last() != Some(&Tok::RParen) {
        return Err(format!("line {line_no}: expected '(name: Type, ...)'"));
    }
    let inner = &toks[1..toks.len() - 1];
    if inner.is_empty() {
        return Ok((Vec::new(), Vec::new()));
    }
    let chunks = split_top_level_commas(inner);
    resolve_params(chunks.into_iter().map(|chunk| (line_no, chunk)), templates, ctx)
}

fn parse_input_lines(
    lines: &[Line<'_>],
    pos: &mut usize,
    indent: usize,
    prefix: &str,
    templates: Option<&mut usize>,
    ctx: &mut BuildCtx,
) -> Result<(Vec<(String, Type)>, Vec<InputCondition>), String> {
    let mut inputs = Vec::new();
    while let Some(line) = lines.get(*pos).filter(|l| l.indent == indent) {
        let Some(input) = line.text.strip_prefix(prefix) else { break };
        inputs.push((line.no, tokenize(input, line.no)?));
        *pos += 1;
    }
    resolve_params(inputs.iter().map(|(no, tokens)| (*no, tokens.as_slice())), templates, ctx)
}

fn resolve_params<'a>(
    chunks: impl Iterator<Item = (usize, &'a [Tok])>,
    mut templates: Option<&mut usize>,
    ctx: &mut BuildCtx,
) -> Result<(Vec<(String, Type)>, Vec<InputCondition>), String> {
    let mut params = Vec::new();
    let mut preconds = Vec::new();
    let mut seen = HashSet::new();
    let mut env_so_far: HashMap<String, Type> = HashMap::new();
    for (line_no, chunk) in chunks {
        let template = chunk.first().is_some_and(|t| t.is_word("template"))
            && matches!(chunk.get(1), Some(Tok::Word(_)));
        let chunk = if template { &chunk[1..] } else { chunk };
        if chunk.len() >= 3 && matches!(chunk[1], Tok::Colon) {
            if let Tok::Word(name) = &chunk[0] {
                if !seen.insert(name.clone()) {
                    return Err(format!("line {line_no}: duplicate parameter '{name}'"));
                }
                let (ty, ref_info) = ctx.signature_type(&chunk[2..], line_no, &env_so_far)?;
                if template {
                    let Some(count) = templates.as_deref_mut() else {
                        return Err(format!("line {line_no}: only functions can take template inputs"));
                    };
                    if *count != params.len() {
                        return Err(format!("line {line_no}: put template inputs before runtime inputs"));
                    }
                    if !matches!(ty, Type::Fn(_)) {
                        return Err(format!("line {line_no}: template '{name}' needs a reusable fn type"));
                    }
                    *count += 1;
                }
                env_so_far.insert(name.clone(), ty);
                if let Some((type_name, rvar, mut rpred)) = ref_info {
                    protect_scope(&mut rpred, &env_so_far, ctx)?;
                    preconds.push(InputCondition {
                        description: format!("{name} must satisfy {type_name}"),
                        predicate: subst_expr_var(&rpred, &rvar, &Expr::Var(name.clone())),
                    });
                }
                params.push((name.clone(), ty));
                continue;
            }
        }
        return Err(format!(
            "line {line_no}: expected 'name: Type' in parameter list"
        ));
    }
    Ok((params, preconds))
}

struct Signature {
    template_count: usize,
    fname: String,
    type_params: Vec<usize>,
    params: Vec<(String, Type)>,
    param_refinements: Vec<InputCondition>,
    ret_ty: Type,
    ret_refinement: Option<(String, String, Expr)>,
}

fn parse_signature(
    header: &str,
    hdr_line: usize,
    lines: &[Line<'_>],
    pos: &mut usize,
    indent: usize,
    ctx: &mut BuildCtx,
) -> Result<Signature, String> {
    let header = header.trim().trim_end_matches(':').trim();
    let toks = tokenize(header, hdr_line)?;
    let Some(Tok::Word(fname)) = toks.first() else {
        return Err(format!("line {hdr_line}: expected function name"));
    };
    if ctx.func_names.contains_key(fname) {
        return Err(format!(
            "line {hdr_line}: function name '{fname}' is already declared"
        ));
    }
    if let Some(opts) = ctx.ctors.get(fname) {
        if opts.len() == 1 {
            return Err(format!(
                "line {hdr_line}: function name '{fname}' conflicts with constructor '{fname}'"
            ));
        }
    }
    let (type_params, tp_consumed) = parse_type_param_list(&toks[1..], hdr_line, ctx)?;
    ctx.active_type_vars.clear();
    for &tv in &type_params {
        let name = ctx.type_var_names[tv].clone();
        ctx.active_type_vars.insert(name, tv);
    }
    let rest = &toks[1 + tp_consumed..];
    let mut template_count = 0;
    let (params, param_refinements, ret_tokens, ret_line) = if rest.is_empty() {
        let (params, refinements) = parse_input_lines(lines, pos, indent, "takes ", Some(&mut template_count), ctx)?;
        let Some(line) = lines.get(*pos).filter(|l| l.indent == indent && l.text.starts_with("returns ")) else {
            return Err(format!("line {hdr_line}: add 'returns Type' below the inputs of '{fname}'"));
        };
        *pos += 1;
        (params, refinements, tokenize(&line.text["returns ".len()..], line.no)?, line.no)
    } else {
        let mut depth = 0usize;
        let arrow = rest.iter().position(|t| {
            match t {
                Tok::LParen => depth += 1,
                Tok::RParen => depth = depth.saturating_sub(1),
                Tok::Arrow if depth == 0 => return true,
                _ => {}
            }
            false
        }).ok_or_else(|| format!("line {hdr_line}: expected 'fn NAME(args...) -> ReturnType'"))?;
        let (params, refinements) = parse_typed_params_refined(&rest[..arrow], hdr_line, Some(&mut template_count), ctx)?;
        (params, refinements, rest[arrow + 1..].to_vec(), hdr_line)
    };
    let ret_env: HashMap<String, Type> = params.iter().cloned().collect();
    let (ret_ty, ret_refinement) =
        ctx.signature_type(&ret_tokens, ret_line, &ret_env)?;
    ctx.intern_fn_type(params.iter().map(|(_, t)| *t).collect(), ret_ty);
    Ok(Signature {
        template_count,
        fname: fname.clone(),
        type_params,
        params,
        param_refinements,
        ret_ty,
        ret_refinement,
    })
}

fn parse_function(
    header: &str,
    hdr_line: usize,
    is_parallel: bool,
    is_io: bool,
    lines: &[Line<'_>],
    pos: &mut usize,
    ctx: &mut BuildCtx,
) -> Result<(), String> {
    let Signature { template_count, ref fname, type_params, params, param_refinements, ret_ty, ret_refinement } =
        parse_signature(header, hdr_line, lines, pos, 4, ctx)?;

    if *pos >= lines.len() || lines[*pos].indent != 4 {
        ctx.active_type_vars.clear();
        return Err(format!(
            "line {hdr_line}: function '{fname}' must have a 4-space indented body"
        ));
    }

    let func_idx = ctx.functions.len();
    ctx.func_names.insert(fname.clone(), func_idx);
    ctx.function_lines.push(hdr_line);
    ctx.functions.push(FuncDecl {
        template: Template::Source(template_count),
        name: fname.clone(),
        type_params: type_params.clone(),
        params: params.clone(),
        ret_ty,
        preconditions: Vec::new(),
        body: FuncBody::Expr(Expr::Int(0)),
        recursion: Recursion::None,
        is_io,
    });

    let mut env: HashMap<String, Type> = params.iter().cloned().collect();

    // Optional function clauses (in any order at indent 4):
    //   - `requires <bool_expr>` (precondition contract)
    //   - `ensures <comparison_using_result>` (postcondition contract, auto-verified!)
    //   - `decreases <int_expr>` (Coq/Lean well-founded termination measure)
    let mut decreases_measure: Option<(Expr, usize)> = None;
    let mut requires_clauses = param_refinements;
    let mut ensures_clauses = Vec::new();
    while *pos < lines.len() && lines[*pos].indent == 4 {
        let ltext = lines[*pos].text;
        let lno = lines[*pos].no;
        if let Some(m_str) = ltext
            .strip_prefix("decreases ")
            .or_else(|| ltext.strip_prefix("termination_by "))
        {
            let (m_expr, m_ty) = parse_expr_str(m_str.trim(), lno, &env, None, ctx)?;
            if m_ty != Type::Int {
                return Err(format!(
                    "line {lno}: 'decreases' measure must have type Int, got '{}'",
                    ctx.type_name(m_ty)
                ));
            }
            decreases_measure = Some((m_expr, lno));
            *pos += 1;
        } else if let Some(req_str) = ltext.strip_prefix("requires ") {
            let (req_expr, req_ty) = parse_expr_str(req_str.trim(), lno, &env, None, ctx)?;
            if req_ty != Type::Bool {
                return Err(format!(
                    "line {lno}: 'requires' contract must be Bool, got '{}'",
                    ctx.type_name(req_ty)
                ));
            }
            requires_clauses.push(InputCondition { description: ltext.to_string(), predicate: req_expr });
            *pos += 1;
        } else if let Some(ens_str) = ltext.strip_prefix("ensures ") {
            let mut ens_env = env.clone();
            ens_env.insert("result".to_string(), ret_ty);
            ensures_clauses.push(parse_goal_comparison(ens_str.trim(), lno, &ens_env, ctx)?);
            *pos += 1;
        } else {
            break;
        }
    }
    if *pos >= lines.len() || lines[*pos].indent != 4 {
        return Err(format!(
            "line {hdr_line}: function '{fname}' must have a 4-space indented body"
        ));
    }

    let body_line = &lines[*pos];
    let body = if let Some(rest) = body_line.text.strip_prefix("fold ") {
        if is_io {
            return Err(format!(
                "line {}: 'io fn' cannot use 'fold'; keep pure parallel folds in a pure 'fn'",
                body_line.no
            ));
        }
        let scrut_name = rest.trim();
        let scrut_idx = params
            .iter()
            .position(|(n, _)| n == scrut_name)
            .ok_or_else(|| {
                format!(
                    "line {}: 'fold' target '{scrut_name}' must be a parameter of function '{fname}'",
                    body_line.no
                )
            })?;
        let Some((data_idx, scrut_targs)) = ctx.data_idx_of(params[scrut_idx].1) else {
            return Err(format!(
                "line {}: 'fold' requires an inductive data type, got '{}'",
                body_line.no,
                ctx.type_name(params[scrut_idx].1)
            ));
        };
        *pos += 1;
        let arms = parse_fold_arms(
            lines,
            pos,
            4,
            data_idx,
            &scrut_targs,
            ret_ty,
            &env,
            func_idx,
            ctx,
        )?;
        FuncBody::Fold {
            scrutinee: scrut_idx,
            data_idx,
            arms,
        }
    } else if let Some(rest) = body_line.text.strip_prefix("bend ") {
        if is_io {
            return Err(format!(
                "line {}: 'io fn' cannot use 'bend'; keep pure parallel bends in a pure 'fn'",
                body_line.no
            ));
        }
        let bend_line = body_line.no;
        let state_names: Vec<&str> = rest.split(',').map(|s| s.trim()).collect();
        let mut state_params = Vec::new();
        let mut fork_sig = Vec::new();
        for sname in state_names {
            let p_idx = params
                .iter()
                .position(|(n, _)| n == sname)
                .ok_or_else(|| {
                    format!(
                        "line {bend_line}: 'bend' state variable '{sname}' must be a parameter of '{fname}'"
                    )
                })?;
            state_params.push(p_idx);
            fork_sig.push(params[p_idx].1);
        }
        *pos += 1;
        let (cond, base, step) =
            parse_bend_body(lines, pos, bend_line, ret_ty, &fork_sig, &env, func_idx, ctx)?;
        FuncBody::Bend {
            state_params,
            cond: Box::new(cond),
            base: Box::new(base),
            step: Box::new(step),
        }
    } else {
        ctx.in_io_fn = is_io;
        let parsed = parse_block(lines, pos, 4, &mut env, None, Some(ret_ty), ctx);
        ctx.in_io_fn = false;
        let (expr, ty) = parsed?;
        if ty != ret_ty {
            return Err(format!(
                "line {}: function '{fname}' returns '{}', expected '{}'",
                body_line.no,
                ctx.type_name(ty),
                ctx.type_name(ret_ty)
            ));
        }
        if is_parallel {
            lower_parallel_fn(fname, func_idx, &params, expr, hdr_line, ctx)?
        } else {
            FuncBody::Expr(expr)
        }
    };

    let is_recursive = match &body {
        FuncBody::Expr(expr) => {
            if let Some((ref measure, m_line)) = decreases_measure {
                check_well_founded_termination(fname, func_idx, &params, measure, expr, m_line, ctx)?
            } else {
                check_structural_termination(fname, func_idx, &params, expr, hdr_line, ctx)?
            }
        }
        FuncBody::Fold { arms, .. } => {
            for arm in arms {
                if expr_calls_func(&arm.body, func_idx) {
                    return Err(format!(
                        "line {hdr_line}: inside 'fold' in '{fname}', use the folded recursive bindings instead of calling '{fname}' directly"
                    ));
                }
            }
            true
        }
        FuncBody::Bend {
            cond, base, step, ..
        } => {
            if expr_calls_func(cond, func_idx)
                || expr_calls_func(base, func_idx)
                || expr_calls_func(step, func_idx)
            {
                return Err(format!(
                    "line {hdr_line}: inside 'bend' in '{fname}', use 'fork(...)' instead of calling '{fname}' directly"
                ));
            }
            true
        }
    };

    ctx.functions[func_idx].body = body;
    ctx.functions[func_idx].recursion = match (is_recursive, decreases_measure) {
        (false, _) => Recursion::None,
        (true, Some((measure, _))) if !is_parallel => Recursion::Measured(Box::new(measure)),
        (true, _) => Recursion::Structural,
    };

    ctx.active_type_vars.clear();
    ctx.functions[func_idx].preconditions = requires_clauses;
    add_contracts(ctx, func_idx, ret_refinement, ensures_clauses)
}

fn refinement_goals(predicate: Expr) -> Vec<(GoalOp, Expr, Expr)> {
    let mut goals = Vec::new();
    if collect_comparison_conjuncts(&predicate, &mut goals) {
        goals
    } else {
        vec![(GoalOp::Eq, predicate, Expr::Bool(true))]
    }
}

fn add_contracts(
    ctx: &mut BuildCtx,
    func_idx: usize,
    returns: Option<(String, String, Expr)>,
    ensures: Vec<ParsedGoal>,
) -> Result<(), String> {
    templates::check_forwarding(ctx, func_idx)?;
    calls::check_function(ctx, func_idx)?;
    let function = &ctx.functions[func_idx];
    let call = Expr::Call {
        func_idx,
        type_args: function.type_params.iter().copied().map(Type::TypeVar).collect(),
        args: function.params.iter().map(|(n, _)| Expr::Var(n.clone())).collect(),
    };
    let mut add = |suffix: &str, binder: &str, goals: Vec<ParsedGoal>| {
        for (i, ParsedGoal { op, lhs, rhs, pointwise }) in goals.into_iter().enumerate() {
            let mut name = format!("{}_{suffix}", function.name);
            if i > 0 {
                name.push_str(&format!("_{}", i + 1));
            }
            if ctx.thm_names.contains_key(&name) {
                return Err(format!("duplicate theorem name '{name}'"));
            }
            ctx.thm_names.insert(name.clone(), ctx.theorems.len());
            ctx.theorems.push(TheoremDecl {
                name,
                pointwise,
                call_context: None,
                is_law: false,
                type_params: function.type_params.clone(),
                params: function.params.clone(),
                existentials: Vec::new(),
                preconds: function.preconditions.iter().map(|input| input.predicate.clone()).collect(),
                op,
                lhs: subst_expr_var(&lhs, binder, &call),
                rhs: subst_expr_var(&rhs, binder, &call),
                proof: ProofScript {
                    strategy: ProofStrategy::Auto,
                    using: Vec::new(),
                },
            });
        }
        Ok(())
    };
    if let Some((name, binder, predicate)) = returns {
        let goals = refinement_goals(predicate).into_iter()
            .map(|(op, lhs, rhs)| ParsedGoal { op, lhs, rhs, pointwise: None })
            .collect();
        add(&format!("returns_{name}"), &binder, goals)?;
    }
    add("ensures", "result", ensures)
}

/// Parses a `mutual` block of mutually recursive pure functions:
/// ```bean
///   mutual
///     fn is_even(n: Nat) -> Bool
///       match n
///         Zero => true
///         Succ(k) => is_odd(k)
///
///     fn is_odd(n: Nat) -> Bool
///       match n
///         Zero => false
///         Succ(k) => is_even(k)
/// ```
/// Pass A registers every function signature so they can reference each other;
/// Pass B parses bodies and enforces purity rules;
/// Pass C checks mutual structural termination over a shared inductive type.
fn parse_mutual_block(
    hdr_line: usize,
    lines: &[Line<'_>],
    pos: &mut usize,
    ctx: &mut BuildCtx,
) -> Result<(), String> {
    struct MutualEntry<'a> {
        func_idx: usize,
        fname: String,
        hdr_line: usize,
        type_params: Vec<usize>,
        params: Vec<(String, Type)>,
        param_refinements: Vec<InputCondition>,
        ret_ty: Type,
        ret_refinement: Option<(String, String, Expr)>,
        body_start: usize,
        body_end: usize,
        _phantom: std::marker::PhantomData<&'a ()>,
    }

    let mut raw_entries: Vec<(&str, usize, usize, usize)> = Vec::new();
    while *pos < lines.len() && lines[*pos].indent > 2 {
        let line = &lines[*pos];
        if line.indent != 4 {
            return Err(format!(
                "line {}: expected 4-space indented 'fn ...' inside 'mutual' block",
                line.no
            ));
        }
        let Some(rest) = line
            .text
            .strip_prefix("fn ")
            .or_else(|| line.text.strip_prefix("function "))
        else {
            return Err(format!(
                "line {}: expected pure 'fn NAME(...) -> ReturnType' inside 'mutual' block",
                line.no
            ));
        };
        let fn_line = line.no;
        *pos += 1;
        let body_start = *pos;
        while *pos < lines.len() && lines[*pos].indent > 4 {
            *pos += 1;
        }
        let body_end = *pos;
        if body_start == body_end {
            return Err(format!(
                "line {fn_line}: function inside 'mutual' block must have a 6-space indented body"
            ));
        }
        raw_entries.push((rest, fn_line, body_start, body_end));
    }
    if raw_entries.is_empty() {
        return Err(format!(
            "line {hdr_line}: 'mutual' block must declare at least one function"
        ));
    }

    // Pass A: parse and register all headers so functions in the group can call one another.
    let mut entries: Vec<MutualEntry<'_>> = Vec::with_capacity(raw_entries.len());
    for (rest, fn_line, mut body_start, body_end) in raw_entries {
        let Signature { template_count, fname, type_params, params, param_refinements, ret_ty, ret_refinement } =
            parse_signature(rest, fn_line, lines, &mut body_start, 6, ctx)?;
        ctx.active_type_vars.clear();

        let func_idx = ctx.functions.len();
        ctx.func_names.insert(fname.clone(), func_idx);
        ctx.function_lines.push(fn_line);
        ctx.functions.push(FuncDecl {
            template: Template::Source(template_count),
            name: fname.clone(),
            type_params: type_params.clone(),
            params: params.clone(),
            ret_ty,
            preconditions: Vec::new(),
            body: FuncBody::Expr(Expr::Int(0)),
            recursion: Recursion::None,
            is_io: false,
        });
        entries.push(MutualEntry {
            func_idx,
            fname: fname.clone(),
            hdr_line: fn_line,
            type_params,
            params,
            param_refinements,
            ret_ty,
            ret_refinement,
            body_start,
            body_end,
            _phantom: std::marker::PhantomData,
        });
    }

    // Pass B: parse every function body at indent 6
    let mut member_contracts = Vec::new();
    for entry in &entries {
        ctx.mutual_member = Some(entry.func_idx);
        ctx.active_type_vars.clear();
        for &tv in &entry.type_params {
            let nm = ctx.type_var_names[tv].clone();
            ctx.active_type_vars.insert(nm, tv);
        }
        let sub_lines = &lines[entry.body_start..entry.body_end];
        let mut sub_pos = 0usize;
        let mut env: HashMap<String, Type> = entry.params.iter().cloned().collect();
        let mut requires_clauses = entry.param_refinements.clone();
        let mut ensures_clauses = Vec::new();
        while sub_pos < sub_lines.len() && sub_lines[sub_pos].indent == 6 {
            let ltext = sub_lines[sub_pos].text;
            let lno = sub_lines[sub_pos].no;
            if let Some(req_str) = ltext.strip_prefix("requires ") {
                let (req_expr, req_ty) = parse_expr_str(req_str.trim(), lno, &env, None, ctx)?;
                if req_ty != Type::Bool {
                    ctx.active_type_vars.clear();
                    return Err(format!(
                        "line {lno}: 'requires' contract must be Bool, got '{}'",
                        ctx.type_name(req_ty)
                    ));
                }
                if entries.iter().any(|e| expr_calls_func(&req_expr, e.func_idx)) {
                    return Err(format!("line {lno}: 'requires' cannot call a member of its own mutual block"));
                }
                requires_clauses.push(InputCondition { description: ltext.to_string(), predicate: req_expr });
                sub_pos += 1;
            } else if let Some(ens_str) = ltext.strip_prefix("ensures ") {
                let mut ens_env = env.clone();
                ens_env.insert("result".to_string(), entry.ret_ty);
                ensures_clauses.push(parse_goal_comparison(ens_str.trim(), lno, &ens_env, ctx)?);
                sub_pos += 1;
            } else {
                break;
            }
        }
        if sub_pos >= sub_lines.len() || sub_lines[sub_pos].indent != 6 {
            ctx.active_type_vars.clear();
            return Err(format!(
                "line {}: mutual function '{}' must have a 6-space indented body",
                entry.hdr_line, entry.fname
            ));
        }
        let body_line_no = sub_lines[sub_pos].no;
        ctx.in_io_fn = false;
        let (expr, ty) = parse_block(
            sub_lines,
            &mut sub_pos,
            6,
            &mut env,
            None,
            Some(entry.ret_ty),
            ctx,
        )?;
        if ty != entry.ret_ty {
            ctx.active_type_vars.clear();
            return Err(format!(
                "line {body_line_no}: mutual function '{}' returns '{}', expected '{}'",
                entry.fname,
                ctx.type_name(ty),
                ctx.type_name(entry.ret_ty)
            ));
        }
        let body = FuncBody::Expr(expr);
        if sub_pos < sub_lines.len() {
            return Err(format!("line {}: unexpected line after function body", sub_lines[sub_pos].no));
        }
        ctx.functions[entry.func_idx].body = body;
        ctx.active_type_vars.clear();
        ctx.functions[entry.func_idx].preconditions = requires_clauses;
        member_contracts.push(ensures_clauses);
    }

    ctx.mutual_member = None;

    // Pass C: verify mutual structural termination across the group
    let group_indices: Vec<usize> = entries.iter().map(|e| e.func_idx).collect();
    let any_mutual_call = group_indices.iter().any(|&fi| {
        if let FuncBody::Expr(ref ex) = ctx.functions[fi].body {
            group_indices.iter().any(|&gi| expr_calls_func(ex, gi))
        } else {
            false
        }
    });
    if any_mutual_call {
        let parameters = check_mutual_structural_termination(&group_indices, hdr_line, ctx)?;
        for &fi in &group_indices {
            ctx.functions[fi].recursion = Recursion::Mutual {
                first: group_indices[0],
                last: group_indices[group_indices.len() - 1],
                parameter: parameters[&fi],
            };
        }
    }

    // Pass D: synthesize ensures & refinement return theorems
    for (entry, ensures_clauses) in entries.into_iter().zip(member_contracts) {
        add_contracts(ctx, entry.func_idx, entry.ret_refinement, ensures_clauses)?;
    }
    if any_mutual_call {
        calls::link_recursive(ctx, &group_indices)?;
    }
    Ok(())
}

/// Lowers a readable `parallel fn` into Bend's parallel `FuncBody::Bend` (divide-and-conquer
/// `if ... else ...`) or `FuncBody::Fold` (parallel structural recursion over `match`).
fn lower_parallel_fn(
    fname: &str,
    func_idx: usize,
    params: &[(String, Type)],
    expr: Expr,
    hdr_line: usize,
    ctx: &BuildCtx,
) -> Result<FuncBody, String> {
    match expr {
        Expr::If {
            cond,
            then_br,
            else_br,
        } => {
            if expr_calls_func(&cond, func_idx) || expr_calls_func(&then_br, func_idx) {
                return Err(format!(
                    "line {hdr_line}: in parallel fn '{fname}', recursive calls are only allowed in the 'else' branch"
                ));
            }
            let mut step = else_br;
            walk(&mut step, &mut |node| {
                if let Expr::Call { func_idx: target, args, .. } = node {
                    if *target == func_idx {
                        *node = Expr::Fork { args: std::mem::take(args) };
                    }
                }
                Ok(())
            })?;
            let state_params = (0..params.len()).collect();
            Ok(FuncBody::Bend {
                state_params,
                cond,
                base: then_br,
                step,
            })
        }
        Expr::Match {
            scrutinee,
            data_idx,
            arms,
            ..
        } => {
            let Expr::Var(scrut_name) = scrutinee.as_ref() else {
                return Err(format!(
                    "line {hdr_line}: in parallel fn '{fname}', 'match' must inspect one of the function parameters"
                ));
            };
            let Some(scrut_idx) = params.iter().position(|(n, _)| n == scrut_name) else {
                return Err(format!(
                    "line {hdr_line}: in parallel fn '{fname}', 'match {scrut_name}' must target a function parameter"
                ));
            };
            let data = &ctx.types[data_idx];
            let mut fold_arms = Vec::with_capacity(arms.len());
            let mut seen_ctors = HashSet::new();
            for arm in arms {
                let Pattern::Ctor {
                    ctor_idx, bindings, ..
                } = arm.pattern
                else {
                    return Err(format!(
                        "line {hdr_line}: parallel fn '{fname}' with 'match' requires explicit constructor arms (or use regular 'fn')"
                    ));
                };
                seen_ctors.insert(ctor_idx);
                let ctor = &data.constructors[ctor_idx];
                let mut rec_vars: HashMap<_, _> = params.iter()
                    .map(|(name, _)| (name.clone(), FoldBinding::Parameter))
                    .collect();
                for (b, (_, fty)) in bindings.iter().zip(&ctor.fields) {
                    if b != "_" && ctx.data_idx_of(*fty).is_some_and(|(d, _)| d == data_idx) {
                        rec_vars.insert(b.clone(), FoldBinding::Child);
                    } else {
                        rec_vars.remove(b);
                    }
                }
                let lowered = lower_parallel_fold_expr(
                    arm.body,
                    fname,
                    func_idx,
                    scrut_idx,
                    params,
                    &rec_vars,
                    hdr_line,
                )?;
                let is_recursive_field = ctor
                    .fields
                    .iter()
                    .map(|(_, fty)| ctx.data_idx_of(*fty).is_some_and(|(d, _)| d == data_idx))
                    .collect();
                fold_arms.push(FoldArm {
                    ctor_idx,
                    bindings,
                    is_recursive_field,
                    body: lowered,
                });
            }
            if seen_ctors.len() != data.constructors.len() {
                return Err(format!(
                    "line {hdr_line}: parallel fn '{fname}' match must cover every constructor of '{}'",
                    data.name
                ));
            }
            Ok(FuncBody::Fold {
                scrutinee: scrut_idx,
                data_idx,
                arms: fold_arms,
            })
        }
        other => Ok(FuncBody::Expr(other)),
    }
}

// Visit children before the parent so nested calls have already been resolved.
fn walk(e: &mut Expr, visit: &mut impl FnMut(&mut Expr) -> Result<(), String>) -> Result<(), String> {
    children(e, &mut |child| walk(child, visit))?;
    visit(e)
}

fn children(e: &mut Expr, visit: &mut impl FnMut(&mut Expr) -> Result<(), String>) -> Result<(), String> {
    match e {
        Expr::Int(_) | Expr::Bool(_) | Expr::Var(_) | Expr::FuncRef(_) => {}
        Expr::Lambda { body, .. } | Expr::UnOp(_, body) => visit(body)?,
        Expr::Ctor { args, .. } | Expr::Call { args, .. } | Expr::Fork { args } => {
            for arg in args { visit(arg)?; }
        }
        Expr::Apply { callee, args } => {
            visit(callee)?;
            for arg in args { visit(arg)?; }
        }
        Expr::BinOp(_, a, b) | Expr::Let { value: a, body: b, .. } => {
            visit(a)?;
            visit(b)?;
        }
        Expr::If { cond: a, then_br: b, else_br: c }
        | Expr::ParLet { val1: a, val2: b, body: c, .. } => {
            visit(a)?;
            visit(b)?;
            visit(c)?;
        }
        Expr::Print { value, body, .. } => {
            if let Some(v) = value { visit(v)?; }
            visit(body)?;
        }
        Expr::Match { scrutinee, arms, .. } => {
            visit(scrutinee)?;
            for arm in arms { visit(&mut arm.body)?; }
        }
    }
    Ok(())
}

#[derive(Clone, Copy, PartialEq)]
enum FoldBinding {
    Parameter,
    Child,
}

fn lower_parallel_fold_expr(
    expr: Expr,
    fname: &str,
    func_idx: usize,
    scrut_idx: usize,
    params: &[(String, Type)],
    rec_vars: &HashMap<String, FoldBinding>,
    hdr_line: usize,
) -> Result<Expr, String> {
    match expr {
        Expr::Int(_) | Expr::Bool(_) | Expr::FuncRef(_) => Ok(expr),
        Expr::Var(ref v) => {
            if rec_vars.get(v) == Some(&FoldBinding::Child) {
                return Err(format!(
                    "line {hdr_line}: in parallel fn '{fname}', recursive child '{v}' must be passed to '{fname}(...)' (or use regular 'fn')"
                ));
            }
            Ok(expr)
        }
        Expr::Ctor {
            data_idx,
            ctor_idx,
            type_args,
            args,
        } => Ok(Expr::Ctor {
            data_idx,
            ctor_idx,
            type_args,
            args: args
                .into_iter()
                .map(|a| {
                    lower_parallel_fold_expr(a, fname, func_idx, scrut_idx, params, rec_vars, hdr_line)
                })
                .collect::<Result<_, _>>()?,
        }),
        Expr::Call {
            func_idx: f,
            args,
            ..
        } if f == func_idx => {
            let Some(Expr::Var(rv)) = args.get(scrut_idx) else {
                return Err(format!(
                    "line {hdr_line}: in parallel fn '{fname}', recursive call must pass a direct child pattern variable"
                ));
            };
            if rec_vars.get(rv) != Some(&FoldBinding::Child) {
                return Err(format!(
                    "line {hdr_line}: in parallel fn '{fname}', recursive call argument '{rv}' must be a direct recursive child"
                ));
            }
            for (idx, (arg, (pname, _))) in args.iter().zip(params).enumerate() {
                if idx == scrut_idx {
                    continue;
                }
                if !matches!(arg, Expr::Var(v) if v == pname)
                    || rec_vars.get(pname) != Some(&FoldBinding::Parameter)
                {
                    return Err(format!(
                        "line {hdr_line}: in parallel fn '{fname}', non-recursive parameter '{pname}' must be forwarded unchanged in recursive calls (or use regular 'fn')"
                    ));
                }
            }
            Ok(Expr::Var(rv.clone()))
        }
        Expr::Call {
            func_idx: f,
            type_args,
            args,
        } => Ok(Expr::Call {
            func_idx: f,
            type_args,
            args: args
                .into_iter()
                .map(|a| {
                    lower_parallel_fold_expr(a, fname, func_idx, scrut_idx, params, rec_vars, hdr_line)
                })
                .collect::<Result<_, _>>()?,
        }),
        Expr::Fork { args } => Ok(Expr::Fork {
            args: args
                .into_iter()
                .map(|a| {
                    lower_parallel_fold_expr(a, fname, func_idx, scrut_idx, params, rec_vars, hdr_line)
                })
                .collect::<Result<_, _>>()?,
        }),
        Expr::Apply { callee, args } => Ok(Expr::Apply {
            callee: Box::new(lower_parallel_fold_expr(
                *callee, fname, func_idx, scrut_idx, params, rec_vars, hdr_line,
            )?),
            args: args
                .into_iter()
                .map(|a| {
                    lower_parallel_fold_expr(a, fname, func_idx, scrut_idx, params, rec_vars, hdr_line)
                })
                .collect::<Result<_, _>>()?,
        }),
        Expr::Lambda {
            single_use,
            params: lparams,
            ret_ty,
            body,
        } => {
            let mut inner_rec = rec_vars.clone();
            for (pn, _) in &lparams {
                inner_rec.remove(pn);
            }
            Ok(Expr::Lambda {
                single_use,
                params: lparams,
                ret_ty,
                body: Box::new(lower_parallel_fold_expr(
                    *body, fname, func_idx, scrut_idx, params, &inner_rec, hdr_line,
                )?),
            })
        }
        Expr::BinOp(op, a, b) => Ok(Expr::BinOp(
            op,
            Box::new(lower_parallel_fold_expr(
                *a, fname, func_idx, scrut_idx, params, rec_vars, hdr_line,
            )?),
            Box::new(lower_parallel_fold_expr(
                *b, fname, func_idx, scrut_idx, params, rec_vars, hdr_line,
            )?),
        )),
        Expr::UnOp(op, a) => Ok(Expr::UnOp(
            op,
            Box::new(lower_parallel_fold_expr(
                *a, fname, func_idx, scrut_idx, params, rec_vars, hdr_line,
            )?),
        )),
        Expr::If {
            cond,
            then_br,
            else_br,
        } => Ok(Expr::If {
            cond: Box::new(lower_parallel_fold_expr(
                *cond, fname, func_idx, scrut_idx, params, rec_vars, hdr_line,
            )?),
            then_br: Box::new(lower_parallel_fold_expr(
                *then_br, fname, func_idx, scrut_idx, params, rec_vars, hdr_line,
            )?),
            else_br: Box::new(lower_parallel_fold_expr(
                *else_br, fname, func_idx, scrut_idx, params, rec_vars, hdr_line,
            )?),
        }),
        Expr::Let { ty, name, value, body } => {
            let v = lower_parallel_fold_expr(
                *value, fname, func_idx, scrut_idx, params, rec_vars, hdr_line,
            )?;
            let mut inner_rec = rec_vars.clone();
            inner_rec.remove(&name);
            let b = lower_parallel_fold_expr(
                *body, fname, func_idx, scrut_idx, params, &inner_rec, hdr_line,
            )?;
            Ok(Expr::Let {
                ty,
                name,
                value: Box::new(v),
                body: Box::new(b),
            })
        }
        Expr::ParLet {
            types,
            name1,
            val1,
            name2,
            val2,
            body,
        } => {
            let v1 = lower_parallel_fold_expr(
                *val1, fname, func_idx, scrut_idx, params, rec_vars, hdr_line,
            )?;
            let v2 = lower_parallel_fold_expr(
                *val2, fname, func_idx, scrut_idx, params, rec_vars, hdr_line,
            )?;
            let mut inner_rec = rec_vars.clone();
            inner_rec.remove(&name1);
            inner_rec.remove(&name2);
            let b = lower_parallel_fold_expr(
                *body, fname, func_idx, scrut_idx, params, &inner_rec, hdr_line,
            )?;
            Ok(Expr::ParLet {
                types,
                name1,
                val1: Box::new(v1),
                name2,
                val2: Box::new(v2),
                body: Box::new(b),
            })
        }
        Expr::Print { msg, value, body } => {
            let v = match value {
                Some(ve) => Some(Box::new(lower_parallel_fold_expr(
                    *ve, fname, func_idx, scrut_idx, params, rec_vars, hdr_line,
                )?)),
                None => None,
            };
            let b = lower_parallel_fold_expr(
                *body, fname, func_idx, scrut_idx, params, rec_vars, hdr_line,
            )?;
            Ok(Expr::Print {
                msg,
                value: v,
                body: Box::new(b),
            })
        }
        Expr::Match {
            scrutinee,
            data_idx,
            scrut_type_args,
            arms,
        } => {
            let sc = lower_parallel_fold_expr(
                *scrutinee, fname, func_idx, scrut_idx, params, rec_vars, hdr_line,
            )?;
            let mut new_arms = Vec::with_capacity(arms.len());
            for arm in arms {
                let mut inner_rec = rec_vars.clone();
                if let Pattern::Ctor { bindings, .. } = &arm.pattern {
                    for b in bindings {
                        inner_rec.remove(b);
                    }
                }
                let nb = lower_parallel_fold_expr(
                    arm.body, fname, func_idx, scrut_idx, params, &inner_rec, hdr_line,
                )?;
                new_arms.push(MatchArm {
                    pattern: arm.pattern,
                    body: nb,
                });
            }
            Ok(Expr::Match {
                scrutinee: Box::new(sc),
                data_idx,
                scrut_type_args,
                arms: new_arms,
            })
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn parse_fold_arms(
    lines: &[Line<'_>],
    pos: &mut usize,
    parent_indent: usize,
    data_idx: usize,
    scrut_targs: &[Type],
    ret_ty: Type,
    outer_env: &HashMap<String, Type>,
    _self_func: usize,
    ctx: &mut BuildCtx,
) -> Result<Vec<FoldArm>, String> {
    let mut arms = Vec::new();
    let mut seen_ctors = HashSet::new();
    while *pos < lines.len() && lines[*pos].indent > parent_indent {
        let line = &lines[*pos];
        let arm_indent = line.indent;
        let Some((pat_str, body_str)) = split_arm_arrow(line.text) else {
            return Err(format!(
                "line {}: expected 'constructor(args...) => expr' in fold arm",
                line.no
            ));
        };
        let scrut_ty = ctx.intern_type_app(data_idx, scrut_targs.to_vec());
        let (ctor_idx, bindings) = parse_simple_ctor_pattern(pat_str.trim(), data_idx, scrut_ty, line.no, ctx)?;
        if !seen_ctors.insert(ctor_idx) {
            return Err(format!(
                "line {}: duplicate constructor '{}' in fold",
                line.no, ctx.types[data_idx].constructors[ctor_idx].name
            ));
        }
        let field_tys = ctx.ctor_field_types(data_idx, ctor_idx, scrut_targs);
        let mut arm_env = outer_env.clone();
        let mut is_recursive_field = Vec::with_capacity(bindings.len());
        for (bname, fty) in bindings.iter().zip(field_tys) {
            let is_rec = ctx.data_idx_of(fty).is_some_and(|(d, _)| d == data_idx);
            is_recursive_field.push(is_rec);
            if bname != "_" {
                arm_env.insert(bname.clone(), if is_rec { ret_ty } else { fty });
            }
        }
        *pos += 1;
        let (body, body_ty) = parse_arm_body(
            body_str.trim(),
            line.no,
            arm_indent,
            lines,
            pos,
            &mut arm_env,
            None,
            Some(ret_ty),
            ctx,
        )?;
        if body_ty != ret_ty {
            return Err(format!(
                "line {}: fold arm returns '{}', expected '{}'",
                line.no,
                ctx.type_name(body_ty),
                ctx.type_name(ret_ty)
            ));
        }
        arms.push(FoldArm {
            ctor_idx,
            bindings,
            is_recursive_field,
            body,
        });
    }

    for (c_idx, ctor) in ctx.types[data_idx].constructors.iter().enumerate() {
        if !seen_ctors.contains(&c_idx) {
            return Err(format!(
                "non-exhaustive fold on '{}': missing constructor '{}'",
                ctx.types[data_idx].name, ctor.name
            ));
        }
    }
    Ok(arms)
}

#[allow(clippy::too_many_arguments)]
fn parse_bend_body(
    lines: &[Line<'_>],
    pos: &mut usize,
    bend_line: usize,
    ret_ty: Type,
    fork_sig: &[Type],
    outer_env: &HashMap<String, Type>,
    _self_func: usize,
    ctx: &mut BuildCtx,
) -> Result<(Expr, Expr, Expr), String> {
    let mut cond_base: Option<(Expr, Expr)> = None;
    let mut step_expr: Option<Expr> = None;

    while *pos < lines.len() && lines[*pos].indent > 4 {
        let line = &lines[*pos];
        let branch_indent = line.indent;
        if let Some(rest) = line.text.strip_prefix("when ") {
            let Some((c_str, b_str)) = split_arm_arrow(rest) else {
                return Err(format!(
                    "line {}: expected 'when <cond> => <base_expr>' in bend",
                    line.no
                ));
            };
            let mut env = outer_env.clone();
            let (c, c_ty) = parse_expr_str(c_str.trim(), line.no, &env, None, ctx)?;
            if c_ty != Type::Bool {
                return Err(format!(
                    "line {}: 'when' condition in bend must be Bool",
                    line.no
                ));
            }
            *pos += 1;
            let (b, b_ty) = parse_arm_body(
                b_str.trim(),
                line.no,
                branch_indent,
                lines,
                pos,
                &mut env,
                None,
                Some(ret_ty),
                ctx,
            )?;
            if b_ty != ret_ty {
                return Err(format!(
                    "line {}: bend base branch returns '{}', expected '{}'",
                    line.no,
                    ctx.type_name(b_ty),
                    ctx.type_name(ret_ty)
                ));
            }
            cond_base = Some((c, b));
        } else if let Some(rest) = line
            .text
            .strip_prefix("otherwise")
            .or_else(|| line.text.strip_prefix("else"))
        {
            let trimmed = rest.trim().trim_end_matches(':').trim();
            let s_str = if trimmed.is_empty() {
                ""
            } else if let Some((_, after)) = split_arm_arrow(trimmed) {
                after.trim()
            } else {
                return Err(format!(
                    "line {}: expected 'else => <expr>', 'else' block, or 'otherwise -> <expr>' in bend",
                    line.no
                ));
            };
            let mut env = outer_env.clone();
            let fork_ctx = Some((fork_sig, ret_ty));
            *pos += 1;
            let (s, s_ty) = parse_arm_body(
                s_str,
                line.no,
                branch_indent,
                lines,
                pos,
                &mut env,
                fork_ctx,
                Some(ret_ty),
                ctx,
            )?;
            if s_ty != ret_ty {
                return Err(format!(
                    "line {}: bend 'else'/'otherwise' branch returns '{}', expected '{}'",
                    line.no,
                    ctx.type_name(s_ty),
                    ctx.type_name(ret_ty)
                ));
            }
            step_expr = Some(s);
        } else {
            return Err(format!(
                "line {}: expected 'when <cond> => <base>' or 'else'/'otherwise' in bend",
                line.no
            ));
        }
    }

    let Some((cond, base)) = cond_base else {
        return Err(format!(
            "line {bend_line}: 'bend' requires a 'when <cond> => <base>' branch"
        ));
    };
    let Some(step) = step_expr else {
        return Err(format!(
            "line {bend_line}: 'bend' requires an 'else' or 'otherwise' branch"
        ));
    };
    Ok((cond, base, step))
}

fn comparison(tokens: &[Tok]) -> Option<(GoalOp, usize)> {
    let op = match tokens.first()? {
        Tok::Eq => GoalOp::Eq,
        Tok::Ne => GoalOp::Ne,
        Tok::Lt => GoalOp::Lt,
        Tok::Le => GoalOp::Le,
        Tok::Gt => GoalOp::Gt,
        Tok::Ge => GoalOp::Ge,
        Tok::Word(w) if w == "is" => {
            return Some(GoalOp::starting_with_is(tokens, Tok::is_word));
        }
        _ => return None,
    };
    Some((op, 1))
}

struct ParsedGoal {
    op: GoalOp,
    lhs: Expr,
    rhs: Expr,
    pointwise: Option<usize>,
}

fn parse_goal_comparison(
    text: &str,
    line_no: usize,
    env: &HashMap<String, Type>,
    ctx: &mut BuildCtx,
) -> Result<ParsedGoal, String> {
    let toks = tokenize(text, line_no)?;
    let mut depth = 0usize;
    let mut op_found = None;
    for (i, tok) in toks.iter().enumerate() {
        match tok {
            Tok::LParen => depth += 1,
            Tok::RParen => depth = depth.saturating_sub(1),
            _ if depth == 0 && i > 0 && matches!(toks[i - 1], Tok::Word(_) | Tok::Int(_) | Tok::RParen) => {
                if let Some((op, width)) = comparison(&toks[i..]) {
                    op_found = Some((i, op, width));
                    break;
                }
            }
            _ => {}
        }
    }
    let Some((eq_pos, goal_op, width)) = op_found else {
        return Err(format!(
            "line {line_no}: expected a comparison such as 'total is at most limit' or 'total <= limit'"
        ));
    };
    let mut lp = ExprParser::new(&toks[..eq_pos], line_no, env, None, None, ctx);
    let (lhs, lhs_ty) = lp.parse_expr()?;
    lp.expect_end()?;
    let mut rp = ExprParser::new(&toks[eq_pos + width..], line_no, env, None, Some(lhs_ty), ctx);
    let (rhs, rhs_ty) = rp.parse_expr_expected(Some(lhs_ty))?;
    rp.expect_end()?;
    if lhs_ty != rhs_ty {
        return Err(format!(
            "line {line_no}: guarantee sides have mismatched types '{}' and '{}'",
            ctx.type_name(lhs_ty),
            ctx.type_name(rhs_ty)
        ));
    }
    if matches!(goal_op, GoalOp::Lt | GoalOp::Le | GoalOp::Gt | GoalOp::Ge) && lhs_ty != Type::Int {
        return Err(format!(
            "line {line_no}: ordering guarantee requires Int operands, got '{}'",
            ctx.type_name(lhs_ty)
        ));
    }
    let pointwise = match (goal_op, lhs_ty) {
        (GoalOp::Eq | GoalOp::Ne, Type::Fn(sig)) => Some(sig),
        _ => None,
    };
    let mut goal = ParsedGoal { op: goal_op, lhs, rhs, pointwise };
    protect_scope(&mut goal.lhs, env, ctx)?;
    protect_scope(&mut goal.rhs, env, ctx)?;
    Ok(goal)
}

fn subst_expr_var(expr: &Expr, target: &str, replacement: &Expr) -> Expr {
    match expr {
        Expr::Int(n) => Expr::Int(*n),
        Expr::Bool(b) => Expr::Bool(*b),
        Expr::Var(v) if v == target => replacement.clone(),
        Expr::Var(v) => Expr::Var(v.clone()),
        Expr::FuncRef(f) => Expr::FuncRef(*f),
        Expr::Lambda {
            single_use,
            params,
            ret_ty,
            body,
        } => {
            let shadowed = params.iter().any(|(n, _)| n == target);
            Expr::Lambda {
                single_use: *single_use,
                params: params.clone(),
                ret_ty: *ret_ty,
                body: if shadowed {
                    body.clone()
                } else {
                    Box::new(subst_expr_var(body, target, replacement))
                },
            }
        }
        Expr::Ctor {
            data_idx,
            ctor_idx,
            type_args,
            args,
        } => Expr::Ctor {
            data_idx: *data_idx,
            ctor_idx: *ctor_idx,
            type_args: type_args.clone(),
            args: args
                .iter()
                .map(|a| subst_expr_var(a, target, replacement))
                .collect(),
        },
        Expr::Call { func_idx, type_args, args } => Expr::Call {
            func_idx: *func_idx,
            type_args: type_args.clone(),
            args: args
                .iter()
                .map(|a| subst_expr_var(a, target, replacement))
                .collect(),
        },
        Expr::Apply { callee, args } => Expr::Apply {
            callee: Box::new(subst_expr_var(callee, target, replacement)),
            args: args
                .iter()
                .map(|a| subst_expr_var(a, target, replacement))
                .collect(),
        },
        Expr::Fork { args } => Expr::Fork {
            args: args
                .iter()
                .map(|a| subst_expr_var(a, target, replacement))
                .collect(),
        },
        Expr::BinOp(op, a, b) => Expr::BinOp(
            *op,
            Box::new(subst_expr_var(a, target, replacement)),
            Box::new(subst_expr_var(b, target, replacement)),
        ),
        Expr::UnOp(op, a) => Expr::UnOp(*op, Box::new(subst_expr_var(a, target, replacement))),
        Expr::If {
            cond,
            then_br,
            else_br,
        } => Expr::If {
            cond: Box::new(subst_expr_var(cond, target, replacement)),
            then_br: Box::new(subst_expr_var(then_br, target, replacement)),
            else_br: Box::new(subst_expr_var(else_br, target, replacement)),
        },
        Expr::Let { ty, name, value, body } => Expr::Let {
            ty: *ty,
            name: name.clone(),
            value: Box::new(subst_expr_var(value, target, replacement)),
            body: if name == target {
                body.clone()
            } else {
                Box::new(subst_expr_var(body, target, replacement))
            },
        },
        Expr::ParLet {
            types,
            name1,
            val1,
            name2,
            val2,
            body,
        } => Expr::ParLet {
            types: *types,
            name1: name1.clone(),
            val1: Box::new(subst_expr_var(val1, target, replacement)),
            name2: name2.clone(),
            val2: Box::new(subst_expr_var(val2, target, replacement)),
            body: if name1 == target || name2 == target {
                body.clone()
            } else {
                Box::new(subst_expr_var(body, target, replacement))
            },
        },
        Expr::Print { msg, value, body } => Expr::Print {
            msg: msg.clone(),
            value: value
                .as_ref()
                .map(|v| Box::new(subst_expr_var(v, target, replacement))),
            body: Box::new(subst_expr_var(body, target, replacement)),
        },
        Expr::Match {
            scrutinee,
            data_idx,
            scrut_type_args,
            arms,
        } => Expr::Match {
            scrutinee: Box::new(subst_expr_var(scrutinee, target, replacement)),
            data_idx: *data_idx,
            scrut_type_args: scrut_type_args.clone(),
            arms: arms
                .iter()
                .map(|arm| MatchArm {
                    pattern: arm.pattern.clone(),
                    body: match &arm.pattern {
                        Pattern::Ctor { bindings, .. } if bindings.iter().any(|b| b == target) => {
                            arm.body.clone()
                        }
                        _ => subst_expr_var(&arm.body, target, replacement),
                    },
                })
                .collect(),
        },
    }
}

// Substitution must keep outer names free under callbacks. Rename only
// conflicting parameters, using identifiers also valid in generated code.
fn protect_scope(expr: &mut Expr, scope: &HashMap<String, Type>, ctx: &BuildCtx) -> Result<(), String> {
    let mut used = HashSet::new();
    walk(expr, &mut |node| {
        if let Expr::Lambda { params, .. } = node {
            used.extend(params.iter().map(|(name, _)| name.clone()));
        }
        Ok(())
    })?;
    if !used.iter().any(|name| scope.contains_key(name)) {
        return Ok(());
    }
    let mut next = 0;
    walk(expr, &mut |node| {
        if let Expr::Lambda { params, body, .. } = node {
            for (name, _) in params {
                if !scope.contains_key(name) {
                    continue;
                }
                let fresh = loop {
                    next += 1;
                    let arg = format!("bean_arg_{next}");
                    if !scope.contains_key(&arg) && !used.contains(&arg)
                        && !ctx.func_names.contains_key(&arg) && !ctx.ctors.contains_key(&arg)
                    {
                        break arg;
                    }
                };
                **body = subst_expr_var(body, name, &Expr::Var(fresh.clone()));
                *name = fresh;
            }
        }
        Ok(())
    })
}

fn parse_proof_script(
    lines: &[Line<'_>],
    pos: &mut usize,
    goal: (GoalOp, Option<usize>),
    env: &HashMap<String, Type>,
    existentials: &[Existential],
    ctx: &mut BuildCtx,
) -> Result<ProofScript, String> {
    let mut strategy = ProofStrategy::Auto;
    let mut using = Vec::new();
    let mut scope = env.clone();
    let mut witnesses = Vec::new();
    while let Some(line) = lines.get(*pos).filter(|line| line.indent == 4) {
        let Some(text) = line.text.strip_prefix("witness ") else {
            parse_proof_directives(lines, pos, 4, goal, env, ctx, &mut strategy, &mut using)?;
            continue;
        };
        let Some(ex) = existentials.get(witnesses.len()) else {
            return Err(format!("line {}: no remaining 'there is' declaration for this witness", line.no));
        };
        let expression = match text.split_once(" = ") {
            Some((name, value)) if name.trim() == ex.name => value,
            None if existentials.len() == 1 => text,
            _ => return Err(format!("line {}: expected 'witness {} = <value>'", line.no, ex.name)),
        };
        let (mut value, ty) = parse_expr_str_expected(expression, line.no, &scope, None, Some(ex.ty), ctx)?;
        if ty != ex.ty {
            return Err(format!(
                "line {}: witness '{}' has type '{}', expected '{}'",
                line.no, ex.name, ctx.type_name(ty), ctx.type_name(ex.ty)
            ));
        }
        protect_scope(&mut value, &scope, ctx)?;
        for (prior, replacement) in existentials.iter().zip(&witnesses) {
            value = subst_expr_var(&value, &prior.name, replacement);
        }
        scope.insert(ex.name.clone(), ty);
        witnesses.push(value);
        *pos += 1;
    }
    for witness in witnesses.into_iter().rev() {
        strategy = ProofStrategy::Witness { witness, inner: Box::new(strategy) };
    }
    Ok(ProofScript { strategy, using })
}

fn parse_theorem(
    header: &str,
    hdr_line: usize,
    is_law: bool,
    lines: &[Line<'_>],
    pos: &mut usize,
    ctx: &mut BuildCtx,
) -> Result<(), String> {
    let header = header.trim().trim_end_matches(':').trim();
    let toks = tokenize(header, hdr_line)?;
    let Some(Tok::Word(tname)) = toks.first() else {
        return Err(format!("line {hdr_line}: expected theorem name"));
    };
    if ctx.thm_names.contains_key(tname) {
        return Err(format!("line {hdr_line}: duplicate theorem name '{tname}'"));
    }
    let (type_params, tp_consumed) = parse_type_param_list(&toks[1..], hdr_line, ctx)?;
    ctx.active_type_vars.clear();
    for &tv in &type_params {
        let name = ctx.type_var_names[tv].clone();
        ctx.active_type_vars.insert(name, tv);
    }
    let param_toks = &toks[1 + tp_consumed..];
    let (params, conditions) = if param_toks.is_empty() {
        parse_input_lines(lines, pos, 4, "for any ", None, ctx)?
    } else if param_toks.len() >= 4
        && matches!(param_toks[0], Tok::LParen)
        && param_toks[1].is_word("for")
        && param_toks[2].is_word("any")
    {
        // Support `guarantee name<T> (for any a: List<T>, b: List<T>)`
        let mut stripped = Vec::with_capacity(param_toks.len() - 2);
        stripped.push(Tok::LParen);
        stripped.extend_from_slice(&param_toks[3..]);
        parse_typed_params_refined(&stripped, hdr_line, None, ctx)?
    } else {
        parse_typed_params_refined(param_toks, hdr_line, None, ctx)?
    };
    let env: HashMap<String, Type> = params.iter().cloned().collect();

    let mut preconds: Vec<_> = conditions.into_iter().map(|input| input.predicate).collect();
    // Optional preconditions: `when <bool_expr>` or `assume <bool_expr>` (indent 4)
    while *pos < lines.len() && lines[*pos].indent == 4 {
        let ptext = lines[*pos].text;
        let Some(cond_str) = ptext
            .strip_prefix("when ")
            .or_else(|| ptext.strip_prefix("assume "))
        else {
            break;
        };
        let (cond_expr, cond_ty) = parse_expr_str(cond_str.trim(), lines[*pos].no, &env, None, ctx)?;
        if cond_ty != Type::Bool {
            return Err(format!(
                "line {}: precondition must be Bool, got '{}'",
                lines[*pos].no,
                ctx.type_name(cond_ty)
            ));
        }
        preconds.push(cond_expr);
        *pos += 1;
    }

    if *pos >= lines.len() || lines[*pos].indent != 4 {
        return Err(format!(
            "line {hdr_line}: '{tname}' needs a claim indented 4 spaces, for example 'then total is at most limit'"
        ));
    }
    let mut existentials = Vec::new();
    let mut scope = env.clone();
    let ParsedGoal { op, lhs, rhs, pointwise } = loop {
        let Some(line) = lines.get(*pos).filter(|l| l.indent == 4) else {
            return Err(format!("line {hdr_line}: add 'where <claim>' after the witnesses"));
        };
        *pos += 1;
        let claim = if scope.contains_key("then") {
            line.text
        } else {
            line.text.strip_prefix("then ").unwrap_or(line.text)
        };
        let Some(rest) = claim.strip_prefix("there is ").or_else(|| claim.strip_prefix("exists ")) else {
            let comparison = if existentials.is_empty() {
                claim
            } else {
                claim.strip_prefix("where ").ok_or_else(|| {
                    format!("line {}: expected another 'there is' or 'where <claim>'", line.no)
                })?
            };
            break parse_goal_comparison(comparison, line.no, &scope, ctx)?;
        };
        let (binding, inline) = rest.split_once(" where ").map_or((rest, None), |(b, c)| (b, Some(c)));
        let Some((name, ty)) = binding.split_once(':') else {
            return Err(format!("line {}: expected 'there is name: Type'", line.no));
        };
        let name = name.trim().to_string();
        if !matches!(tokenize(&name, line.no)?.as_slice(), [Tok::Word(_)]) {
            return Err(format!("line {}: invalid existential variable name '{name}'", line.no));
        }
        if scope.contains_key(&name) {
            return Err(format!("line {}: '{name}' already names a parameter or witness", line.no));
        }
        let tokens = tokenize(ty.trim(), line.no)?;
        let (ty, refinement) = ctx.resolve_type_toks_refined(&tokens, line.no, &scope)?;
        scope.insert(name.clone(), ty);
        let requirements = match refinement {
            Some((_, binder, mut predicate)) => {
                protect_scope(&mut predicate, &scope, ctx)?;
                refinement_goals(subst_expr_var(&predicate, &binder, &Expr::Var(name.clone())))
            }
            None => Vec::new(),
        };
        existentials.push(Existential { name, ty, requirements });
        if let Some(comparison) = inline {
            break parse_goal_comparison(comparison, line.no, &scope, ctx)?;
        }
    };
    // Moving a universal input before a witness would let the witness vary
    // with the input. Preserve the original quantifier order in that case.
    let pointwise = if existentials.is_empty() { pointwise } else { None };
    let proof = parse_proof_script(lines, pos, (op, pointwise), &env, &existentials, ctx)?;

    let idx = ctx.theorems.len();
    ctx.thm_names.insert(tname.clone(), idx);
    ctx.theorems.push(TheoremDecl {
        name: tname.clone(),
        call_context: None,
        is_law,
        type_params,
        params,
        existentials,
        preconds,
        op,
        pointwise,
        lhs,
        rhs,
        proof,
    });
    ctx.active_type_vars.clear();
    Ok(())
}

/// Parses a detached `proof <law_name>` block (typically in `PROOF.bean` after helper lemmas)
/// and moves the target law after the helper lemmas so topological proof order is preserved.
fn parse_detached_proof(
    header: &str,
    hdr_line: usize,
    lines: &[Line<'_>],
    pos: &mut usize,
    ctx: &mut BuildCtx,
) -> Result<(), String> {
    let tname = header.trim().trim_end_matches(':').trim().to_string();
    let Some(&old_idx) = ctx.thm_names.get(&tname) else {
        return Err(format!(
            "line {hdr_line}: 'proof {tname}' refers to unknown law or guarantee '{tname}'"
        ));
    };
    let thm_params = ctx.theorems[old_idx].params.clone();
    let thm_tparams = ctx.theorems[old_idx].type_params.clone();
    let existentials = ctx.theorems[old_idx].existentials.clone();
    let goal = (ctx.theorems[old_idx].op, ctx.theorems[old_idx].pointwise);
    ctx.active_type_vars.clear();
    for &tv in &thm_tparams {
        let nm = ctx.type_var_names[tv].clone();
        ctx.active_type_vars.insert(nm, tv);
    }
    let env: HashMap<String, Type> = thm_params.into_iter().collect();

    let ProofScript { strategy, mut using } =
        parse_proof_script(lines, pos, goal, &env, &existentials, ctx)?;
    ctx.active_type_vars.clear();

    // Ensure no cyclic dependency (`proof X` cannot cite `X` itself).
    if using.contains(&old_idx) {
        return Err(format!(
            "line {hdr_line}: proof of '{tname}' cannot cite itself in 'using'"
        ));
    }

    // Move theorem to the end of `ctx.theorems` so any helper lemmas declared between
    // `LAWS.bean` and `proof <tname>` are verified before `<tname>`!
    let mut thm = ctx.theorems.remove(old_idx);
    for other in &mut ctx.theorems {
        for u in &mut other.proof.using {
            if *u == old_idx {
                return Err(format!(
                    "line {hdr_line}: cannot supply detached proof for '{tname}' after another theorem already depended on it"
                ));
            }
            if *u > old_idx {
                *u -= 1;
            }
        }
    }
    for u in &mut using {
        if *u > old_idx {
            *u -= 1;
        }
    }
    thm.proof = ProofScript { strategy, using };
    ctx.theorems.push(thm);
    ctx.thm_names.clear();
    for (i, t) in ctx.theorems.iter().enumerate() {
        ctx.thm_names.insert(t.name.clone(), i);
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn parse_proof_directives(
    lines: &[Line<'_>],
    pos: &mut usize,
    base_indent: usize,
    (goal_op, pointwise): (GoalOp, Option<usize>),
    env: &HashMap<String, Type>,
    ctx: &mut BuildCtx,
    strategy: &mut ProofStrategy,
    using: &mut Vec<usize>,
) -> Result<(), String> {
    let text = lines[*pos].text;
    let line_no = lines[*pos].no;
    if text == "todo" || text == "open" {
        *strategy = ProofStrategy::Todo;
        *pos += 1;
    } else if text == "calc"
        || text == "calc:"
        || text == "step by step"
        || text == "step by step:"
        || text == "prove step by step"
        || text == "prove step by step:"
    {
        if goal_op != GoalOp::Eq {
            return Err(format!(
                "line {line_no}: step-by-step 'calc' proof chains require an equality goal 'LHS == RHS'"
            ));
        }
        *pos += 1;
        let mut steps = Vec::new();
        while *pos < lines.len() && lines[*pos].indent > base_indent {
            let sline = &lines[*pos];
            let expr_str = sline
                .text
                .strip_prefix("==")
                .map(str::trim)
                .unwrap_or(sline.text.trim());
            let expected = pointwise.map(Type::Fn);
            let (e, ty) = parse_expr_str_expected(expr_str, sline.no, env, None, expected, ctx)?;
            if let Some(signature) = expected {
                if ty != signature {
                    return Err(format!("line {}: expected a step of type '{}', got '{}'",
                        sline.no, ctx.type_name(signature), ctx.type_name(ty)));
                }
            }
            steps.push(e);
            *pos += 1;
        }
        if steps.len() < 2 {
            return Err(format!(
                "line {line_no}: 'calc' proof block requires at least 2 expressions"
            ));
        }
        *strategy = ProofStrategy::Calc(steps);
    } else if let Some(by_rest) = text
        .strip_prefix("prove by ")
        .or_else(|| text.strip_prefix("by "))
    {
        parse_by_clause(by_rest, line_no, env, ctx, strategy, using)?;
        *pos += 1;
        if *pos < lines.len() && lines[*pos].indent == base_indent {
            if let Some(list) = lines[*pos].text.strip_prefix("using ") {
                parse_using_list(list, lines[*pos].no, ctx, using)?;
                *pos += 1;
            }
        }
    } else if let Some(list) = text.strip_prefix("using ") {
        parse_using_list(list, line_no, ctx, using)?;
        *pos += 1;
    } else if text == "proof" || text == "proof:" {
        *strategy = ProofStrategy::Direct;
        *pos += 1;
        while *pos < lines.len() && lines[*pos].indent > base_indent {
            let pline = &lines[*pos];
            if pline.text == "todo" || pline.text == "open" {
                *strategy = ProofStrategy::Todo;
            } else if let Some(by_rest) = pline
                .text
                .strip_prefix("prove by ")
                .or_else(|| pline.text.strip_prefix("by "))
            {
                parse_by_clause(by_rest, pline.no, env, ctx, strategy, using)?;
            } else if let Some(list) = pline.text.strip_prefix("using ") {
                parse_using_list(list, pline.no, ctx, using)?;
            } else {
                parse_by_clause(pline.text, pline.no, env, ctx, strategy, using)?;
            }
            *pos += 1;
        }
    } else {
        parse_by_clause(text, line_no, env, ctx, strategy, using)?;
        *pos += 1;
    }
    Ok(())
}

fn parse_by_clause(
    text: &str,
    line_no: usize,
    env: &HashMap<String, Type>,
    ctx: &BuildCtx,
    strategy: &mut ProofStrategy,
    using: &mut Vec<usize>,
) -> Result<(), String> {
    let (main_part, using_part) = match text.split_once(" using ") {
        Some((m, u)) => (m.trim(), Some(u.trim())),
        None => (text.trim(), None),
    };
    if let Some(var) = main_part
        .strip_prefix("induction on ")
        .or_else(|| main_part.strip_prefix("induction "))
    {
        let v = var.trim().to_string();
        let Some(&ty) = env.get(&v) else {
            return Err(format!("line {line_no}: unknown induction variable '{v}'"));
        };
        if !matches!(ty, Type::Data(_) | Type::App(_)) {
            return Err(format!(
                "line {line_no}: induction variable '{v}' must have an inductive data type, got '{}'",
                ctx.type_name(ty)
            ));
        }
        *strategy = ProofStrategy::Induction(v);
    } else if let Some(var) = main_part
        .strip_prefix("checking every case of ")
        .or_else(|| main_part.strip_prefix("cases on "))
        .or_else(|| main_part.strip_prefix("cases "))
    {
        let v = var.trim().to_string();
        let Some(&ty) = env.get(&v) else {
            return Err(format!("line {line_no}: unknown cases variable '{v}'"));
        };
        if !matches!(ty, Type::Data(_) | Type::App(_) | Type::Bool) {
            return Err(format!(
                "line {line_no}: 'cases' requires a data or Bool variable"
            ));
        }
        *strategy = ProofStrategy::Cases(v);
    } else if main_part == "direct" {
        *strategy = ProofStrategy::Direct;
    } else if main_part == "auto" {
        *strategy = ProofStrategy::Auto;
    } else if main_part == "todo" || main_part == "open" {
        *strategy = ProofStrategy::Todo;
    } else {
        return Err(format!(
            "line {line_no}: expected 'induction [on] VAR', 'cases [on] VAR', 'checking every case of VAR', 'direct', or 'auto' (optionally followed by 'using l1, l2')"
        ));
    }
    if let Some(u) = using_part {
        parse_using_list(u, line_no, ctx, using)?;
    }
    Ok(())
}

fn parse_using_list(
    list: &str,
    line_no: usize,
    ctx: &BuildCtx,
    using: &mut Vec<usize>,
) -> Result<(), String> {
    for item in list.split(',') {
        let lname = item.trim();
        let &thm_idx = ctx.thm_names.get(lname).ok_or_else(|| {
            format!("line {line_no}: unknown or not-yet-proved theorem '{lname}' in 'using'")
        })?;
        using.push(thm_idx);
    }
    Ok(())
}

/// Parses a block at `block_indent`, supporting zero or more `let name = expr` lines
/// followed by a final expression (or `match`).
fn parse_block(
    lines: &[Line<'_>],
    pos: &mut usize,
    block_indent: usize,
    env: &mut HashMap<String, Type>,
    fork_ctx: Option<(&[Type], Type)>,
    expected: Option<Type>,
    ctx: &mut BuildCtx,
) -> Result<(Expr, Type), String> {
    if *pos >= lines.len() || lines[*pos].indent < block_indent {
        return Err("unexpected end of block; expected an expression".to_string());
    }
    let line = &lines[*pos];
    if let Some(rest) = line.text.strip_prefix("print ") {
        if !ctx.in_io_fn {
            return Err(format!(
                "line {}: 'print' is only allowed inside an 'io fn' so pure functions and proofs stay side-effect-free",
                line.no
            ));
        }
        let (msg, value) = parse_print_args(rest.trim(), line.no, env, fork_ctx, ctx)?;
        *pos += 1;
        let (body_expr, body_ty) =
            parse_block(lines, pos, block_indent, env, fork_ctx, expected, ctx)?;
        return Ok((
            Expr::Print {
                msg,
                value: value.map(Box::new),
                body: Box::new(body_expr),
            },
            body_ty,
        ));
    }
    if let Some(rest) = line.text.strip_prefix("let ") {
        let Some((lhs, rhs)) = rest.split_once('=') else {
            return Err(format!("line {}: expected 'let NAME = <expr>'", line.no));
        };
        let lhs_clean = lhs
            .trim()
            .strip_prefix('(')
            .and_then(|s| s.strip_suffix(')'))
            .unwrap_or(lhs.trim());
        if let Some((n1_raw, n2_raw)) = lhs_clean.split_once(',') {
            // Explicit Bend-style parallel binding: `let a, b = parallel(expr1, expr2)`
            let name1 = n1_raw.trim().to_string();
            let name2 = n2_raw.trim().to_string();
            if name1.is_empty()
                || name2.is_empty()
                || name1.contains(' ')
                || name2.contains(' ')
                || name1 == name2
            {
                return Err(format!(
                    "line {}: expected two distinct variable names in 'let a, b = parallel(e1, e2)'",
                    line.no
                ));
            }
            let rhs_trim = rhs.trim();
            let inner_args = rhs_trim
                .strip_prefix("parallel(")
                .and_then(|s| s.strip_suffix(')'))
                .ok_or_else(|| {
                    format!(
                        "line {}: expected 'let {name1}, {name2} = parallel(expr1, expr2)'",
                        line.no
                    )
                })?;
            let (e1_str, e2_str) = split_pair_at_top_comma(inner_args).ok_or_else(|| {
                format!(
                    "line {}: 'parallel(expr1, expr2)' expects exactly two comma-separated expressions",
                    line.no
                )
            })?;
            let (val1, ty1) = parse_expr_str(e1_str.trim(), line.no, env, fork_ctx, ctx)?;
            let (val2, ty2) = parse_expr_str(e2_str.trim(), line.no, env, fork_ctx, ctx)?;
            *pos += 1;
            let mut inner_env = env.clone();
            inner_env.insert(name1.clone(), ty1);
            inner_env.insert(name2.clone(), ty2);
            let (body_expr, body_ty) =
                parse_block(lines, pos, block_indent, &mut inner_env, fork_ctx, expected, ctx)?;
            return Ok((
                Expr::ParLet {
                    types: (ty1, ty2),
                    name1,
                    val1: Box::new(val1),
                    name2,
                    val2: Box::new(val2),
                    body: Box::new(body_expr),
                },
                body_ty,
            ));
        }
        let vname = lhs.trim().to_string();
        if vname.is_empty() || vname.contains(' ') {
            return Err(format!("line {}: invalid variable name '{vname}'", line.no));
        }
        let (val_expr, val_ty) = parse_expr_str(rhs.trim(), line.no, env, fork_ctx, ctx)?;
        *pos += 1;
        let mut inner_env = env.clone();
        inner_env.insert(vname.clone(), val_ty);
        let (body_expr, body_ty) =
            parse_block(lines, pos, block_indent, &mut inner_env, fork_ctx, expected, ctx)?;
        return Ok((
            Expr::Let {
                ty: val_ty,
                name: vname,
                value: Box::new(val_expr),
                body: Box::new(body_expr),
            },
            body_ty,
        ));
    }
    *pos += 1;
    parse_inline_or_nested_expr(
        line.text,
        line.no,
        block_indent,
        lines,
        pos,
        env,
        fork_ctx,
        expected,
        ctx,
    )
}

#[allow(clippy::too_many_arguments)]
fn parse_arm_body(
    inline_text: &str,
    line_no: usize,
    arm_indent: usize,
    lines: &[Line<'_>],
    pos: &mut usize,
    env: &mut HashMap<String, Type>,
    fork_ctx: Option<(&[Type], Type)>,
    expected: Option<Type>,
    ctx: &mut BuildCtx,
) -> Result<(Expr, Type), String> {
    if inline_text.is_empty() {
        if *pos >= lines.len() || lines[*pos].indent <= arm_indent {
            return Err(format!(
                "line {line_no}: expected indented expression body on next line"
            ));
        }
        let body_indent = lines[*pos].indent;
        parse_block(lines, pos, body_indent, env, fork_ctx, expected, ctx)
    } else {
        parse_inline_or_nested_expr(
            inline_text,
            line_no,
            arm_indent,
            lines,
            pos,
            env,
            fork_ctx,
            expected,
            ctx,
        )
    }
}

/// Recursive rich pattern (supports nested constructors like `Stack.push(b, Stack.push(a, tail))`).
#[derive(Clone)]
enum RichPattern {
    Wildcard,
    Var(String),
    Ctor {
        data_idx: usize,
        ctor_idx: usize,
        subpats: Vec<RichPattern>,
    },
}

impl RichPattern {
    fn collect_bindings(&self, out: &mut Vec<(String, Type)>, ctx: &mut BuildCtx, ty: Type) {
        match self {
            RichPattern::Wildcard => {}
            RichPattern::Var(v) => out.push((v.clone(), ty)),
            RichPattern::Ctor {
                data_idx,
                ctor_idx,
                subpats,
            } => {
                let targs = ctx
                    .data_idx_of(ty)
                    .map(|(_, a)| a)
                    .unwrap_or_default();
                let ftys = ctx.ctor_field_types(*data_idx, *ctor_idx, &targs);
                for (sp, fty) in subpats.iter().zip(ftys) {
                    sp.collect_bindings(out, ctx, fty);
                }
            }
        }
    }

    fn is_nested(&self) -> bool {
        match self {
            RichPattern::Ctor { subpats, .. } => {
                subpats.iter().any(|sp| matches!(sp, RichPattern::Ctor { .. }))
            }
            _ => false,
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn parse_inline_or_nested_expr(
    text: &str,
    line_no: usize,
    parent_indent: usize,
    lines: &[Line<'_>],
    pos: &mut usize,
    env: &mut HashMap<String, Type>,
    fork_ctx: Option<(&[Type], Type)>,
    expected: Option<Type>,
    ctx: &mut BuildCtx,
) -> Result<(Expr, Type), String> {
    if let Some(rest) = text.strip_prefix("match ") {
        let (scrut, scrut_ty) = parse_expr_str(rest.trim(), line_no, env, fork_ctx, ctx)?;
        let Some((data_idx, scrut_targs)) = ctx.data_idx_of(scrut_ty) else {
            return Err(format!(
                "line {line_no}: 'match' requires an inductive data type, got '{}'",
                ctx.type_name(scrut_ty)
            ));
        };

        let mut raw_arms: Vec<(usize, RichPattern, Expr)> = Vec::new();
        let mut arm_ret_ty: Option<Type> = expected;

        while *pos < lines.len() && lines[*pos].indent > parent_indent {
            let arm_line = &lines[*pos];
            let arm_indent = arm_line.indent;
            let Some((pat_str, body_str)) = split_arm_arrow(arm_line.text) else {
                return Err(format!(
                    "line {}: expected '<pattern> => <expr>' in match arm",
                    arm_line.no
                ));
            };
            let rpat = parse_rich_pattern(pat_str.trim(), scrut_ty, arm_line.no, ctx)?;
            let mut bindings = Vec::new();
            rpat.collect_bindings(&mut bindings, ctx, scrut_ty);
            let mut seen_b = HashSet::new();
            let mut arm_env = env.clone();
            for (bname, bty) in bindings {
                if !seen_b.insert(bname.clone()) {
                    return Err(format!(
                        "line {}: duplicate pattern binding '{bname}'",
                        arm_line.no
                    ));
                }
                arm_env.insert(bname, bty);
            }
            *pos += 1;
            let (body, bty) = parse_arm_body(
                body_str.trim(),
                arm_line.no,
                arm_indent,
                lines,
                pos,
                &mut arm_env,
                fork_ctx,
                arm_ret_ty,
                ctx,
            )?;
            if let Some(prev_ty) = arm_ret_ty {
                if prev_ty != bty {
                    return Err(format!(
                        "line {}: match arm returns '{}', expected '{}'",
                        arm_line.no,
                        ctx.type_name(bty),
                        ctx.type_name(prev_ty)
                    ));
                }
            } else {
                arm_ret_ty = Some(bty);
            }
            raw_arms.push((arm_line.no, rpat, body));
        }

        let ret_ty = arm_ret_ty.ok_or_else(|| {
            format!("line {line_no}: match expression must have at least one arm")
        })?;
        let match_expr = lower_match_arms(scrut, data_idx, scrut_targs, raw_arms, line_no, ctx)?;
        return Ok((match_expr, ret_ty));
    }

    // Multi-line `if <cond>` / `else` block (inline `if c then a else b` falls through to `parse_expr_str`)
    if let Some(cond_str) = text.strip_prefix("if ") {
        if !cond_str.contains(" then ") {
            let cond_str = cond_str.trim().trim_end_matches(':').trim();
            let (cond, cond_ty) = parse_expr_str(cond_str, line_no, env, fork_ctx, ctx)?;
            if cond_ty != Type::Bool {
                return Err(format!(
                    "line {line_no}: 'if' condition must be Bool, got '{}'",
                    ctx.type_name(cond_ty)
                ));
            }
            if *pos >= lines.len() || lines[*pos].indent <= parent_indent {
                return Err(format!(
                    "line {line_no}: expected indented body after 'if {cond_str}'"
                ));
            }
            let then_indent = lines[*pos].indent;
            let mut then_env = env.clone();
            let (then_br, then_ty) =
                parse_block(lines, pos, then_indent, &mut then_env, fork_ctx, expected, ctx)?;
            if *pos >= lines.len() || lines[*pos].indent != parent_indent {
                return Err(format!(
                    "line {line_no}: expected matching 'else' branch for multi-line 'if'"
                ));
            }
            let else_line = &lines[*pos];
            let else_inline = if else_line.text == "else" || else_line.text == "else:" {
                ""
            } else if let Some(r) = else_line.text.strip_prefix("else ") {
                r.trim()
            } else {
                return Err(format!(
                    "line {}: expected 'else' branch for 'if'",
                    else_line.no
                ));
            };
            *pos += 1;
            let mut else_env = env.clone();
            let (else_br, else_ty) = parse_arm_body(
                else_inline,
                else_line.no,
                parent_indent,
                lines,
                pos,
                &mut else_env,
                fork_ctx,
                Some(then_ty),
                ctx,
            )?;
            if then_ty != else_ty {
                return Err(format!(
                    "line {line_no}: 'if' branches return '{}' and '{}'",
                    ctx.type_name(then_ty),
                    ctx.type_name(else_ty)
                ));
            }
            return Ok((
                Expr::If {
                    cond: Box::new(cond),
                    then_br: Box::new(then_br),
                    else_br: Box::new(else_br),
                },
                then_ty,
            ));
        }
    }

    parse_expr_str_expected(text, line_no, env, fork_ctx, expected, ctx)
}

fn lower_match_arms(
    scrut: Expr,
    data_idx: usize,
    scrut_type_args: Vec<Type>,
    raw_arms: Vec<(usize, RichPattern, Expr)>,
    line_no: usize,
    ctx: &mut BuildCtx,
) -> Result<Expr, String> {
    let has_nested = raw_arms.iter().any(|(_, p, _)| p.is_nested());
    if !has_nested {
        let mut seen_ctors = HashSet::new();
        let mut has_wildcard = false;
        let mut arms = Vec::new();
        for (arm_line, rpat, body) in raw_arms {
            match rpat {
                RichPattern::Wildcard => {
                    has_wildcard = true;
                    arms.push(MatchArm {
                        pattern: Pattern::Wildcard,
                        body,
                    });
                }
                RichPattern::Var(v) => {
                    has_wildcard = true;
                    arms.push(MatchArm {
                        pattern: Pattern::Wildcard,
                        body: Expr::Let {
                            ty: ctx.intern_type_app(data_idx, scrut_type_args.clone()),
                            name: v,
                            value: Box::new(scrut.clone()),
                            body: Box::new(body),
                        },
                    });
                }
                RichPattern::Ctor {
                    data_idx: pd,
                    ctor_idx: pc,
                    subpats,
                } => {
                    if !seen_ctors.insert(pc) {
                        return Err(format!(
                            "line {arm_line}: duplicate constructor '{}' in match",
                            ctx.types[pd].constructors[pc].name
                        ));
                    }
                    let bindings = subpats
                        .into_iter()
                        .map(|sp| match sp {
                            RichPattern::Var(v) => v,
                            RichPattern::Wildcard => "_".to_string(),
                            RichPattern::Ctor { .. } => unreachable!(),
                        })
                        .collect();
                    arms.push(MatchArm {
                        pattern: Pattern::Ctor {
                            data_idx: pd,
                            ctor_idx: pc,
                            bindings,
                        },
                        body,
                    });
                }
            }
        }
        if !has_wildcard {
            for (c_idx, ctor) in ctx.types[data_idx].constructors.iter().enumerate() {
                if !seen_ctors.contains(&c_idx) {
                    return Err(format!(
                        "line {line_no}: non-exhaustive match on '{}': missing constructor '{}'",
                        ctx.types[data_idx].name, ctor.name
                    ));
                }
            }
        }
        return Ok(Expr::Match {
            scrutinee: Box::new(scrut),
            data_idx,
            scrut_type_args,
            arms,
        });
    }

    // General pattern-matrix compilation (handles arbitrary nested constructor patterns
    // and verifies exhaustiveness without requiring a redundant wildcard arm).
    let rows = raw_arms
        .into_iter()
        .map(|(_, pat, body)| PatRow {
            pats: vec![pat],
            lets: Vec::new(),
            body,
        })
        .collect();
    let mut tmp_id = 0usize;
    let scrut_ty = ctx.intern_type_app(data_idx, scrut_type_args);
    compile_pat_matrix(vec![(scrut, scrut_ty)], rows, line_no, ctx, &mut tmp_id)
}

struct PatRow {
    pats: Vec<RichPattern>,
    lets: Vec<(String, Type, Expr)>,
    body: Expr,
}

fn compile_pat_matrix(
    scruts: Vec<(Expr, Type)>,
    rows: Vec<PatRow>,
    line_no: usize,
    ctx: &mut BuildCtx,
    tmp_id: &mut usize,
) -> Result<Expr, String> {
    if rows.is_empty() {
        return Err(format!(
            "line {line_no}: non-exhaustive match (some nested constructor combinations are not covered)"
        ));
    }
    // Check if the first row matches unconditionally (all Wildcard / Var).
    if rows[0]
        .pats
        .iter()
        .all(|p| matches!(p, RichPattern::Wildcard | RichPattern::Var(_)))
    {
        let row = rows.into_iter().next().unwrap();
        let mut lets = row.lets;
        for (pat, (sc, ty)) in row.pats.into_iter().zip(scruts) {
            if let RichPattern::Var(v) = pat {
                lets.push((v, ty, sc));
            }
        }
        let mut expr = row.body;
        for (name, ty, val) in lets.into_iter().rev() {
            if matches!(&val, Expr::Var(u) if u == &name) {
                continue;
            }
            expr = Expr::Let {
                ty,
                name,
                value: Box::new(val),
                body: Box::new(expr),
            };
        }
        return Ok(expr);
    }

    // Pick the first column that inspects a constructor.
    let col = (0..scruts.len())
        .find(|&c| {
            rows.iter()
                .any(|r| matches!(r.pats[c], RichPattern::Ctor { .. }))
        })
        .expect("at least one constructor pattern exists");
    let (col_scrut, col_ty) = scruts[col].clone();
    let Some((col_data_idx, col_targs)) = ctx.data_idx_of(col_ty) else {
        return Err(format!(
            "line {line_no}: constructor pattern on non-data type '{}'",
            ctx.type_name(col_ty)
        ));
    };

    let mut arms = Vec::new();
    let num_ctors = ctx.types[col_data_idx].constructors.len();
    for c_idx in 0..num_ctors {
        let field_tys = ctx.ctor_field_types(col_data_idx, c_idx, &col_targs);
        let arity = field_tys.len();
        let mut field_names = Vec::with_capacity(arity);
        let mut field_scruts = Vec::with_capacity(arity);
        for fty in field_tys {
            *tmp_id += 1;
            let fname = format!("__pat_{}", *tmp_id);
            field_names.push(fname.clone());
            field_scruts.push((Expr::Var(fname), fty));
        }

        let mut next_scruts = Vec::with_capacity(scruts.len() - 1 + arity);
        next_scruts.extend_from_slice(&scruts[..col]);
        next_scruts.extend(field_scruts);
        next_scruts.extend_from_slice(&scruts[col + 1..]);

        let mut next_rows = Vec::new();
        for row in &rows {
            match &row.pats[col] {
                RichPattern::Ctor {
                    ctor_idx, subpats, ..
                } if *ctor_idx == c_idx => {
                    let mut npats = Vec::with_capacity(row.pats.len() - 1 + arity);
                    npats.extend_from_slice(&row.pats[..col]);
                    npats.extend(subpats.iter().cloned());
                    npats.extend_from_slice(&row.pats[col + 1..]);
                    next_rows.push(PatRow {
                        pats: npats,
                        lets: row.lets.clone(),
                        body: row.body.clone(),
                    });
                }
                RichPattern::Ctor { .. } => {}
                RichPattern::Wildcard => {
                    let mut npats = Vec::with_capacity(row.pats.len() - 1 + arity);
                    npats.extend_from_slice(&row.pats[..col]);
                    npats.extend(std::iter::repeat_n(RichPattern::Wildcard, arity));
                    npats.extend_from_slice(&row.pats[col + 1..]);
                    next_rows.push(PatRow {
                        pats: npats,
                        lets: row.lets.clone(),
                        body: row.body.clone(),
                    });
                }
                RichPattern::Var(v) => {
                    let mut npats = Vec::with_capacity(row.pats.len() - 1 + arity);
                    npats.extend_from_slice(&row.pats[..col]);
                    npats.extend(std::iter::repeat_n(RichPattern::Wildcard, arity));
                    npats.extend_from_slice(&row.pats[col + 1..]);
                    let mut nlets = row.lets.clone();
                    nlets.push((v.clone(), col_ty, col_scrut.clone()));
                    next_rows.push(PatRow {
                        pats: npats,
                        lets: nlets,
                        body: row.body.clone(),
                    });
                }
            }
        }

        let arm_body = compile_pat_matrix(next_scruts, next_rows, line_no, ctx, tmp_id)?;
        arms.push(MatchArm {
            pattern: Pattern::Ctor {
                data_idx: col_data_idx,
                ctor_idx: c_idx,
                bindings: field_names,
            },
            body: arm_body,
        });
    }

    Ok(Expr::Match {
        scrutinee: Box::new(col_scrut),
        data_idx: col_data_idx,
        scrut_type_args: col_targs,
        arms,
    })
}

fn parse_rich_pattern(
    text: &str,
    expected_ty: Type,
    line_no: usize,
    ctx: &mut BuildCtx,
) -> Result<RichPattern, String> {
    let toks = tokenize(text, line_no)?;
    let mut pos = 0;
    let pat = parse_rich_pattern_toks(&toks, &mut pos, expected_ty, line_no, ctx)?;
    if pos != toks.len() {
        return Err(format!("line {line_no}: unexpected trailing tokens in pattern"));
    }
    Ok(pat)
}

fn parse_rich_pattern_toks(
    toks: &[Tok],
    pos: &mut usize,
    expected_ty: Type,
    line_no: usize,
    ctx: &mut BuildCtx,
) -> Result<RichPattern, String> {
    match toks.get(*pos) {
        Some(Tok::Underscore) => {
            *pos += 1;
            Ok(RichPattern::Wildcard)
        }
        Some(Tok::Word(w)) => {
            let exp_data_opt = ctx.data_idx_of(expected_ty);
            // Check scoped `Type.ctor`
            let (ctor_res, consumed_scoped) = if matches!(toks.get(*pos + 1), Some(Tok::Dot)) {
                let Some(Tok::Word(cname)) = toks.get(*pos + 2) else {
                    return Err(format!("line {line_no}: expected constructor name after '{w}.'"));
                };
                let pair = ctx.resolve_scoped_ctor(w, cname, line_no)?;
                (Some(pair), true)
            } else if let Some((exp_d, _)) = &exp_data_opt {
                let found = ctx.types[*exp_d]
                    .constructors
                    .iter()
                    .position(|c| c.name == *w)
                    .map(|c_idx| (*exp_d, c_idx));
                (found, false)
            } else {
                (None, false)
            };

            if let Some((data_idx, ctor_idx)) = ctor_res {
                let Some((exp_d, exp_targs)) = exp_data_opt else {
                    return Err(format!(
                        "line {line_no}: pattern constructor belongs to '{}', expected '{}'",
                        ctx.types[data_idx].name,
                        ctx.type_name(expected_ty)
                    ));
                };
                if exp_d != data_idx {
                    return Err(format!(
                        "line {line_no}: pattern constructor belongs to '{}', expected '{}'",
                        ctx.types[data_idx].name,
                        ctx.type_name(expected_ty)
                    ));
                }
                *pos += if consumed_scoped { 3 } else { 1 };
                let field_tys = ctx.ctor_field_types(data_idx, ctor_idx, &exp_targs);
                let expected_fields = field_tys.len();
                let mut subpats = Vec::new();
                if matches!(toks.get(*pos), Some(Tok::LParen)) {
                    *pos += 1;
                    if !matches!(toks.get(*pos), Some(Tok::RParen)) {
                        for fty in field_tys {
                            subpats.push(parse_rich_pattern_toks(toks, pos, fty, line_no, ctx)?);
                            match toks.get(*pos) {
                                Some(Tok::Comma) => {
                                    *pos += 1;
                                }
                                Some(Tok::RParen) => break,
                                _ => {
                                    return Err(format!(
                                        "line {line_no}: expected ',' or ')' in constructor pattern"
                                    ));
                                }
                            }
                        }
                    }
                    if !matches!(toks.get(*pos), Some(Tok::RParen)) {
                        return Err(format!("line {line_no}: expected ')' in constructor pattern"));
                    }
                    *pos += 1;
                }
                if subpats.len() != expected_fields {
                    return Err(format!(
                        "line {line_no}: constructor '{}' expects {} field(s), got {}",
                        ctx.types[data_idx].constructors[ctor_idx].name,
                        expected_fields,
                        subpats.len()
                    ));
                }
                return Ok(RichPattern::Ctor {
                    data_idx,
                    ctor_idx,
                    subpats,
                });
            }

            // Otherwise plain variable binding (must not have `(...)` after it!)
            if matches!(toks.get(*pos + 1), Some(Tok::LParen)) {
                return Err(format!(
                    "line {line_no}: unknown constructor '{w}' for type '{}'",
                    ctx.type_name(expected_ty)
                ));
            }
            *pos += 1;
            Ok(RichPattern::Var(w.clone()))
        }
        _ => Err(format!("line {line_no}: expected pattern")),
    }
}

fn parse_simple_ctor_pattern(
    pat: &str,
    expected_data: usize,
    expected_ty: Type,
    line_no: usize,
    ctx: &mut BuildCtx,
) -> Result<(usize, Vec<String>), String> {
    let rp = parse_rich_pattern(pat, expected_ty, line_no, ctx)?;
    match rp {
        RichPattern::Ctor {
            data_idx,
            ctor_idx,
            subpats,
        } if data_idx == expected_data => {
            let mut bindings = Vec::with_capacity(subpats.len());
            let mut seen = HashSet::new();
            for sp in subpats {
                match sp {
                    RichPattern::Var(v) => {
                        if !seen.insert(v.clone()) {
                            return Err(format!("line {line_no}: duplicate pattern binding '{v}'"));
                        }
                        bindings.push(v);
                    }
                    RichPattern::Wildcard => bindings.push("_".to_string()),
                    RichPattern::Ctor { .. } => {
                        return Err(format!(
                            "line {line_no}: nested constructor patterns are not supported in 'fold' (use 'match')"
                        ));
                    }
                }
            }
            Ok((ctor_idx, bindings))
        }
        _ => Err(format!(
            "line {line_no}: expected constructor pattern of '{}'",
            ctx.types[expected_data].name
        )),
    }
}

fn parse_expr_str(
    text: &str,
    line_no: usize,
    env: &HashMap<String, Type>,
    fork_ctx: Option<(&[Type], Type)>,
    ctx: &mut BuildCtx,
) -> Result<(Expr, Type), String> {
    parse_expr_str_expected(text, line_no, env, fork_ctx, None, ctx)
}

fn parse_expr_str_expected(
    text: &str,
    line_no: usize,
    env: &HashMap<String, Type>,
    fork_ctx: Option<(&[Type], Type)>,
    expected: Option<Type>,
    ctx: &mut BuildCtx,
) -> Result<(Expr, Type), String> {
    let toks = tokenize(text, line_no)?;
    let mut ep = ExprParser::new(&toks, line_no, env, fork_ctx, expected, ctx);
    let res = ep.parse_expr_expected(expected)?;
    ep.expect_end()?;
    Ok(res)
}

pub fn parse_standalone_expr(program: &mut Program, text: &str) -> Result<(Expr, Type), String> {
    let mut ctx = BuildCtx::new();
    for (i, d) in program.types.iter().enumerate() {
        ctx.type_names.insert(d.name.clone(), i);
        for (c_idx, c) in d.constructors.iter().enumerate() {
            ctx.ctors.entry(c.name.clone()).or_default().push((i, c_idx));
        }
    }
    ctx.types = program.types.clone();
    ctx.type_var_names = program.type_var_names.clone();
    ctx.single_use_vars = program.single_use_vars.clone();
    ctx.type_apps = program.type_apps.clone();
    ctx.fn_types = program.fn_types.clone();
    for (i, f) in program.functions.iter().enumerate() {
        ctx.func_names.insert(f.name.clone(), i);
    }
    ctx.functions = program.functions.clone();
    ctx.declaration_start = ctx.functions.len();
    ctx.in_io_fn = true;
    let env = HashMap::new();
    let result = parse_expr_str(text, 1, &env, None, &mut ctx)?;
    ctx.check_reusable_args()?;
    check_affine_expr(&result.0, &HashSet::new(), "run", 1, &ctx)?;
    // The expression can introduce new types such as Pair<Int>.
    program.type_apps = ctx.type_apps;
    program.fn_types = ctx.fn_types;
    Ok(result)
}

struct ExprParser<'a> {
    toks: &'a [Tok],
    pos: usize,
    line_no: usize,
    env: &'a HashMap<String, Type>,
    fork_ctx: Option<(&'a [Type], Type)>,
    expected: Option<Type>,
    ctx: &'a mut BuildCtx,
}

impl<'a> ExprParser<'a> {
    fn new(
        toks: &'a [Tok],
        line_no: usize,
        env: &'a HashMap<String, Type>,
        fork_ctx: Option<(&'a [Type], Type)>,
        expected: Option<Type>,
        ctx: &'a mut BuildCtx,
    ) -> Self {
        Self {
            toks,
            pos: 0,
            line_no,
            env,
            fork_ctx,
            expected,
            ctx,
        }
    }

    fn peek(&self) -> Option<&'a Tok> {
        self.toks.get(self.pos)
    }

    fn next_tok(&mut self) -> Option<&'a Tok> {
        let t = self.toks.get(self.pos)?;
        self.pos += 1;
        Some(t)
    }

    fn expect_end(&self) -> Result<(), String> {
        if self.pos < self.toks.len() {
            return Err(format!(
                "line {}: unexpected trailing token {:?}",
                self.line_no, self.toks[self.pos]
            ));
        }
        Ok(())
    }

    fn parse_expr(&mut self) -> Result<(Expr, Type), String> {
        if self.peek().is_some_and(|t| t.is_word("if")) {
            self.next_tok();
            let (cond, cty) = self.parse_expr()?;
            if cty != Type::Bool {
                return Err(format!("line {}: 'if' condition must be Bool", self.line_no));
            }
            if !self.next_tok().is_some_and(|t| t.is_word("then")) {
                return Err(format!(
                    "line {}: expected 'then' in if-expression",
                    self.line_no
                ));
            }
            let (t_br, tty) = self.parse_expr()?;
            if !self.next_tok().is_some_and(|t| t.is_word("else")) {
                return Err(format!(
                    "line {}: expected 'else' in if-expression",
                    self.line_no
                ));
            }
            let (e_br, ety) = self.parse_expr()?;
            if tty != ety {
                return Err(format!(
                    "line {}: 'if' branches have mismatched types '{}' and '{}'",
                    self.line_no,
                    self.ctx.type_name(tty),
                    self.ctx.type_name(ety)
                ));
            }
            return Ok((
                Expr::If {
                    cond: Box::new(cond),
                    then_br: Box::new(t_br),
                    else_br: Box::new(e_br),
                },
                tty,
            ));
        }
        self.parse_pipe()
    }

    /// Pipe operator: `x |> f` -> `f(x)`, `x |> f(a)` -> `f(a, x)`!
    fn parse_pipe(&mut self) -> Result<(Expr, Type), String> {
        let (mut lhs, mut lty) = self.parse_or()?;
        while matches!(self.peek(), Some(Tok::Pipe)) {
            self.next_tok();
            let Some(Tok::Word(fname)) = self.next_tok() else {
                return Err(format!(
                    "line {}: expected function or constructor name after '|>'",
                    self.line_no
                ));
            };
            // Scoped constructor after `|>`, e.g. `x |> BoxB.wrap`
            if matches!(self.peek(), Some(Tok::Dot)) {
                self.next_tok();
                let Some(Tok::Word(cname)) = self.next_tok() else {
                    return Err(format!(
                        "line {}: expected constructor name after '{fname}.'",
                        self.line_no
                    ));
                };
                let (data_idx, ctor_idx) =
                    self.ctx.resolve_scoped_ctor(fname, cname, self.line_no)?;
                let mut explicit_args = if matches!(self.peek(), Some(Tok::LParen)) {
                    self.parse_call_args()?
                } else {
                    Vec::new()
                };
                explicit_args.push((lhs, lty));
                let (e, t) = self.build_ctor_expr(data_idx, ctor_idx, explicit_args)?;
                lhs = e;
                lty = t;
                continue;
            }
            let (exp_param_tys, init_subst): (Option<Vec<Type>>, HashMap<usize, Type>) =
                if let Some(&fi) = self.ctx.func_names.get(fname) {
                    let ptys: Vec<Type> = self.ctx.functions[fi]
                        .params
                        .iter()
                        .map(|(_, t)| *t)
                        .collect();
                    let mut subst = HashMap::new();
                    if let Some(&last_p) = ptys.last() {
                        lty = lty.for_input(last_p);
                        self.ctx.unify_type(last_p, lty, &mut subst);
                    }
                    (Some(ptys), subst)
                } else {
                    (None, HashMap::new())
                };
            let mut explicit_args = if matches!(self.peek(), Some(Tok::LParen)) {
                self.parse_call_args_generic(exp_param_tys.as_deref(), init_subst)?
            } else {
                Vec::new()
            };
            explicit_args.push((lhs, lty));
            if let Some(opts) = self.ctx.ctors.get(fname) {
                if opts.len() == 1 {
                    let (data_idx, ctor_idx) = opts[0];
                    let (e, t) = self.build_ctor_expr(data_idx, ctor_idx, explicit_args)?;
                    lhs = e;
                    lty = t;
                    continue;
                }
            }
            let &func_idx = self.ctx.func_names.get(fname).ok_or_else(|| {
                format!(
                    "line {}: unknown function or constructor '{fname}' after '|>'",
                    self.line_no
                )
            })?;
            let (e, t) = self.build_func_call(func_idx, fname, explicit_args)?;
            lhs = e;
            lty = t;
        }
        Ok((lhs, lty))
    }

    fn parse_or(&mut self) -> Result<(Expr, Type), String> {
        let (mut lhs, mut lty) = self.parse_and()?;
        while self.peek().is_some_and(|t| t.is_word("or")) {
            self.next_tok();
            let (rhs, rty) = self.parse_and()?;
            if lty != Type::Bool || rty != Type::Bool {
                return Err(format!("line {}: 'or' requires Bool operands", self.line_no));
            }
            lhs = Expr::BinOp(BinOp::Or, Box::new(lhs), Box::new(rhs));
            lty = Type::Bool;
        }
        Ok((lhs, lty))
    }

    fn parse_and(&mut self) -> Result<(Expr, Type), String> {
        let (mut lhs, mut lty) = self.parse_not()?;
        while self.peek().is_some_and(|t| t.is_word("and")) {
            self.next_tok();
            let (rhs, rty) = self.parse_not()?;
            if lty != Type::Bool || rty != Type::Bool {
                return Err(format!("line {}: 'and' requires Bool operands", self.line_no));
            }
            lhs = Expr::BinOp(BinOp::And, Box::new(lhs), Box::new(rhs));
            lty = Type::Bool;
        }
        Ok((lhs, lty))
    }

    fn parse_not(&mut self) -> Result<(Expr, Type), String> {
        if self.peek().is_some_and(|t| t.is_word("not")) {
            self.next_tok();
            let (e, ty) = self.parse_not()?;
            if ty != Type::Bool {
                return Err(format!("line {}: 'not' requires a Bool operand", self.line_no));
            }
            return Ok((Expr::UnOp(UnOp::Not, Box::new(e)), Type::Bool));
        }
        self.parse_cmp()
    }

    fn parse_cmp(&mut self) -> Result<(Expr, Type), String> {
        let (lhs, lty) = self.parse_add()?;
        if let Some((comparison, width)) = comparison(&self.toks[self.pos..]) {
            self.pos += width;
            let op = BinOp::from(comparison);
            let (rhs, rty) = self.parse_add()?;
            if lty != rty {
                return Err(format!(
                    "line {}: comparison type mismatch: '{}' vs '{}'",
                    self.line_no,
                    self.ctx.type_name(lty),
                    self.ctx.type_name(rty)
                ));
            }
            if !matches!(op, BinOp::Eq | BinOp::Ne) && lty != Type::Int {
                return Err(format!(
                    "line {}: ordering comparison requires Int operands",
                    self.line_no
                ));
            }
            if lty.stores_callback(&self.ctx.types, &self.ctx.type_apps) {
                return Err(format!(
                    "line {}: cannot compare single-use callbacks. Compare their results instead",
                    self.line_no
                ));
            }
            return Ok((Expr::BinOp(op, Box::new(lhs), Box::new(rhs)), Type::Bool));
        }
        Ok((lhs, lty))
    }

    fn parse_add(&mut self) -> Result<(Expr, Type), String> {
        let (mut lhs, mut lty) = self.parse_mul()?;
        while matches!(self.peek(), Some(Tok::Plus | Tok::Minus)) {
            let op = if matches!(self.next_tok(), Some(Tok::Plus)) {
                BinOp::Add
            } else {
                BinOp::Sub
            };
            let (rhs, rty) = self.parse_mul()?;
            if lty != Type::Int || rty != Type::Int {
                return Err(format!(
                    "line {}: arithmetic requires Int operands",
                    self.line_no
                ));
            }
            lhs = Expr::BinOp(op, Box::new(lhs), Box::new(rhs));
            lty = Type::Int;
        }
        Ok((lhs, lty))
    }

    fn parse_mul(&mut self) -> Result<(Expr, Type), String> {
        let (mut lhs, mut lty) = self.parse_unary()?;
        while matches!(self.peek(), Some(Tok::Star | Tok::Slash | Tok::Percent)) {
            let op = match self.next_tok() {
                Some(Tok::Star) => BinOp::Mul,
                Some(Tok::Slash) => BinOp::Div,
                Some(Tok::Percent) => BinOp::Mod,
                _ => unreachable!(),
            };
            let (rhs, rty) = self.parse_unary()?;
            if lty != Type::Int || rty != Type::Int {
                return Err(format!(
                    "line {}: arithmetic requires Int operands",
                    self.line_no
                ));
            }
            lhs = Expr::BinOp(op, Box::new(lhs), Box::new(rhs));
            lty = Type::Int;
        }
        Ok((lhs, lty))
    }

    fn parse_unary(&mut self) -> Result<(Expr, Type), String> {
        if matches!(self.peek(), Some(Tok::Minus)) {
            self.next_tok();
            if let Some(&Tok::Int(n)) = self.peek() {
                self.next_tok();
                return Ok((Expr::Int(-n), Type::Int));
            }
            let (e, ty) = self.parse_unary()?;
            if ty != Type::Int {
                return Err(format!("line {}: unary '-' requires Int", self.line_no));
            }
            return Ok((Expr::UnOp(UnOp::Neg, Box::new(e)), Type::Int));
        }
        self.parse_primary()
    }

    fn parse_primary(&mut self) -> Result<(Expr, Type), String> {
        match self.next_tok() {
            Some(&Tok::Int(n)) => Ok((Expr::Int(n), Type::Int)),
            Some(Tok::Word(w)) if w == "true" => Ok((Expr::Bool(true), Type::Bool)),
            Some(Tok::Word(w)) if w == "false" => Ok((Expr::Bool(false), Type::Bool)),
            Some(Tok::LParen) => {
                let res = self.parse_expr()?;
                if !matches!(self.next_tok(), Some(Tok::RParen)) {
                    return Err(format!("line {}: expected closing ')'", self.line_no));
                }
                Ok(res)
            }
            Some(Tok::Word(w)) if w == "fork" => {
                let Some((expected_sig, ret_ty)) = self.fork_ctx else {
                    return Err(format!(
                        "line {}: 'fork(...)' is only valid inside the 'else'/'otherwise' branch of a 'bend'",
                        self.line_no
                    ));
                };
                let args = self.parse_call_args()?;
                if args.len() != expected_sig.len() {
                    return Err(format!(
                        "line {}: 'fork' expects {} argument(s), got {}",
                        self.line_no,
                        expected_sig.len(),
                        args.len()
                    ));
                }
                let mut exprs = Vec::with_capacity(args.len());
                for ((e, ty), &exp) in args.into_iter().zip(expected_sig) {
                    if ty != exp {
                        return Err(format!(
                            "line {}: 'fork' argument type mismatch: expected '{}', got '{}'",
                            self.line_no,
                            self.ctx.type_name(exp),
                            self.ctx.type_name(ty)
                        ));
                    }
                    exprs.push(e);
                }
                Ok((Expr::Fork { args: exprs }, ret_ty))
            }
            Some(Tok::Word(name)) => {
                // Scoped constructor: `Type.ctor` or `Type.ctor(args...)`
                if matches!(self.peek(), Some(Tok::Dot)) {
                    self.next_tok();
                    let Some(Tok::Word(cname)) = self.next_tok() else {
                        return Err(format!(
                            "line {}: expected constructor name after '{name}.'",
                            self.line_no
                        ));
                    };
                    let (data_idx, ctor_idx) =
                        self.ctx.resolve_scoped_ctor(name, cname, self.line_no)?;
                    let ctor_field_pats: Vec<Type> = self.ctx.types[data_idx].constructors[ctor_idx]
                        .fields
                        .iter()
                        .map(|(_, t)| *t)
                        .collect();
                    let args = if matches!(self.peek(), Some(Tok::LParen)) {
                        self.parse_call_args_generic(Some(&ctor_field_pats), HashMap::new())?
                    } else {
                        Vec::new()
                    };
                    return self.build_ctor_expr(data_idx, ctor_idx, args);
                }

                // Call syntax `name(args...)`
                if matches!(self.peek(), Some(Tok::LParen)) {
                    let exp_tys: Option<Vec<Type>> =
                        if let Some(&(Type::Fn(sig_idx) | Type::OnceFn(sig_idx))) = self.env.get(name) {
                            Some(self.ctx.fn_types[sig_idx].0.clone())
                        } else if let Some(opts) = self.ctx.ctors.get(name) {
                            if opts.len() == 1 {
                                let (d, c) = opts[0];
                                Some(
                                    self.ctx.types[d].constructors[c]
                                        .fields
                                        .iter()
                                        .map(|(_, t)| *t)
                                        .collect(),
                                )
                            } else {
                                self.ctx.func_names.get(name).map(|&fi| {
                                    self.ctx.functions[fi].params.iter().map(|(_, t)| *t).collect()
                                })
                            }
                        } else if let Some(&fi) = self.ctx.func_names.get(name) {
                            Some(
                                self.ctx.functions[fi]
                                    .params
                                    .iter()
                                    .map(|(_, t)| *t)
                                    .collect(),
                            )
                        } else {
                            None
                        };
                    let args = self.parse_call_args_generic(exp_tys.as_deref(), HashMap::new())?;
                    // First check higher-order local function variable `f(args...)`
                    if let Some(&(Type::Fn(sig_idx) | Type::OnceFn(sig_idx))) = self.env.get(name) {
                        let (exp_params, ret_ty) = self.ctx.fn_types[sig_idx].clone();
                        if args.len() != exp_params.len() {
                            return Err(format!(
                                "line {}: function variable '{name}' expects {} argument(s), got {}",
                                self.line_no,
                                exp_params.len(),
                                args.len()
                            ));
                        }
                        let mut exprs = Vec::with_capacity(args.len());
                        for ((e, ty), exp) in args.into_iter().zip(exp_params) {
                            if ty != exp {
                                return Err(format!(
                                    "line {}: call to '{name}' expects '{}', got '{}'",
                                    self.line_no,
                                    self.ctx.type_name(exp),
                                    self.ctx.type_name(ty)
                                ));
                            }
                            exprs.push(e);
                        }
                        return Ok((
                            Expr::Apply {
                                callee: Box::new(Expr::Var(name.clone())),
                                args: exprs,
                            },
                            ret_ty,
                        ));
                    }
                    if let Some(opts) = self.ctx.ctors.get(name) {
                        if opts.len() == 1 {
                            let (data_idx, ctor_idx) = opts[0];
                            return self.build_ctor_expr(data_idx, ctor_idx, args);
                        }
                        if !self.ctx.func_names.contains_key(name) {
                            let types: Vec<String> = opts
                                .iter()
                                .map(|(d, _)| self.ctx.types[*d].name.clone())
                                .collect();
                            return Err(format!(
                                "line {}: ambiguous constructor '{name}'; qualify as {}",
                                self.line_no,
                                types
                                    .iter()
                                    .map(|t| format!("{t}.{name}"))
                                    .collect::<Vec<_>>()
                                    .join(" or ")
                            ));
                        }
                    }
                    if let Some(&func_idx) = self.ctx.func_names.get(name) {
                        return self.build_func_call(func_idx, name, args);
                    }
                    return Err(format!(
                        "line {}: unknown function or constructor '{name}'",
                        self.line_no
                    ));
                }

                // Local variable
                if let Some(&ty) = self.env.get(name) {
                    return Ok((Expr::Var(name.clone()), ty));
                }
                // First-class reference to a top-level function passed as a value
                if let Some(&func_idx) = self.ctx.func_names.get(name) {
                    if self.ctx.functions[func_idx].template_count() > 0 {
                        return Err(format!("line {}: call template '{name}' with its inputs before passing the result", self.line_no));
                    }
                    if func_idx >= self.ctx.declaration_start {
                        return Err(format!(
                            "line {}: cannot pass '{name}' as a callback inside its own definition or mutual block. Use a direct call so Bean can check termination.",
                            self.line_no
                        ));
                    }
                    if self.ctx.functions[func_idx].is_io && !self.ctx.in_io_fn {
                        return Err(format!(
                            "line {}: cannot reference io function '{name}' outside an 'io fn'; pure functions and proofs must stay side-effect-free",
                            self.line_no
                        ));
                    }
                    let p_tys: Vec<Type> = self.ctx.functions[func_idx]
                        .params
                        .iter()
                        .map(|(_, t)| *t)
                        .collect();
                    let r_ty = self.ctx.functions[func_idx].ret_ty;
                    let sig_idx = self.ctx.intern_fn_type(p_tys, r_ty);
                    return Ok((Expr::FuncRef(func_idx), Type::Fn(sig_idx)));
                }
                // Zero-arg unqualified constructor
                if let Some(opts) = self.ctx.ctors.get(name) {
                    if opts.len() == 1 {
                        let (data_idx, ctor_idx) = opts[0];
                        return self.build_ctor_expr(data_idx, ctor_idx, Vec::new());
                    }
                    let types: Vec<String> = opts
                        .iter()
                        .map(|(d, _)| self.ctx.types[*d].name.clone())
                        .collect();
                    return Err(format!(
                        "line {}: ambiguous constructor '{name}'; qualify as {}",
                        self.line_no,
                        types
                            .iter()
                            .map(|t| format!("{t}.{name}"))
                            .collect::<Vec<_>>()
                            .join(" or ")
                    ));
                }
                Err(format!(
                    "line {}: unknown identifier '{name}'",
                    self.line_no
                ))
            }
            Some(other) => Err(format!(
                "line {}: unexpected token {:?} in expression",
                self.line_no, other
            )),
            None => Err(format!("line {}: expected expression", self.line_no)),
        }
    }

    fn build_func_call(
        &mut self,
        func_idx: usize,
        name: &str,
        args: Vec<(Expr, Type)>,
    ) -> Result<(Expr, Type), String> {
        if self.ctx.functions[func_idx].is_io && !self.ctx.in_io_fn {
            return Err(format!(
                "line {}: cannot call io function '{name}' outside an 'io fn'; pure functions and proofs must stay side-effect-free",
                self.line_no
            ));
        }
        let f_params = self.ctx.functions[func_idx].params.clone();
        let f_ret = self.ctx.functions[func_idx].ret_ty;
        let f_tparams = self.ctx.functions[func_idx].type_params.clone();
        if args.len() != f_params.len() {
            return Err(format!(
                "line {}: function '{name}' expects {} argument(s), got {}",
                self.line_no,
                f_params.len(),
                args.len()
            ));
        }
        templates::check_arguments(self, func_idx, &args)?;
        let mut subst: HashMap<usize, Type> = HashMap::new();
        let mut exprs = Vec::with_capacity(args.len());
        if f_tparams.is_empty() {
            for ((e, ty), (pname, exp)) in args.into_iter().zip(&f_params) {
                if ty != *exp {
                    return Err(format!(
                        "line {}: function '{name}' parameter '{pname}' expects '{}', got '{}'",
                        self.line_no,
                        self.ctx.type_name(*exp),
                        self.ctx.type_name(ty)
                    ));
                }
                exprs.push(e);
            }
            return Ok((Expr::Call { func_idx, type_args: Vec::new(), args: exprs }, f_ret));
        }
        for ((e, ty), (pname, exp)) in args.into_iter().zip(&f_params) {
            if !self.ctx.unify_type(*exp, ty, &mut subst) {
                let resolved_exp = self.ctx.subst_type(*exp, &subst);
                return Err(format!(
                    "line {}: function '{name}' parameter '{pname}' expects '{}', got '{}'",
                    self.line_no,
                    self.ctx.type_name(resolved_exp),
                    self.ctx.type_name(ty)
                ));
            }
            exprs.push(e);
        }
        if let Some(exp_ret) = self.expected {
            self.ctx.unify_type(f_ret, exp_ret, &mut subst);
        }
        // A later type declaration may reveal a single-use field.
        for &var in &f_tparams {
            if let Some(&actual) = subst.get(&var) {
                if !self.ctx.single_use_vars.contains(&var) {
                    self.ctx.reusable_args.push(ReusableArgument {
                        line: self.line_no,
                        function: func_idx,
                        parameter: var,
                        actual,
                    });
                }
            }
        }
        let ret_ty = self.ctx.subst_type(f_ret, &subst);
        let type_args: Vec<_> = f_tparams.iter().map(|&v| subst.get(&v).copied().unwrap_or(Type::TypeVar(v))).collect();
        calls::specialize(self.ctx, func_idx, &type_args)?;
        Ok((Expr::Call { func_idx, type_args, args: exprs }, ret_ty))
    }

    fn build_ctor_expr(
        &mut self,
        data_idx: usize,
        ctor_idx: usize,
        args: Vec<(Expr, Type)>,
    ) -> Result<(Expr, Type), String> {
        let tparams = self.ctx.types[data_idx].type_params.clone();
        let cname = self.ctx.types[data_idx].constructors[ctor_idx].name.clone();
        let fields = self.ctx.types[data_idx].constructors[ctor_idx].fields.clone();
        if args.len() != fields.len() {
            return Err(format!(
                "line {}: constructor '{}.{}' expects {} argument(s), got {}",
                self.line_no,
                self.ctx.types[data_idx].name,
                cname,
                fields.len(),
                args.len()
            ));
        }
        if tparams.is_empty() {
            let mut exprs = Vec::with_capacity(args.len());
            for ((e, ty), (fname, exp)) in args.into_iter().zip(&fields) {
                if ty != *exp {
                    return Err(format!(
                        "line {}: constructor '{cname}' field '{fname}' expects '{}', got '{}'",
                        self.line_no,
                        self.ctx.type_name(*exp),
                        self.ctx.type_name(ty)
                    ));
                }
                exprs.push(e);
            }
            return Ok((
                Expr::Ctor {
                    data_idx,
                    ctor_idx,
                    type_args: Vec::new(),
                    args: exprs,
                },
                Type::Data(data_idx),
            ));
        }

        let mut subst: HashMap<usize, Type> = HashMap::new();
        let mut exprs = Vec::with_capacity(args.len());
        for ((e, ty), (fname, exp)) in args.into_iter().zip(&fields) {
            if !self.ctx.unify_type(*exp, ty, &mut subst) {
                let resolved_exp = self.ctx.subst_type(*exp, &subst);
                return Err(format!(
                    "line {}: constructor '{cname}' field '{fname}' expects '{}', got '{}'",
                    self.line_no,
                    self.ctx.type_name(resolved_exp),
                    self.ctx.type_name(ty)
                ));
            }
            exprs.push(e);
        }
        // Fill any remaining unbound type parameters from `self.expected` (e.g. `nil`, `Option.none`)
        if let Some(exp_ty) = self.expected {
            if let Some((exp_d, exp_args)) = self.ctx.data_idx_of(exp_ty) {
                if exp_d == data_idx {
                    // In Result<Result<A, E>, E>, the value carried by ok
                    // can determine E even though ok has no error field.
                    let mut inferred = HashMap::new();
                    for (&tp, &expected) in tparams.iter().zip(&exp_args) {
                        if let Some(&known) = subst.get(&tp) {
                            if !self.ctx.unify_type(expected, known, &mut inferred) {
                                inferred.clear();
                                break;
                            }
                        }
                    }
                    for (&tp, &expected) in tparams.iter().zip(&exp_args) {
                        subst.entry(tp).or_insert_with(|| self.ctx.subst_type(expected, &inferred));
                    }
                }
            }
        }
        let mut type_args = Vec::with_capacity(tparams.len());
        for &tp in &tparams {
            let Some(&resolved) = subst.get(&tp) else {
                return Err(format!(
                    "line {}: cannot infer type parameter '{}' for constructor '{}.{}'",
                    self.line_no,
                    self.ctx.type_var_names[tp],
                    self.ctx.types[data_idx].name,
                    cname
                ));
            };
            type_args.push(resolved);
        }
        self.ctx.ctor_field_types(data_idx, ctor_idx, &type_args);
        let res_ty = self.ctx.intern_type_app(data_idx, type_args.clone());
        Ok((
            Expr::Ctor {
                data_idx,
                ctor_idx,
                type_args,
                args: exprs,
            },
            res_ty,
        ))
    }

    fn parse_call_args(&mut self) -> Result<Vec<(Expr, Type)>, String> {
        self.parse_call_args_generic(None, HashMap::new())
    }

    fn parse_call_args_generic(
        &mut self,
        expected: Option<&[Type]>,
        mut subst: HashMap<usize, Type>,
    ) -> Result<Vec<(Expr, Type)>, String> {
        if !matches!(self.next_tok(), Some(Tok::LParen)) {
            return Err(format!("line {}: expected '('", self.line_no));
        }
        if matches!(self.peek(), Some(Tok::RParen)) {
            self.next_tok();
            return Ok(Vec::new());
        }
        // Split argument token ranges at depth-0 commas so non-lambda arguments can be
        // typechecked first (unifying generic type parameters like `A` before checking
        // unannotated lambdas such as `tree_map(x => x * 2 + k, t)`).
        let mut ranges: Vec<(usize, usize)> = Vec::new();
        let mut arg_start = self.pos;
        let mut depth = 0usize;
        let close_pos;
        loop {
            match self.toks.get(self.pos) {
                Some(Tok::LParen) => {
                    depth += 1;
                    self.pos += 1;
                }
                Some(Tok::RParen) => {
                    if depth == 0 {
                        ranges.push((arg_start, self.pos));
                        close_pos = self.pos;
                        self.pos += 1;
                        break;
                    }
                    depth -= 1;
                    self.pos += 1;
                }
                Some(Tok::Comma) if depth == 0 => {
                    ranges.push((arg_start, self.pos));
                    self.pos += 1;
                    arg_start = self.pos;
                }
                Some(_) => {
                    self.pos += 1;
                }
                None => {
                    return Err(format!(
                        "line {}: expected ',' or ')' in argument list",
                        self.line_no
                    ));
                }
            }
        }
        let _ = close_pos;

        let is_lambda_slice = |slice: &[Tok]| -> bool {
            if matches!((slice.first(), slice.get(1)), (Some(Tok::Word(_)), Some(Tok::FatArrow))) {
                return true;
            }
            if matches!(slice.first(), Some(Tok::LParen)) {
                let mut d = 0usize;
                for (i, t) in slice.iter().enumerate() {
                    match t {
                        Tok::LParen => d += 1,
                        Tok::RParen => {
                            d -= 1;
                            if d == 0 {
                                return matches!(slice.get(i + 1), Some(Tok::FatArrow));
                            }
                        }
                        _ => {}
                    }
                }
            }
            false
        };

        let mut order: Vec<usize> = Vec::with_capacity(ranges.len());
        for (i, &(s, e)) in ranges.iter().enumerate() {
            if !is_lambda_slice(&self.toks[s..e]) {
                order.push(i);
            }
        }
        for (i, &(s, e)) in ranges.iter().enumerate() {
            if is_lambda_slice(&self.toks[s..e]) {
                order.push(i);
            }
        }

        let mut results: Vec<Option<(Expr, Type)>> = vec![None; ranges.len()];
        for idx in order {
            let (s, e) = ranges[idx];
            let slice = &self.toks[s..e];
            let raw_exp = expected.and_then(|ex| ex.get(idx).copied());
            let exp_ty = raw_exp.map(|t| self.ctx.subst_type(t, &subst));
            let mut sub = ExprParser {
                toks: slice,
                pos: 0,
                line_no: self.line_no,
                env: self.env,
                fork_ctx: self.fork_ctx,
                expected: exp_ty,
                ctx: self.ctx,
            };
            let (expr, ty) = sub.parse_expr_expected_inner(exp_ty)?;
            sub.expect_end()?;
            let ty = exp_ty.map_or(ty, |expected| ty.for_input(expected));
            if let Some(pat_ty) = raw_exp {
                self.ctx.unify_type(pat_ty, ty, &mut subst);
            }
            results[idx] = Some((expr, ty));
        }

        Ok(results.into_iter().map(|r| r.unwrap()).collect())
    }

    fn parse_expr_expected(&mut self, expected: Option<Type>) -> Result<(Expr, Type), String> {
        let prev_expected = self.expected;
        self.expected = expected;
        let res = self.parse_expr_expected_inner(expected);
        self.expected = prev_expected;
        res
    }

    fn parse_expr_expected_inner(&mut self, expected: Option<Type>) -> Result<(Expr, Type), String> {
        if let Some(Type::Fn(sig_idx) | Type::OnceFn(sig_idx)) = expected {
            let single_use = matches!(expected, Some(Type::OnceFn(_)));
            let callback = if single_use { Type::OnceFn } else { Type::Fn };
            // Check inline single-param lambda `x => <expr>`
            if let (Some(Tok::Word(p)), Some(Tok::FatArrow)) =
                (self.toks.get(self.pos), self.toks.get(self.pos + 1))
            {
                let (exp_params, ret_ty) = self.ctx.fn_types[sig_idx].clone();
                if exp_params.len() != 1 {
                    return Err(format!(
                        "line {}: lambda has 1 parameter, expected {}",
                        self.line_no,
                        exp_params.len()
                    ));
                }
                let pname = p.clone();
                self.pos += 2;
                let mut child_env = self.env.clone();
                child_env.insert(pname.clone(), exp_params[0]);
                let mut sub = ExprParser {
                    toks: self.toks,
                    pos: self.pos,
                    line_no: self.line_no,
                    env: &child_env,
                    fork_ctx: self.fork_ctx,
                    expected: if matches!(ret_ty, Type::TypeVar(_)) {
                        None
                    } else {
                        Some(ret_ty)
                    },
                    ctx: self.ctx,
                };
                let (body, bty) = sub.parse_expr()?;
                self.pos = sub.pos;
                let actual_ret = if matches!(ret_ty, Type::TypeVar(_)) {
                    bty
                } else {
                    if bty != ret_ty {
                        return Err(format!(
                            "line {}: lambda body returns '{}', expected '{}'",
                            self.line_no,
                            self.ctx.type_name(bty),
                            self.ctx.type_name(ret_ty)
                        ));
                    }
                    ret_ty
                };
                let fn_sig = self.ctx.intern_fn_type(vec![exp_params[0]], actual_ret);
                return Ok((
                    Expr::Lambda {
                        single_use,
                        params: vec![(pname, exp_params[0])],
                        ret_ty: actual_ret,
                        body: Box::new(body),
                    },
                    callback(fn_sig),
                ));
            }
            // Check parenthesized multi-param lambda `(x, y) => <expr>`
            if matches!(self.toks.get(self.pos), Some(Tok::LParen)) {
                let mut scan = self.pos + 1;
                let mut pnames = Vec::new();
                let mut ok = true;
                while scan < self.toks.len() {
                    match &self.toks[scan] {
                        Tok::RParen => {
                            scan += 1;
                            break;
                        }
                        Tok::Word(w) => {
                            pnames.push(w.clone());
                            scan += 1;
                            if matches!(self.toks.get(scan), Some(Tok::Comma)) {
                                scan += 1;
                            }
                        }
                        _ => {
                            ok = false;
                            break;
                        }
                    }
                }
                if ok && matches!(self.toks.get(scan), Some(Tok::FatArrow)) {
                    let (exp_params, ret_ty) = self.ctx.fn_types[sig_idx].clone();
                    if pnames.len() != exp_params.len() {
                        return Err(format!(
                            "line {}: lambda has {} parameter(s), expected {}",
                            self.line_no,
                            pnames.len(),
                            exp_params.len()
                        ));
                    }
                    self.pos = scan + 1;
                    let mut child_env = self.env.clone();
                    let mut typed_params = Vec::with_capacity(pnames.len());
                    for (pn, &pt) in pnames.into_iter().zip(&exp_params) {
                        child_env.insert(pn.clone(), pt);
                        typed_params.push((pn, pt));
                    }
                    let mut sub = ExprParser {
                        toks: self.toks,
                        pos: self.pos,
                        line_no: self.line_no,
                        env: &child_env,
                        fork_ctx: self.fork_ctx,
                        expected: if matches!(ret_ty, Type::TypeVar(_)) {
                            None
                        } else {
                            Some(ret_ty)
                        },
                        ctx: self.ctx,
                    };
                    let (body, bty) = sub.parse_expr()?;
                    self.pos = sub.pos;
                    let actual_ret = if matches!(ret_ty, Type::TypeVar(_)) {
                        bty
                    } else {
                        if bty != ret_ty {
                            return Err(format!(
                                "line {}: lambda body returns '{}', expected '{}'",
                                self.line_no,
                                self.ctx.type_name(bty),
                                self.ctx.type_name(ret_ty)
                            ));
                        }
                        ret_ty
                    };
                    let fn_sig = self.ctx.intern_fn_type(exp_params, actual_ret);
                    return Ok((
                        Expr::Lambda {
                            single_use,
                            params: typed_params,
                            ret_ty: actual_ret,
                            body: Box::new(body),
                        },
                        callback(fn_sig),
                    ));
                }
            }
        }
        self.parse_expr()
    }
}

fn expr_calls_func(expr: &Expr, func_idx: usize) -> bool {
    match expr {
        Expr::Int(_) | Expr::Bool(_) | Expr::Var(_) | Expr::FuncRef(_) => false,
        Expr::Apply { callee, args } => {
            expr_calls_func(callee, func_idx) || args.iter().any(|a| expr_calls_func(a, func_idx))
        }
        Expr::Lambda { body, .. } => expr_calls_func(body, func_idx),
        Expr::Ctor { args, .. } | Expr::Fork { args } => {
            args.iter().any(|a| expr_calls_func(a, func_idx))
        }
        Expr::Call { func_idx: f, args, .. } => {
            *f == func_idx || args.iter().any(|a| expr_calls_func(a, func_idx))
        }
        Expr::BinOp(_, a, b) => expr_calls_func(a, func_idx) || expr_calls_func(b, func_idx),
        Expr::UnOp(_, a) => expr_calls_func(a, func_idx),
        Expr::If {
            cond,
            then_br,
            else_br,
        } => {
            expr_calls_func(cond, func_idx)
                || expr_calls_func(then_br, func_idx)
                || expr_calls_func(else_br, func_idx)
        }
        Expr::Let { value, body, .. } => {
            expr_calls_func(value, func_idx) || expr_calls_func(body, func_idx)
        }
        Expr::ParLet {
            val1, val2, body, ..
        } => {
            expr_calls_func(val1, func_idx)
                || expr_calls_func(val2, func_idx)
                || expr_calls_func(body, func_idx)
        }
        Expr::Print { value, body, .. } => {
            value.as_ref().is_some_and(|v| expr_calls_func(v, func_idx))
                || expr_calls_func(body, func_idx)
        }
        Expr::Match {
            scrutinee, arms, ..
        } => {
            expr_calls_func(scrutinee, func_idx)
                || arms.iter().any(|arm| expr_calls_func(&arm.body, func_idx))
        }
    }
}

fn check_structural_termination(
    fname: &str,
    func_idx: usize,
    params: &[(String, Type)],
    body: &Expr,
    line_no: usize,
    ctx: &BuildCtx,
) -> Result<bool, String> {
    if !expr_calls_func(body, func_idx) {
        return Ok(false);
    }

    for (p_idx, (pname, pty)) in params.iter().enumerate() {
        let Some((data_idx, _)) = ctx.data_idx_of(*pty) else {
            continue;
        };
        let mut smaller = HashSet::new();
        if all_calls_decrease_param(body, func_idx, p_idx, pname, data_idx, &mut smaller) {
            return Ok(true);
        }
    }

    Err(format!(
        "line {line_no}: function '{fname}' failed structural termination check; every recursive call must pass a strictly smaller pattern-matched subterm of an inductive parameter (or provide 'decreases <int_expr>')"
    ))
}

/// Coq/Lean well-founded recursion checker: proves via QF_LIA SMT that at every recursive call
/// under its enclosing branch conditions, `measure(params) >= 0` and `measure(call_args) < measure(params)`.
fn check_well_founded_termination(
    fname: &str,
    func_idx: usize,
    params: &[(String, Type)],
    measure: &Expr,
    body: &Expr,
    line_no: usize,
    ctx: &BuildCtx,
) -> Result<bool, String> {
    if !expr_calls_func(body, func_idx) {
        return Ok(false);
    }
    let dummy_prog = Program {
        name: String::new(),
        types: ctx.types.clone(),
        refinements: ctx.refinements.clone(),
        type_var_names: ctx.type_var_names.clone(),
        single_use_vars: ctx.single_use_vars.clone(),
        type_apps: ctx.type_apps.clone(),
        fn_types: ctx.fn_types.clone(),
        functions: ctx.functions.clone(),
        theorems: Vec::new(),
    };
    verify_wf_calls(body, fname, func_idx, params, measure, &mut Vec::new(), line_no, &dummy_prog)?;
    Ok(true)
}

// Replay guards and bindings in source order. A later binding must not
// change either an earlier guard or the original termination measure.
enum ScopeStep<'a> {
    Guard(&'a Expr, bool),
    Let(&'a str, &'a Expr),
    Parallel(&'a str, &'a Expr, &'a str, &'a Expr),
    Unknown(&'a str),
}

#[allow(clippy::too_many_arguments)]
fn verify_wf_calls<'a>(
    expr: &'a Expr,
    fname: &str,
    func_idx: usize,
    params: &[(String, Type)],
    measure: &Expr,
    scope: &mut Vec<ScopeStep<'a>>,
    line_no: usize,
    prog: &Program,
) -> Result<(), String> {
    let check = |child, scope: &mut Vec<ScopeStep<'a>>| {
        verify_wf_calls(child, fname, func_idx, params, measure, scope, line_no, prog)
    };
    let depth = scope.len();
    match expr {
        Expr::Int(_) | Expr::Bool(_) | Expr::Var(_) | Expr::FuncRef(_) => {}
        Expr::Apply { callee, args } => {
            check(callee, scope)?;
            for arg in args {
                check(arg, scope)?;
            }
        }
        Expr::Lambda { params, body, .. } => {
            scope.extend(params.iter().map(|(name, _)| ScopeStep::Unknown(name)));
            check(body, scope)?;
        }
        Expr::Ctor { args, .. } | Expr::Fork { args } => {
            for arg in args {
                check(arg, scope)?;
            }
        }
        Expr::BinOp(_, a, b) => {
            check(a, scope)?;
            check(b, scope)?;
        }
        Expr::UnOp(_, a) => check(a, scope)?,
        Expr::If { cond, then_br, else_br } => {
            check(cond, scope)?;
            for (branch, expected) in [(then_br, true), (else_br, false)] {
                scope.push(ScopeStep::Guard(cond, expected));
                check(branch, scope)?;
                scope.pop();
            }
        }
        Expr::Let { name, value, body, .. } => {
            check(value, scope)?;
            scope.push(ScopeStep::Let(name, value));
            check(body, scope)?;
        }
        Expr::ParLet { name1, val1, name2, val2, body, .. } => {
            check(val1, scope)?;
            check(val2, scope)?;
            scope.push(ScopeStep::Parallel(name1, val1, name2, val2));
            check(body, scope)?;
        }
        Expr::Print { value, body, .. } => {
            if let Some(v) = value {
                check(v, scope)?;
            }
            check(body, scope)?;
        }
        Expr::Match { scrutinee, arms, .. } => {
            check(scrutinee, scope)?;
            for arm in arms {
                if let Pattern::Ctor { bindings, .. } = &arm.pattern {
                    scope.extend(bindings.iter().map(|name| ScopeStep::Unknown(name)));
                }
                check(&arm.body, scope)?;
                scope.truncate(depth);
            }
        }
        Expr::Call { func_idx: f, args, .. } => {
            for arg in args {
                check(arg, scope)?;
            }
            if *f != func_idx {
                return Ok(());
            }
            use super::egraph::{EGraph, ENode};
            let mut eg = EGraph::new();
            let mut env = HashMap::new();
            for (name, _) in params {
                env.insert(name.clone(), eg.add(ENode::Var(format!("$p_{name}"))));
            }
            let unsupported = || format!(
                "line {line_no}: cannot verify 'decreases' for '{fname}' with this expression"
            );
            let cur_m = eg.add_expr(measure, &env, prog).ok_or_else(unsupported)?;
            let mut assumptions = Vec::new();
            for (i, step) in scope.iter().enumerate() {
                match *step {
                    ScopeStep::Guard(cond, expected) => {
                        collect_wf_assumptions(&mut eg, cond, expected, &env, prog, &mut assumptions);
                    }
                    ScopeStep::Let(name, value) => {
                        let id = eg.add_expr(value, &env, prog).ok_or_else(unsupported)?;
                        env.insert(name.to_owned(), id);
                    }
                    ScopeStep::Parallel(a, left, b, right) => {
                        let first = eg.add_expr(left, &env, prog).ok_or_else(unsupported)?;
                        let second = eg.add_expr(right, &env, prog).ok_or_else(unsupported)?;
                        env.insert(a.to_owned(), first);
                        env.insert(b.to_owned(), second);
                    }
                    ScopeStep::Unknown(name) => {
                        env.insert(name.to_owned(), eg.add(ENode::Var(format!("$local_{i}"))));
                    }
                }
            }
            let mut next_env = HashMap::new();
            for ((name, _), arg) in params.iter().zip(args) {
                let id = eg.add_expr(arg, &env, prog).ok_or_else(unsupported)?;
                next_env.insert(name.clone(), id);
            }
            let next_m = eg.add_expr(measure, &next_env, prog).ok_or_else(unsupported)?;
            let zero_id = eg.add(super::egraph::ENode::Int(0));
            if !eg.proves_goal(cur_m, GoalOp::Ge, zero_id, &assumptions) {
                return Err(format!(
                    "line {line_no}: well-founded termination check failed for '{fname}': cannot prove 'decreases' measure >= 0 at recursive call"
                ));
            }
            if !eg.proves_goal(next_m, GoalOp::Lt, cur_m, &assumptions) {
                return Err(format!(
                    "line {line_no}: well-founded termination check failed for '{fname}': cannot prove 'decreases' measure strictly decreases at recursive call"
                ));
            }
        }
    }
    scope.truncate(depth);
    Ok(())
}

fn collect_wf_assumptions(
    eg: &mut super::egraph::EGraph,
    expr: &Expr,
    expected: bool,
    env: &HashMap<String, super::egraph::Id>,
    prog: &Program,
    out: &mut Vec<(super::egraph::Id, GoalOp, super::egraph::Id)>,
) {
    match (expr, expected) {
        (Expr::UnOp(UnOp::Not, inner), b) => {
            collect_wf_assumptions(eg, inner, !b, env, prog, out);
        }
        (Expr::BinOp(BinOp::And, a, b), true) => {
            collect_wf_assumptions(eg, a, true, env, prog, out);
            collect_wf_assumptions(eg, b, true, env, prog, out);
        }
        (Expr::BinOp(BinOp::Or, a, b), false) => {
            collect_wf_assumptions(eg, a, false, env, prog, out);
            collect_wf_assumptions(eg, b, false, env, prog, out);
        }
        (Expr::BinOp(op, a, b), exp) => {
            let gop = match (op, exp) {
                (BinOp::Eq, true) | (BinOp::Ne, false) => Some(GoalOp::Eq),
                (BinOp::Ne, true) | (BinOp::Eq, false) => Some(GoalOp::Ne),
                (BinOp::Lt, true) | (BinOp::Ge, false) => Some(GoalOp::Lt),
                (BinOp::Le, true) | (BinOp::Gt, false) => Some(GoalOp::Le),
                (BinOp::Gt, true) | (BinOp::Le, false) => Some(GoalOp::Gt),
                (BinOp::Ge, true) | (BinOp::Lt, false) => Some(GoalOp::Ge),
                _ => None,
            };
            if let Some(gop) = gop {
                if let (Some(la), Some(rb)) = (eg.add_expr(a, env, prog), eg.add_expr(b, env, prog))
                {
                    if gop == GoalOp::Eq {
                        eg.union(la, rb);
                        eg.rebuild();
                    }
                    out.push((la, gop, rb));
                }
            }
        }
        _ => {}
    }
}

/// Parses `print "hello"`, `print "total:", expr`, or `print expr`.
fn parse_print_args(
    text: &str,
    line_no: usize,
    env: &HashMap<String, Type>,
    fork_ctx: Option<(&[Type], Type)>,
    ctx: &mut BuildCtx,
) -> Result<(Option<String>, Option<Expr>), String> {
    if text.is_empty() {
        return Err(format!("line {line_no}: expected message or expression after 'print'"));
    }
    if let Some(after_open) = text.strip_prefix('"') {
        let mut msg = String::new();
        let mut chars = after_open.char_indices();
        let mut end_idx = None;
        while let Some((idx, ch)) = chars.next() {
            match ch {
                '\\' => {
                    if let Some((_, esc)) = chars.next() {
                        match esc {
                            'n' => msg.push('\n'),
                            't' => msg.push('\t'),
                            '"' => msg.push('"'),
                            '\\' => msg.push('\\'),
                            other => msg.push(other),
                        }
                    } else {
                        return Err(format!("line {line_no}: unterminated escape in string literal"));
                    }
                }
                '"' => {
                    end_idx = Some(idx);
                    break;
                }
                other => msg.push(other),
            }
        }
        let Some(end_pos) = end_idx else {
            return Err(format!("line {line_no}: unterminated string literal in 'print'"));
        };
        let trailing = after_open[end_pos + 1..].trim();
        if trailing.is_empty() {
            return Ok((Some(msg), None));
        }
        let Some(expr_str) = trailing.strip_prefix(',') else {
            return Err(format!(
                "line {line_no}: expected ',' before value expression in 'print \"msg\", <expr>'"
            ));
        };
        let (val_expr, _) = parse_expr_str(expr_str.trim(), line_no, env, fork_ctx, ctx)?;
        return Ok((Some(msg), Some(val_expr)));
    }
    let (val_expr, _) = parse_expr_str(text, line_no, env, fork_ctx, ctx)?;
    Ok((None, Some(val_expr)))
}

fn check_mutual_structural_termination(
    group_indices: &[usize],
    line_no: usize,
    ctx: &BuildCtx,
) -> Result<HashMap<usize, usize>, String> {
    // Collect every inductive data_idx that appears in at least one parameter of EVERY member
    let mut candidate_types: Vec<usize> = Vec::new();
    for (_, pty) in &ctx.functions[group_indices[0]].params {
        if let Some((d, _)) = ctx.data_idx_of(*pty) {
            if !candidate_types.contains(&d)
                && group_indices.iter().all(|&fi| {
                    ctx.functions[fi]
                        .params
                        .iter()
                        .any(|(_, t)| ctx.data_idx_of(*t).is_some_and(|(td, _)| td == d))
                })
            {
                candidate_types.push(d);
            }
        }
    }

    for data_idx in candidate_types {
        let per_fn_candidates: Vec<Vec<usize>> = group_indices
            .iter()
            .map(|&fi| {
                ctx.functions[fi]
                    .params
                    .iter()
                    .enumerate()
                    .filter_map(|(pi, (_, t))| {
                        ctx.data_idx_of(*t)
                            .and_then(|(td, _)| (td == data_idx).then_some(pi))
                    })
                    .collect()
            })
            .collect();
        let mut chosen: HashMap<usize, usize> = HashMap::new();
        if search_mutual_param_assignment(0, group_indices, &per_fn_candidates, data_idx, &mut chosen, ctx) {
            return Ok(chosen);
        }
    }

    let names: Vec<&str> = group_indices
        .iter()
        .map(|&fi| ctx.functions[fi].name.as_str())
        .collect();
    Err(format!(
        "line {line_no}: mutual block ({}) failed structural termination check; every mutually recursive call must pass a strictly smaller pattern-matched subterm of a shared inductive parameter",
        names.join(", ")
    ))
}

fn search_mutual_param_assignment(
    idx: usize,
    group_indices: &[usize],
    per_fn_candidates: &[Vec<usize>],
    data_idx: usize,
    chosen: &mut HashMap<usize, usize>,
    ctx: &BuildCtx,
) -> bool {
    if idx == group_indices.len() {
        return group_indices.iter().all(|&fi| {
            let p_idx = chosen[&fi];
            let pname = &ctx.functions[fi].params[p_idx].0;
            if let FuncBody::Expr(ref body) = ctx.functions[fi].body {
                let mut smaller = HashSet::new();
                all_calls_decrease_targets(body, chosen, Some(pname), data_idx, &mut smaller)
            } else {
                false
            }
        });
    }
    let fi = group_indices[idx];
    for &pi in &per_fn_candidates[idx] {
        chosen.insert(fi, pi);
        if search_mutual_param_assignment(idx + 1, group_indices, per_fn_candidates, data_idx, chosen, ctx) {
            return true;
        }
    }
    chosen.remove(&fi);
    false
}

fn all_calls_decrease_param(
    expr: &Expr,
    func_idx: usize,
    p_idx: usize,
    root_name: &str,
    data_idx: usize,
    smaller: &mut HashSet<String>,
) -> bool {
    let mut targets = HashMap::new();
    targets.insert(func_idx, p_idx);
    all_calls_decrease_targets(expr, &targets, Some(root_name), data_idx, smaller)
}

fn all_calls_decrease_targets(
    expr: &Expr,
    targets: &HashMap<usize, usize>,
    root_name: Option<&str>,
    data_idx: usize,
    smaller: &mut HashSet<String>,
) -> bool {
    match expr {
        Expr::Int(_) | Expr::Bool(_) | Expr::Var(_) | Expr::FuncRef(_) => true,
        Expr::Apply { callee, args } => {
            all_calls_decrease_targets(callee, targets, root_name, data_idx, smaller)
                && args
                    .iter()
                    .all(|a| all_calls_decrease_targets(a, targets, root_name, data_idx, smaller))
        }
        Expr::Lambda { params, body, .. } => {
            let mut inner = smaller.clone();
            for (name, _) in params {
                inner.remove(name);
            }
            let root = root_name.filter(|r| !params.iter().any(|(n, _)| n == r));
            all_calls_decrease_targets(body, targets, root, data_idx, &mut inner)
        }
        Expr::Ctor { args, .. } | Expr::Fork { args } => args
            .iter()
            .all(|a| all_calls_decrease_targets(a, targets, root_name, data_idx, smaller)),
        Expr::Call { func_idx: f, args, .. } => {
            let args_ok = args.iter().all(|a| {
                all_calls_decrease_targets(a, targets, root_name, data_idx, smaller)
            });
            if !args_ok {
                return false;
            }
            if let Some(&target_p_idx) = targets.get(f) {
                matches!(&args[target_p_idx], Expr::Var(v) if smaller.contains(v))
            } else {
                true
            }
        }
        Expr::BinOp(_, a, b) => {
            all_calls_decrease_targets(a, targets, root_name, data_idx, smaller)
                && all_calls_decrease_targets(b, targets, root_name, data_idx, smaller)
        }
        Expr::UnOp(_, a) => {
            all_calls_decrease_targets(a, targets, root_name, data_idx, smaller)
        }
        Expr::If {
            cond,
            then_br,
            else_br,
        } => {
            all_calls_decrease_targets(cond, targets, root_name, data_idx, smaller)
                && all_calls_decrease_targets(then_br, targets, root_name, data_idx, smaller)
                && all_calls_decrease_targets(else_br, targets, root_name, data_idx, smaller)
        }
        Expr::Let { name, value, body, .. } => {
            if !all_calls_decrease_targets(value, targets, root_name, data_idx, smaller) {
                return false;
            }
            let mut inner = smaller.clone();
            if matches!(value.as_ref(), Expr::Var(v) if smaller.contains(v)) {
                inner.insert(name.clone());
            } else {
                inner.remove(name);
            }
            let root = root_name.filter(|r| name != r);
            all_calls_decrease_targets(body, targets, root, data_idx, &mut inner)
        }
        Expr::ParLet {
            name1,
            val1,
            name2,
            val2,
            body,
            ..
        } => {
            if !all_calls_decrease_targets(val1, targets, root_name, data_idx, smaller)
                || !all_calls_decrease_targets(val2, targets, root_name, data_idx, smaller)
            {
                return false;
            }
            let mut inner = smaller.clone();
            if matches!(val1.as_ref(), Expr::Var(v) if smaller.contains(v)) {
                inner.insert(name1.clone());
            } else {
                inner.remove(name1);
            }
            if matches!(val2.as_ref(), Expr::Var(v) if smaller.contains(v)) {
                inner.insert(name2.clone());
            } else {
                inner.remove(name2);
            }
            let root = root_name.filter(|r| name1 != r && name2 != r);
            all_calls_decrease_targets(body, targets, root, data_idx, &mut inner)
        }
        Expr::Print { value, body, .. } => {
            value
                .as_ref()
                .is_none_or(|v| all_calls_decrease_targets(v, targets, root_name, data_idx, smaller))
                && all_calls_decrease_targets(body, targets, root_name, data_idx, smaller)
        }
        Expr::Match {
            scrutinee,
            data_idx: match_data,
            arms,
            ..
        } => {
            if !all_calls_decrease_targets(scrutinee, targets, root_name, data_idx, smaller) {
                return false;
            }
            let matching_target = *match_data == data_idx
                && matches!(scrutinee.as_ref(), Expr::Var(v) if Some(v.as_str()) == root_name || smaller.contains(v));

            for arm in arms {
                let mut inner = smaller.clone();
                let mut root = root_name;
                if let Pattern::Ctor { bindings, .. } = &arm.pattern {
                    for b in bindings {
                        if b == "_" {
                            continue;
                        }
                        root = root.filter(|r| b != r);
                        if matching_target {
                            inner.insert(b.clone());
                        } else {
                            inner.remove(b);
                        }
                    }
                }
                if !all_calls_decrease_targets(
                    &arm.body, targets, root, data_idx, &mut inner,
                ) {
                    return false;
                }
            }
            true
        }
    }
}

/// Static affine resource checker: guarantees every `unique enum` / `single-use enum` value
/// (and any generic container holding one) is consumed at most once along every execution path.
fn check_affine_func_body(
    function: &FuncDecl,
    line_no: usize,
    ctx: &BuildCtx,
) -> Result<(), String> {
    let FuncDecl { name: fname, params, preconditions, body, ret_ty, .. } = function;
    let mut unique_vars = HashSet::new();
    for (pname, pty) in params {
        if ctx.is_type_unique(*pty) {
            unique_vars.insert(pname.clone());
        }
    }
    for condition in preconditions {
        let consumed = check_affine_expr(&condition.predicate, &unique_vars, fname, line_no, ctx)?;
        if let Some(name) = consumed.iter().min() {
            return Err(format!(
                "line {line_no}: checking '{}' would consume single-use input '{name}' before '{fname}' runs",
                condition.description
            ));
        }
    }
    match body {
        FuncBody::Expr(e) => {
            check_affine_expr(e, &unique_vars, fname, line_no, ctx)?;
        }
        FuncBody::Fold {
            scrutinee,
            data_idx,
            arms,
        } => {
            let mut forwarded = unique_vars.clone();
            forwarded.remove(&params[*scrutinee].0);
            let scrut_targs = ctx
                .data_idx_of(params[*scrutinee].1)
                .map(|(_, a)| a)
                .unwrap_or_default();
            let d_tparams = &ctx.types[*data_idx].type_params;
            for arm in arms {
                // Every child receives the other parameters before this arm runs.
                let children = arm.is_recursive_field.iter().filter(|&&r| r).count();
                if children > 1 {
                    if let Some(value) = forwarded.iter().min() {
                        return Err(format!(
                            "line {line_no}: '{fname}' would pass single-use value '{value}' to {children} children"
                        ));
                    }
                }
                let mut arm_u = unique_vars.clone();
                let ctor = &ctx.types[*data_idx].constructors[arm.ctor_idx];
                for ((b, &is_rec), (_, fty)) in arm
                    .bindings
                    .iter()
                    .zip(&arm.is_recursive_field)
                    .zip(&ctor.fields)
                {
                    if b == "_" {
                        continue;
                    }
                    let single_use = if is_rec {
                        ctx.is_type_unique(*ret_ty)
                    } else {
                        is_field_unique(*fty, d_tparams, &scrut_targs, ctx)
                    };
                    if single_use {
                        arm_u.insert(b.clone());
                    } else {
                        arm_u.remove(b);
                    }
                }
                let mut used = check_affine_expr(&arm.body, &arm_u, fname, line_no, ctx)?;
                for binding in &arm.bindings {
                    used.remove(binding);
                }
                // Matching consumed the input. Recursion also consumed any
                // single-use parameters forwarded to the child.
                if children == 0 {
                    used.retain(|v| v == &params[*scrutinee].0);
                }
                check_disjoint(&used, &unique_vars, fname, line_no)?;
            }
        }
        FuncBody::Bend { cond, base, step, state_params } => {
            for (i, (name, _)) in params.iter().enumerate() {
                if unique_vars.contains(name) && !state_params.contains(&i) {
                    return Err(format!(
                        "line {line_no}: include single-use value '{name}' in the bend state of '{fname}' so each fork passes it explicitly"
                    ));
                }
            }
            let c_used = check_affine_expr(cond, &unique_vars, fname, line_no, ctx)?;
            let b_used = check_affine_expr(base, &unique_vars, fname, line_no, ctx)?;
            let s_used = check_affine_expr(step, &unique_vars, fname, line_no, ctx)?;
            check_disjoint(&c_used, &b_used, fname, line_no)?;
            check_disjoint(&c_used, &s_used, fname, line_no)?;
        }
    }
    Ok(())
}

fn is_field_unique(
    fty: Type,
    data_tparams: &[usize],
    scrut_targs: &[Type],
    ctx: &BuildCtx,
) -> bool {
    match fty {
        Type::TypeVar(v) => data_tparams
            .iter()
            .position(|&p| p == v)
            .and_then(|pos| scrut_targs.get(pos))
            .is_some_and(|&t| ctx.is_type_unique(t)),
        other => ctx.is_type_unique(other),
    }
}

fn check_disjoint(
    a: &HashSet<String>,
    b: &HashSet<String>,
    fname: &str,
    line_no: usize,
) -> Result<(), String> {
    for v in a {
        if b.contains(v) {
            return Err(format!(
                "line {line_no}: single-use value '{v}' in function '{fname}' was already consumed; unique resources can only be used once"
            ));
        }
    }
    Ok(())
}

fn check_affine_expr(
    expr: &Expr,
    unique_vars: &HashSet<String>,
    fname: &str,
    line_no: usize,
    ctx: &BuildCtx,
) -> Result<HashSet<String>, String> {
    match expr {
        Expr::Int(_) | Expr::Bool(_) | Expr::FuncRef(_) => Ok(HashSet::new()),
        Expr::Var(v) => {
            let mut used = HashSet::new();
            if unique_vars.contains(v) {
                used.insert(v.clone());
            }
            Ok(used)
        }
        Expr::UnOp(_, a) => check_affine_expr(a, unique_vars, fname, line_no, ctx),
        Expr::BinOp(_, a, b) => {
            let mut ua = check_affine_expr(a, unique_vars, fname, line_no, ctx)?;
            let ub = check_affine_expr(b, unique_vars, fname, line_no, ctx)?;
            check_disjoint(&ua, &ub, fname, line_no)?;
            ua.extend(ub);
            Ok(ua)
        }
        Expr::Ctor { args, .. } | Expr::Call { args, .. } | Expr::Fork { args } => {
            let mut used = HashSet::new();
            for a in args {
                let ua = check_affine_expr(a, unique_vars, fname, line_no, ctx)?;
                check_disjoint(&used, &ua, fname, line_no)?;
                used.extend(ua);
            }
            Ok(used)
        }
        Expr::Apply { callee, args } => {
            let mut used = check_affine_expr(callee, unique_vars, fname, line_no, ctx)?;
            for a in args {
                let ua = check_affine_expr(a, unique_vars, fname, line_no, ctx)?;
                check_disjoint(&used, &ua, fname, line_no)?;
                used.extend(ua);
            }
            Ok(used)
        }
        Expr::Lambda { single_use, params, body, .. } => {
            let mut inner = unique_vars.clone();
            let param_names: HashSet<String> = params.iter().map(|(n, _)| n.clone()).collect();
            for (pn, pt) in params {
                if ctx.is_type_unique(*pt) {
                    inner.insert(pn.clone());
                } else {
                    inner.remove(pn);
                }
            }
            let mut captured = check_affine_expr(body, &inner, fname, line_no, ctx)?;
            captured.retain(|v| !param_names.contains(v));
            if !single_use {
                if let Some(v) = captured.iter().min() {
                    return Err(format!(
                        "line {line_no}: closure in function '{fname}' cannot capture single-use value '{v}' because closures may be called multiple times"
                    ));
                }
            }
            Ok(captured)
        }
        Expr::If {
            cond,
            then_br,
            else_br,
        } => {
            let mut used = check_affine_expr(cond, unique_vars, fname, line_no, ctx)?;
            let ut = check_affine_expr(then_br, unique_vars, fname, line_no, ctx)?;
            let ue = check_affine_expr(else_br, unique_vars, fname, line_no, ctx)?;
            check_disjoint(&used, &ut, fname, line_no)?;
            check_disjoint(&used, &ue, fname, line_no)?;
            used.extend(ut);
            used.extend(ue);
            Ok(used)
        }
        Expr::Let { ty, name, value, body } => {
            let mut used = check_affine_expr(value, unique_vars, fname, line_no, ctx)?;
            let mut inner = unique_vars.clone();
            if ctx.is_type_unique(*ty) {
                inner.insert(name.clone());
            } else {
                inner.remove(name);
            }
            let mut ub = check_affine_expr(body, &inner, fname, line_no, ctx)?;
            ub.remove(name);
            check_disjoint(&used, &ub, fname, line_no)?;
            used.extend(ub);
            Ok(used)
        }
        Expr::ParLet {
            types,
            name1,
            val1,
            name2,
            val2,
            body,
        } => {
            let mut used = check_affine_expr(val1, unique_vars, fname, line_no, ctx)?;
            let u2 = check_affine_expr(val2, unique_vars, fname, line_no, ctx)?;
            check_disjoint(&used, &u2, fname, line_no)?;
            used.extend(u2);
            let mut inner = unique_vars.clone();
            if ctx.is_type_unique(types.0) {
                inner.insert(name1.clone());
            } else {
                inner.remove(name1);
            }
            if ctx.is_type_unique(types.1) {
                inner.insert(name2.clone());
            } else {
                inner.remove(name2);
            }
            let mut ub = check_affine_expr(body, &inner, fname, line_no, ctx)?;
            ub.remove(name1);
            ub.remove(name2);
            check_disjoint(&used, &ub, fname, line_no)?;
            used.extend(ub);
            Ok(used)
        }
        Expr::Print { value, body, .. } => {
            let mut used = if let Some(v) = value {
                check_affine_expr(v, unique_vars, fname, line_no, ctx)?
            } else {
                HashSet::new()
            };
            let ub = check_affine_expr(body, unique_vars, fname, line_no, ctx)?;
            check_disjoint(&used, &ub, fname, line_no)?;
            used.extend(ub);
            Ok(used)
        }
        Expr::Match {
            scrutinee,
            data_idx,
            scrut_type_args,
            arms,
        } => {
            let mut used = check_affine_expr(scrutinee, unique_vars, fname, line_no, ctx)?;
            let d_tparams = &ctx.types[*data_idx].type_params;
            let mut arms_union = HashSet::new();
            for arm in arms {
                let mut inner = unique_vars.clone();
                let mut local_bindings = Vec::new();
                if let Pattern::Ctor {
                    ctor_idx, bindings, ..
                } = &arm.pattern
                {
                    let ctor = &ctx.types[*data_idx].constructors[*ctor_idx];
                    for (b, (_, fty)) in bindings.iter().zip(&ctor.fields) {
                        if b == "_" {
                            continue;
                        }
                        local_bindings.push(b.clone());
                        if is_field_unique(*fty, d_tparams, scrut_type_args, ctx) {
                            inner.insert(b.clone());
                        } else {
                            inner.remove(b);
                        }
                    }
                }
                let mut ua = check_affine_expr(&arm.body, &inner, fname, line_no, ctx)?;
                for b in &local_bindings {
                    ua.remove(b);
                }
                check_disjoint(&used, &ua, fname, line_no)?;
                arms_union.extend(ua);
            }
            used.extend(arms_union);
            Ok(used)
        }
    }
}
