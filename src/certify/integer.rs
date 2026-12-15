//! Re-prove program contracts from the typed AST. Each checker reconstructs
//! the proofs, so no successful Bean solver verdict is imported as an axiom.
use super::{identifier, Certificate};
use crate::lean::{ast::*, kernel::ProofTerm};

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Backend {
    Lean,
    Rocq,
}

impl Backend {
    // A branch or a call obligation may use only part of its environment.
    pub(super) fn variable(self, name: &str) -> Result<String, String> {
        // Generated field names like some.value#2 must stay distinct from
        // each other and from ordinary user names in both proof languages.
        if name.contains(['.', '#']) {
            let field = name.replace('_', "_u").replace('.', "_d").replace('#', "_n");
            identifier(&field)?;
            return Ok(format!("_field_{field}"));
        }
        if let Some(id) = name
            .strip_prefix("__pat_")
            .and_then(|s| s.parse::<usize>().ok())
        {
            return Ok(format!("_pattern_{id}"));
        }
        if let Some(internal) = name.strip_prefix('$') {
            if let Some(param) = internal
                .strip_prefix("p_")
                .filter(|p| identifier(p).is_ok())
            {
                return self.variable(param);
            }
            identifier(internal)?;
            return Ok(format!("_b_{internal}"));
        }
        identifier(name)?;
        Ok(match self {
            Self::Lean => format!("_x_{name}"),
            Self::Rocq => format!("x_{name}"),
        })
    }

    pub(super) fn value_type(self, program: &Program, ty: Type) -> Result<String, String> {
        Ok(match ty {
            Type::Int => if self == Self::Lean { "Int" } else { "Z" }.into(),
            Type::Bool => if self == Self::Lean { "Bool" } else { "bool" }.into(),
            Type::Data(index) => format!("D_{}", program.types[index].name),
            Type::TypeVar(index) => {
                let name = &program.type_var_names[index];
                identifier(name)?;
                if program.single_use_vars.contains(&index) {
                    return Err(format!("cannot export single-use type parameter '{name}'"));
                }
                format!("T_{name}")
            }
            Type::App(index) => {
                let (data, args) = &program.type_apps[index];
                let mut ty = format!("(D_{}", program.types[*data].name);
                for arg in args {
                    ty.push_str(&format!(" {}", self.argument_type(program, *arg)?));
                }
                format!("{ty})")
            }
            Type::Fn(index) | Type::OnceFn(index) => {
                let (inputs, output) = &program.fn_types[index];
                if inputs.is_empty() {
                    return Err("proof export requires a callback with at least one input".into());
                }
                let mut signature = inputs
                    .iter()
                    .map(|t| self.argument_type(program, *t))
                    .collect::<Result<Vec<_>, _>>()?;
                signature.push(self.value_type(program, *output)?);
                signature.join(" -> ")
            }
        })
    }

    pub(super) fn argument_type(self, program: &Program, ty: Type) -> Result<String, String> {
        let field = self.value_type(program, ty)?;
        Ok(if matches!(ty, Type::Fn(_) | Type::OnceFn(_)) {
            format!("({field})")
        } else {
            field
        })
    }

    pub(super) fn type_parameters(
        self,
        program: &Program,
        params: &[usize],
    ) -> Result<String, String> {
        let mut result = String::new();
        for index in params {
            let name = self.value_type(program, Type::TypeVar(*index))?;
            result.push_str(&format!(" {{{name} : Type}}"));
        }
        Ok(result)
    }

    pub(super) fn parameters(
        self,
        program: &Program,
        params: &[(String, Type)],
    ) -> Result<String, String> {
        let mut result = String::new();
        for (name, ty) in params {
            let ty = self.value_type(program, *ty)?;
            result.push_str(&format!(" ({} : {ty})", self.variable(name)?));
        }
        Ok(result)
    }

    pub(super) fn assumption(self, program: &Program, expr: &Expr) -> Result<String, String> {
        // A match gives an equality proof without requiring a decision
        // procedure for equality on the whole enum.
        if let Expr::BinOp(BinOp::Eq, lhs, rhs) = expr {
            if matches!(**rhs, Expr::Ctor { .. }) {
                return self.comparison(program, GoalOp::Eq, lhs, rhs);
            }
        }
        let test = self.term(program, expr)?;
        Ok(match self {
            Self::Lean => test,
            Self::Rocq => format!("{test} = true"),
        })
    }

    pub(super) fn term(self, program: &Program, expr: &Expr) -> Result<String, String> {
        self.term_in_law(program, expr, &[])
    }

    fn term_in_law(self, program: &Program, expr: &Expr, generics: &[usize]) -> Result<String, String> {
        let sub = |e: &Expr| self.term(program, e);
        let apply = |name: String, args: &[Expr]| -> Result<String, String> {
            let mut call = format!("({name}");
            for arg in args {
                call.push_str(&format!(" {}", sub(arg)?));
            }
            Ok(format!("{call})"))
        };
        Ok(match expr {
            Expr::Int(n) if self == Self::Rocq => format!("({n})"),
            Expr::Int(n) => format!("({n} : Int)"),
            Expr::Bool(b) => b.to_string(),
            Expr::Var(v) => self.variable(v)?,
            Expr::Ctor {
                data_idx,
                ctor_idx,
                args,
                ..
            } => apply(self.constructor(program, *data_idx, *ctor_idx), args)?,
            Expr::Match {
                scrutinee, arms, ..
            } => self.cases(program, scrutinee, arms)?,
            Expr::FuncRef(index) => {
                let f = &program.functions[*index];
                if self == Self::Rocq
                    && matches!(f.recursion, Recursion::Measured(_))
                    && f.params.len() > 1
                {
                    let args = f
                        .params
                        .iter()
                        .map(|(n, _)| self.variable(n))
                        .collect::<Result<Vec<_>, _>>()?;
                    format!(
                        "(fun{} => f_{} ({}))",
                        self.parameters(program, &f.params)?,
                        f.name,
                        args.join(", ")
                    )
                } else {
                    format!("f_{}", f.name)
                }
            }
            Expr::Lambda { params, body, .. } => {
                format!(
                    "(fun{} => {})",
                    self.parameters(program, params)?,
                    sub(body)?
                )
            }
            Expr::Call { func_idx, args, type_args } => {
                let f = &program.functions[*func_idx];
                if self == Self::Rocq
                    && matches!(f.recursion, Recursion::Measured(_))
                    && args.len() > 1
                {
                    let values = args.iter().map(sub).collect::<Result<Vec<_>, _>>()?;
                    format!("(f_{} ({}))", f.name, values.join(", "))
                } else {
                    // An empty constructor (such as none) may hide one of
                    // the type parameters on both sides of the equation.
                    let mut name = format!("f_{}", f.name);
                    if !type_args.is_empty() && type_args.iter().all(|arg| {
                        matches!(arg, Type::TypeVar(v) if generics.contains(v))
                    }) {
                        name.insert(0, '@');
                        for &ty in type_args {
                            name.push(' ');
                            name.push_str(&self.argument_type(program, ty)?);
                        }
                    }
                    apply(name, args)?
                }
            }
            Expr::Apply { callee, args } => apply(sub(callee)?, args)?,
            Expr::BinOp(op, a, b) => {
                use BinOp::*;
                let (left, right) = (sub(a)?, sub(b)?);
                let op = *op;
                match (self, op) {
                    (_, Add) => format!("({left} + {right})"),
                    (_, Sub) => format!("({left} - {right})"),
                    (_, Mul) => format!("({left} * {right})"),
                    // Bean truncates toward zero. The parser generates a separate
                    // nonzero obligation for each potentially partial operation.
                    (Self::Lean, Div) => format!("(Int.tdiv {left} {right})"),
                    (Self::Lean, Mod) => format!("(Int.tmod {left} {right})"),
                    (Self::Rocq, Div) => format!("(Z.quot {left} {right})"),
                    (Self::Rocq, Mod) => format!("(Z.rem {left} {right})"),
                    (_, Eq) => format!("(decide ({left} = {right}))"),
                    (Self::Lean, Ne) => format!("(decide ({left} ≠ {right}))"),
                    (Self::Lean, Lt) => format!("(decide ({left} < {right}))"),
                    (Self::Lean, Le) => format!("(decide ({left} ≤ {right}))"),
                    (Self::Lean, Gt) => format!("(decide ({left} > {right}))"),
                    (Self::Lean, Ge) => format!("(decide ({left} ≥ {right}))"),
                    (Self::Lean, And) => format!("({left} && {right})"),
                    (Self::Lean, Or) => format!("({left} || {right})"),
                    (Self::Rocq, Ne) => format!("(negb (decide ({left} = {right})))"),
                    (Self::Rocq, Lt) => format!("(Z.ltb {left} {right})"),
                    (Self::Rocq, Le) => format!("(Z.leb {left} {right})"),
                    (Self::Rocq, Gt) => format!("(Z.gtb {left} {right})"),
                    (Self::Rocq, Ge) => format!("(Z.geb {left} {right})"),
                    (Self::Rocq, And) => format!("(andb {left} {right})"),
                    (Self::Rocq, Or) => format!("(orb {left} {right})"),
                }
            }
            Expr::UnOp(UnOp::Neg, a) => format!("(-{})", sub(a)?),
            Expr::UnOp(UnOp::Not, a) if self == Self::Rocq => format!("(negb {})", sub(a)?),
            Expr::UnOp(UnOp::Not, a) => format!("(!{})", sub(a)?),
            Expr::Let {
                name, value, body, ..
            } => {
                let name = self.variable(name)?;
                let sep = if self == Self::Lean { ";" } else { " in" };
                format!("(let {name} := {}{sep} {})", sub(value)?, sub(body)?)
            }
            Expr::ParLet {
                name1,
                val1,
                name2,
                val2,
                body,
                ..
            } => {
                let name1 = self.variable(name1)?;
                let name2 = self.variable(name2)?;
                // Both inputs must see the outer bindings, even when names are reused.
                let (pattern, sep) = if self == Self::Lean {
                    ("", ";")
                } else {
                    ("'", " in")
                };
                format!(
                    "(let {pattern}({name1}, {name2}) := ({}, {}){sep} {})",
                    sub(val1)?,
                    sub(val2)?,
                    sub(body)?
                )
            }
            Expr::If {
                cond,
                then_br,
                else_br,
            } => {
                format!(
                    "(if {} then {} else {})",
                    sub(cond)?,
                    sub(then_br)?,
                    sub(else_br)?
                )
            }
            _ => return Err("cannot export this expression in a pure proof".into()),
        })
    }

    pub(super) fn definitions(
        self,
        program: &Program,
        output: &mut String,
    ) -> Result<Vec<String>, String> {
        self.data_types(program, output)?;
        if program.functions.iter().any(|f| {
            matches!(f.ret_ty, Type::OnceFn(_)) || f.params.iter().any(|(_, ty)| matches!(ty, Type::OnceFn(_)))
        }) {
            let note = "Bean checks single use. This file checks the equations for pure functions.";
            match self {
                Self::Lean => output.push_str(&format!("-- {note}\n")),
                Self::Rocq => output.push_str(&format!("(* {note} *)\n")),
            }
        }
        let mut functions = Vec::new();
        for (index, f) in program.functions.iter().enumerate() {
            identifier(&f.name)?;
            if f.is_io {
                return Err(format!("proof export needs a pure function: '{}'", f.name));
            }
            let body = match &f.body {
                FuncBody::Expr(expr) => self.term(program, expr)?,
                FuncBody::Fold { .. } => {
                    let body = crate::lean::prover::fold_match(index, f, &program.type_apps);
                    self.term(program, &body)?
                }
                FuncBody::Bend { .. } => {
                    return Err(format!("cannot export the parallel unfold '{}'", f.name))
                }
            };
            let name = format!("f_{}", f.name);
            let params = self.parameters(program, &f.params)?;
            let result = self.value_type(program, f.ret_ty)?;
            let types = self.type_parameters(program, &f.type_params)?;
            let mut signature = format!("{name}{types}{params}");
            match (&f.recursion, self) {
                (Recursion::Measured(measure), Self::Rocq) => {
                    let measure = self.term(program, measure)?;
                    super::rocq::measured(program, f, &measure, &result, &body, output)?;
                }
                (Recursion::Measured(measure), Self::Lean) => {
                    let measure = self.term(program, measure)?;
                    // Bean permits a call at rank zero into a negative base case.
                    output.push_str(&format!("def {signature} : {result} := {body}\ntermination_by ({measure} + 1).toNat\ndecreasing_by all_goals simp_all <;> omega\n"));
                }
                (
                    Recursion::Mutual {
                        first,
                        last,
                        parameter,
                    },
                    _,
                ) => {
                    let structural = self.variable(&f.params[*parameter].0)?;
                    if self == Self::Lean {
                        if index == *first {
                            output.push_str("mutual\n");
                        }
                        output.push_str(&format!("  def {signature} : {result} := {body}\n  termination_by structural {structural}\n"));
                        if index == *last {
                            output.push_str("end\n");
                        }
                    } else {
                        let keyword = if index == *first { "Fixpoint" } else { "with" };
                        signature.push_str(&format!(" {{struct {structural}}}"));
                        let end = if index == *last { "." } else { "" };
                        output.push_str(&format!(
                            "{keyword} {signature} : {result} := {body}{end}\n"
                        ));
                    }
                }
                (_, Self::Lean) => {
                    output.push_str(&format!("def {signature} : {result} := {body}\n"))
                }
                (_, Self::Rocq) => {
                    let keyword = if f.is_recursive() {
                        "Fixpoint"
                    } else {
                        "Definition"
                    };
                    output.push_str(&format!("{keyword} {signature} : {result} := {body}.\n"));
                }
            }
            functions.push(name);
        }
        Ok(functions)
    }

    pub(super) fn comparison(
        self,
        program: &Program,
        op: GoalOp,
        lhs: &Expr,
        rhs: &Expr,
    ) -> Result<String, String> {
        self.goal(program, op, lhs, rhs, &[])
    }

    pub(super) fn goal(
        self,
        program: &Program,
        op: GoalOp,
        lhs: &Expr,
        rhs: &Expr,
        generics: &[usize],
    ) -> Result<String, String> {
        let symbol = match op {
            GoalOp::Ne if self == Self::Rocq => "<>",
            GoalOp::Le if self == Self::Rocq => "<=",
            GoalOp::Ge if self == Self::Rocq => ">=",
            GoalOp::Eq => "=",
            GoalOp::Ne => "≠",
            GoalOp::Lt => "<",
            GoalOp::Le => "≤",
            GoalOp::Gt => ">",
            GoalOp::Ge => "≥",
        };
        Ok(format!(
            "{} {symbol} {}",
            self.term_in_law(program, lhs, generics)?,
            self.term(program, rhs)?
        ))
    }
}

pub(super) fn compile(program: &Program, proofs: &[ProofTerm]) -> Result<Certificate, String> {
    let mut lean = String::from("set_option autoImplicit false\n");
    let functions = Backend::Lean.definitions(program, &mut lean)?;
    let hints = if functions.is_empty() {
        String::new()
    } else {
        format!(" [{}]", functions.join(", "))
    };
    let mut laws = Vec::new();
    for (law, proof) in program.theorems.iter().zip(proofs) {
        identifier(&law.name)?;
        let name = format!("law_{}", law.name);
        lean.push_str(&format!(
            "\ntheorem {name}{}{}",
            Backend::Lean.type_parameters(program, &law.type_params)?,
            Backend::Lean.parameters(program, &law.params)?
        ));
        for (i, cond) in law.preconds.iter().enumerate() {
            lean.push_str(&format!(
                " (_h{i} : {})",
                Backend::Lean.assumption(program, cond)?
            ));
        }
        lean.push_str(" :\n    ");
        let mut steps = Vec::new();
        let mut strategy = &law.proof.strategy;
        for ex in &law.existentials {
            let name = Backend::Lean.variable(&ex.name)?;
            let ProofStrategy::Witness { witness, inner } = strategy else {
                return Err(format!("missing witness for '{}'", ex.name));
            };
            lean.push_str(&format!(
                "∃ {name} : {}, ",
                Backend::Lean.value_type(program, ex.ty)?
            ));
            steps.push(Backend::Lean.term(program, witness)?);
            for (op, lhs, rhs) in &ex.requirements {
                lean.push_str(&format!(
                    "({}) ∧ ",
                    Backend::Lean.comparison(program, *op, lhs, rhs)?
                ));
                steps.push("?_".into());
            }
            strategy = inner;
        }
        lean.push_str(&format!(
            "{} := by\n",
            Backend::Lean.goal(program, law.op, &law.lhs, &law.rhs, &law.type_params)?
        ));
        if !steps.is_empty() {
            steps.push("?_".into());
            lean.push_str(&format!("  refine ⟨{}⟩\n", steps.join(", ")));
        }
        if let Some(steps) = Backend::Lean.induction(program, law, proof, &functions)? {
            lean.push_str(&steps);
        } else {
            lean.push_str(&Backend::Lean.direct_facts(program, proof)?);
            // Well-founded calls can need their defining equations even with
            // concrete inputs. Fall back to grind if evaluation leaves a goal.
            let reduce = if law.params.is_empty() && law.op == GoalOp::Eq {
                "first | rfl | (cbv <;> done) | "
            } else {
                ""
            };
            // Composing two guarded state updates with recovery needs more
            // generations of terms than Lean's default of eight.
            lean.push_str(&format!("  all_goals {reduce}grind (gen := 12){hints}\n"));
        }
        laws.push(name);
    }
    if laws.is_empty() {
        return Err("add a law or an output contract to export a proof".into());
    }
    let summary = format!("{} program proofs", laws.len());
    // Audit recursive definitions even when none of the laws mention them.
    laws.extend(
        program
            .functions
            .iter()
            .filter(|f| f.is_recursive())
            .map(|f| format!("f_{}", f.name)),
    );
    Ok(Certificate {
        details: Vec::new(),
        lean,
        summary,
        laws,
    })
}
