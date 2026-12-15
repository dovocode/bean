#[derive(Debug, Clone)]
pub struct Program {
    pub name: String,
    pub types: Vec<DataDecl>,
    /// Plain-English refinement types: `type Positive = Int where it > 0`
    pub refinements: Vec<RefinementDecl>,
    /// Interned generic type parameter names (e.g. `T`, `A`, `B`)
    pub type_var_names: Vec<String>,
    pub single_use_vars: std::collections::HashSet<usize>,
    /// Interned generic type applications: `(data_idx, type_args)` (e.g. `List<Int>`)
    pub type_apps: Vec<(usize, Vec<Type>)>,
    /// Interned function types: `fn(param_tys...) -> ret_ty`
    pub fn_types: Vec<(Vec<Type>, Type)>,
    pub functions: Vec<FuncDecl>,
    pub theorems: Vec<TheoremDecl>,
}

#[derive(Debug, Clone)]
pub struct RefinementDecl {
    pub name: String,
    pub type_params: Vec<usize>,
    /// Value-index parameters for dependent types, e.g. `SizedList<T>(n: Int)` or `InRange(lo: Int, hi: Int)`
    pub index_params: Vec<(String, Type)>,
    pub base_ty: Type,
    pub var_name: String,
    pub pred: Expr,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Type {
    Int,
    Bool,
    Data(usize),
    TypeVar(usize),
    App(usize),
    Fn(usize),
    OnceFn(usize),
}

impl Type {
    pub fn stores_callback(self, types: &[DataDecl], apps: &[(usize, Vec<Type>)]) -> bool {
        if !matches!(self, Type::Data(_) | Type::App(_)) {
            return matches!(self, Type::OnceFn(_));
        }
        let mut pending = vec![self];
        let mut seen = std::collections::HashSet::new();
        while let Some(ty) = pending.pop() {
            let data = match ty {
                Type::OnceFn(_) => return true,
                Type::Data(d) => d,
                Type::App(i) => {
                    pending.extend(&apps[i].1);
                    apps[i].0
                }
                _ => continue,
            };
            if seen.insert(data) {
                for ctor in &types[data].constructors {
                    pending.extend(ctor.fields.iter().map(|(_, ty)| *ty));
                }
            }
        }
        false
    }
}

#[derive(Debug, Clone)]
pub struct DataDecl {
    pub name: String,
    pub is_unique: bool,
    pub type_params: Vec<usize>,
    pub constructors: Vec<CtorDecl>,
}

#[derive(Debug, Clone)]
pub struct CtorDecl {
    pub name: String,
    pub fields: Vec<(String, Type)>,
    /// Field types after substituting the enum arguments at a use site.
    pub instances: std::collections::HashMap<Vec<Type>, Vec<Type>>,
}

impl CtorDecl {
    pub fn fields_for(&self, args: &[Type]) -> impl Iterator<Item = (&str, Type)> {
        let types = self.instances.get(args);
        self.fields.iter().enumerate().map(move |(i, (name, declared))| {
            (name.as_str(), types.map_or(*declared, |fields| fields[i]))
        })
    }
}

#[derive(Debug, Clone)]
pub struct InputCondition {
    pub description: String,
    pub predicate: Expr,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Template {
    /// Number of leading callbacks fixed at compile time, zero for ordinary functions.
    Source(usize),
    /// A private helper created for executable targets.
    Instance,
}

#[derive(Debug, Clone)]
pub struct FuncDecl {
    pub template: Template,
    pub name: String,
    pub preconditions: Vec<InputCondition>,
    pub type_params: Vec<usize>,
    pub params: Vec<(String, Type)>,
    pub ret_ty: Type,
    pub body: FuncBody,
    pub recursion: Recursion,
    pub is_io: bool,
}

#[derive(Debug, Clone)]
pub enum Recursion {
    None,
    Structural,
    Mutual { first: usize, last: usize, parameter: usize },
    Measured(Box<Expr>),
}

impl FuncDecl {
    pub fn template_count(&self) -> usize {
        match self.template {
            Template::Source(count) => count,
            Template::Instance => 0,
        }
    }

    pub fn is_recursive(&self) -> bool {
        !matches!(self.recursion, Recursion::None)
    }
}

#[derive(Debug, Clone)]
pub enum FuncBody {
    Expr(Expr),
    /// Bend-style parallel catamorphism over `params[scrutinee]`.
    /// In each arm, any field of the constructor whose type equals the scrutinee's
    /// `Data(data_idx)` is automatically bound to the recursively folded result (of type `ret_ty`).
    Fold {
        scrutinee: usize,
        data_idx: usize,
        arms: Vec<FoldArm>,
    },
    /// Bend-style parallel anamorphism (divide-and-conquer unfold).
    /// Evaluates `cond`; if true returns `base`, otherwise evaluates `step` where
    /// `fork(e1, ..., ek)` recursively invokes the bend in parallel.
    Bend {
        state_params: Vec<usize>,
        cond: Box<Expr>,
        base: Box<Expr>,
        step: Box<Expr>,
    },
}

#[derive(Debug, Clone)]
pub struct FoldArm {
    pub ctor_idx: usize,
    pub bindings: Vec<String>,
    /// True for each binding position whose original constructor field has type `Data(data_idx)`.
    pub is_recursive_field: Vec<bool>,
    pub body: Expr,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct MatchArm {
    pub pattern: Pattern,
    pub body: Expr,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Pattern {
    Ctor {
        data_idx: usize,
        ctor_idx: usize,
        bindings: Vec<String>,
    },
    Wildcard,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
}

impl From<GoalOp> for BinOp {
    fn from(op: GoalOp) -> Self {
        match op {
            GoalOp::Eq => Self::Eq,
            GoalOp::Ne => Self::Ne,
            GoalOp::Lt => Self::Lt,
            GoalOp::Le => Self::Le,
            GoalOp::Gt => Self::Gt,
            GoalOp::Ge => Self::Ge,
        }
    }
}

impl BinOp {
    pub(super) fn comparison(self, result: bool) -> Option<GoalOp> {
        Some(match (self, result) {
            (Self::Eq, true) | (Self::Ne, false) => GoalOp::Eq,
            (Self::Ne, true) | (Self::Eq, false) => GoalOp::Ne,
            (Self::Lt, true) | (Self::Ge, false) => GoalOp::Lt,
            (Self::Le, true) | (Self::Gt, false) => GoalOp::Le,
            (Self::Gt, true) | (Self::Le, false) => GoalOp::Gt,
            (Self::Ge, true) | (Self::Lt, false) => GoalOp::Ge,
            _ => return None,
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum UnOp {
    Neg,
    Not,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Expr {
    Int(i64),
    Bool(bool),
    Var(String),
    Ctor {
        data_idx: usize,
        ctor_idx: usize,
        type_args: Vec<Type>,
        args: Vec<Expr>,
    },
    Call {
        func_idx: usize,
        type_args: Vec<Type>,
        args: Vec<Expr>,
    },
    FuncRef(usize),
    Lambda {
        single_use: bool,
        params: Vec<(String, Type)>,
        ret_ty: Type,
        body: Box<Expr>,
    },
    Apply {
        callee: Box<Expr>,
        args: Vec<Expr>,
    },
    Fork {
        args: Vec<Expr>,
    },
    BinOp(BinOp, Box<Expr>, Box<Expr>),
    UnOp(UnOp, Box<Expr>),
    If {
        cond: Box<Expr>,
        then_br: Box<Expr>,
        else_br: Box<Expr>,
    },
    Let {
        ty: Type,
        name: String,
        value: Box<Expr>,
        body: Box<Expr>,
    },
    /// Explicit Bend-style parallel binding: `let a, b = parallel(val1, val2)`
    ParLet {
        types: (Type, Type),
        name1: String,
        val1: Box<Expr>,
        name2: String,
        val2: Box<Expr>,
        body: Box<Expr>,
    },
    /// Isolated IO effect statement (only permitted inside `io fn`):
    /// `print "hello"`, `print "total:", x`, or `print x`
    Print {
        msg: Option<String>,
        value: Option<Box<Expr>>,
        body: Box<Expr>,
    },
    Match {
        scrutinee: Box<Expr>,
        data_idx: usize,
        scrut_type_args: Vec<Type>,
        arms: Vec<MatchArm>,
    },
}

pub use crate::model::Comparison as GoalOp;

#[derive(Debug, Clone)]
pub struct Existential {
    pub name: String,
    pub ty: Type,
    pub requirements: Vec<(GoalOp, Expr, Expr)>,
}

#[derive(Debug, Clone)]
pub struct TheoremDecl {
    /// Original callback signature for a law comparing results on every input.
    pub pointwise: Option<usize>,
    pub call_context: Option<String>,
    pub name: String,
    pub is_law: bool,
    pub type_params: Vec<usize>,
    pub params: Vec<(String, Type)>,
    /// Later witness types may depend on earlier witnesses.
    pub existentials: Vec<Existential>,
    pub preconds: Vec<Expr>,
    pub op: GoalOp,
    pub lhs: Expr,
    pub rhs: Expr,
    pub proof: ProofScript,
}

#[derive(Debug, Clone)]
pub struct ProofScript {
    pub strategy: ProofStrategy,
    pub using: Vec<usize>,
}

#[derive(Debug, Clone)]
pub enum ProofStrategy {
    Auto,
    Direct,
    Induction(String),
    Cases(String),
    Calc(Vec<Expr>),
    Witness {
        witness: Expr,
        inner: Box<ProofStrategy>,
    },
    Todo,
}

// Use the same Bean expression in a counterexample and a proof witness.
pub(crate) fn format_sample_callback(params: &[String], body: &Expr) -> Option<String> {
    let names = match params {
        [name] => name.clone(),
        _ => format!("({})", params.join(", ")),
    };
    Some(format!("{names} => {}", sample_expression(body)?))
}

fn sample_expression(expr: &Expr) -> Option<String> {
    match expr {
        // The parser reads the magnitude before applying the minus sign.
        Expr::Int(i64::MIN) => Some("(-9223372036854775807 - 1)".into()),
        Expr::Int(n) => Some(n.to_string()),
        Expr::Bool(b) => Some(b.to_string()),
        Expr::Var(v) => Some(v.clone()),
        Expr::UnOp(UnOp::Not, arg) => Some(format!("not ({})", sample_expression(arg)?)),
        Expr::BinOp(BinOp::Eq, a, b) => match (a.as_ref(), b.as_ref()) {
            (Expr::Var(name), Expr::Int(_) | Expr::Bool(_)) => {
                Some(format!("{name} is {}", sample_expression(b)?))
            }
            _ => None,
        },
        Expr::BinOp(BinOp::And, a, b) => {
            let term = |e: &Expr| {
                let text = sample_expression(e)?;
                Some(if matches!(e, Expr::BinOp(BinOp::Or, ..)) { format!("({text})") } else { text })
            };
            Some(format!("{} and {}", term(a)?, term(b)?))
        }
        Expr::BinOp(BinOp::Or, a, b) => {
            Some(format!("({}) or ({})", sample_expression(a)?, sample_expression(b)?))
        }
        _ => None,
    }
}

impl Expr {
    /// Inputs of a first-order expression without local binders or effects.
    pub(super) fn first_order_inputs<'a>(&'a self, functions: &[FuncDecl]) -> Option<Vec<&'a str>> {
        fn collect<'a>(e: &'a Expr, functions: &[FuncDecl], inputs: &mut Vec<&'a str>) -> Option<()> {
            match e {
                Expr::Int(_) | Expr::Bool(_) => {}
                Expr::Var(n) => inputs.push(n),
                Expr::UnOp(_, arg) => collect(arg, functions, inputs)?,
                Expr::BinOp(_, a, b) => {
                    collect(a, functions, inputs)?;
                    collect(b, functions, inputs)?;
                }
                Expr::Call { args, .. } | Expr::Ctor { args, .. } => {
                    if let Expr::Call { func_idx, .. } = e {
                        let f = &functions[*func_idx];
                        if f.is_io || matches!(f.ret_ty, Type::Fn(_) | Type::OnceFn(_)) {
                            return None;
                        }
                    }
                    for arg in args {
                        collect(arg, functions, inputs)?;
                    }
                }
                _ => return None,
            }
            Some(())
        }

        let mut inputs = Vec::new();
        collect(self, functions, &mut inputs)?;
        Some(inputs)
    }
}

impl Program {
    pub fn data_idx_of(&self, ty: Type) -> Option<(usize, &[Type])> {
        match ty {
            Type::Data(d) => Some((d, &[])),
            Type::App(app_idx) => {
                let (d, ref args) = self.type_apps[app_idx];
                Some((d, args.as_slice()))
            }
            _ => None,
        }
    }

    pub fn is_type_unique(&self, ty: Type) -> bool {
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

    pub fn type_name(&self, ty: Type) -> String {
        match ty {
            Type::Int => "Int".to_string(),
            Type::Bool => "Bool".to_string(),
            Type::Data(idx) => self.types[idx].name.clone(),
            Type::TypeVar(v) => self.type_var_names[v].clone(),
            Type::App(idx) => {
                let (d, args) = &self.type_apps[idx];
                let rendered: Vec<String> = args.iter().map(|t| self.type_name(*t)).collect();
                format!("{}<{}>", self.types[*d].name, rendered.join(", "))
            }
            Type::Fn(idx) | Type::OnceFn(idx) => {
                let (params, ret) = &self.fn_types[idx];
                let ps: Vec<String> = params.iter().map(|t| self.type_name(*t)).collect();
                let prefix = if matches!(ty, Type::OnceFn(_)) { "single-use " } else { "" };
                format!("{prefix}fn({}) -> {}", ps.join(", "), self.type_name(*ret))
            }
        }
    }
}
