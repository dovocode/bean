#[derive(Debug, Clone)]
pub struct Model {
    pub name: String,
    pub enums: Vec<EnumType>,
    pub params: Vec<Param>,
    pub param_assumptions: Vec<BoolExpr>,
    pub fields: Vec<Field>,
    pub additional_starts: Vec<Vec<IntExpr>>,
    pub actions: Vec<Action>,
    pub claims: Vec<Claim>,
    /// Each symmetric group is a list of members, where each member is its list of field indices.
    /// States are canonicalized by sorting each group's member-value tuples lexicographically.
    pub symmetric_groups: Vec<Vec<Vec<usize>>>,
}

#[derive(Debug, Clone)]
pub enum RefinementMapExpr {
    Int(IntExpr),
    Enum {
        expr: IntExpr,
        conc_enum: usize,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnumType {
    pub name: String,
    pub variants: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Param {
    pub name: String,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FieldType {
    Int,
    Enum(usize),
}

#[derive(Debug, Clone)]
pub struct Field {
    pub name: String,
    pub initial: IntExpr,
    pub ty: FieldType,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Fairness {
    None,
    Weak,
    Strong,
}

#[derive(Debug, Clone)]
pub struct Action {
    pub name: String,
    pub fairness: Fairness,
    pub guards: Vec<BoolExpr>,
    pub updates: Vec<Update>,
}

#[derive(Debug, Clone)]
pub struct Claim {
    pub label: String,
    pub kind: ClaimKind,
}

impl Claim {
    pub fn is_temporal(&self) -> bool {
        !matches!(self.kind, ClaimKind::Invariant(_) | ClaimKind::Transition(_) | ClaimKind::NoDeadlock { .. })
    }
}

#[derive(Debug, Clone)]
pub enum TemporalTest {
    State(BoolExpr),
    Step(BoolExpr),
}

#[derive(Debug, Clone, Copy)]
pub enum Signal {
    Constant(bool),
    Input(usize),
}

#[derive(Debug, Clone)]
pub enum Temporal<P = TemporalTest> {
    Atom(P),
    Implies(Box<Self>, Box<Self>),
    Not(Box<Self>),
    And(Box<Self>, Box<Self>),
    Or(Box<Self>, Box<Self>),
    Next(Box<Self>),
    Always(Box<Self>),
    Eventually(Box<Self>),
    Until(Box<Self>, Box<Self>),
    Unless(Box<Self>, Box<Self>),
}

#[derive(Debug, Clone)]
pub enum ClaimKind {
    EveryRun(Temporal),
    /// Holds in the initial state and every reachable state.
    Invariant(BoolExpr),
    /// Holds on every enabled transition (pre-state, post-state).
    Transition(BoolExpr),
    /// Every reachable state has at least one enabled action, unless `unless` holds.
    NoDeadlock { unless: Option<BoolExpr> },
    /// Every fair maximal execution starting from initial state eventually reaches `target`.
    /// When specified, `before` must hold strictly before the first target state.
    Eventually {
        target: BoolExpr,
        before: Option<BoolExpr>,
    },
    /// From every reachable state where `trigger` holds, every fair maximal execution
    /// eventually reaches `target`.
    LeadsTo {
        trigger: BoolExpr,
        target: BoolExpr,
    },
    /// Every fair maximal execution visits `target` infinitely often (`[]<>P`).
    AlwaysEventually(BoolExpr),
    /// Every fair maximal execution eventually reaches a suffix where `target` holds forever (`<>[]P`).
    EventuallyAlways(BoolExpr),
    /// Whenever `trigger` holds, every fair maximal execution eventually stabilizes in `target` forever (`[](P => <>[]Q)`).
    LeadsToAlways {
        trigger: BoolExpr,
        target: BoolExpr,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IntExpr {
    Literal(i32),
    Param(usize),
    Field(usize),
    NextField(usize),
    Neg(Box<IntExpr>),
    Add(Box<IntExpr>, Box<IntExpr>),
    Sub(Box<IntExpr>, Box<IntExpr>),
    Mul(Box<IntExpr>, Box<IntExpr>),
    If {
        cond: Box<BoolExpr>,
        then_expr: Box<IntExpr>,
        else_expr: Box<IntExpr>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoolExpr {
    Literal(bool),
    Compare {
        left: IntExpr,
        op: Comparison,
        right: IntExpr,
    },
    Not(Box<BoolExpr>),
    And(Box<BoolExpr>, Box<BoolExpr>),
    Or(Box<BoolExpr>, Box<BoolExpr>),
    Implies(Box<BoolExpr>, Box<BoolExpr>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Comparison {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl Comparison {
    /// Returns the comparison and the number of words consumed, including "is".
    pub fn starting_with_is<T>(tokens: &[T], is_word: fn(&T, &str) -> bool) -> (Self, usize) {
        match tokens {
            [_, a, b, ..] if is_word(a, "at") && is_word(b, "least") => (Self::Ge, 3),
            [_, a, b, ..] if is_word(a, "at") && is_word(b, "most") => (Self::Le, 3),
            [_, a, b, ..] if is_word(a, "less") && is_word(b, "than") => (Self::Lt, 3),
            [_, a, b, ..] if is_word(a, "greater") && is_word(b, "than") => (Self::Gt, 3),
            [_, a, ..] if is_word(a, "not") => (Self::Ne, 2),
            _ => (Self::Eq, 1),
        }
    }
}

#[derive(Debug, Clone)]
pub struct Update {
    pub field: usize,
    pub kind: UpdateKind,
    pub value: IntExpr,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UpdateKind {
    Set,
    Increase,
    Decrease,
}

#[derive(Debug, Clone, Default)]
pub struct Graph {
    pub initials: Vec<usize>,
    pub states: Vec<Vec<i32>>,
    pub edges: Vec<Vec<(usize, usize)>>,
}

impl IntExpr {
    /// Replaces every `Field(i)` reference with `NextField(i)` for transition claims.
    pub fn to_next(&self) -> Self {
        self.map_fields(&IntExpr::NextField)
    }

    pub fn map_fields(&self, field: &impl Fn(usize) -> IntExpr) -> Self {
        match self {
            IntExpr::Literal(v) => IntExpr::Literal(*v),
            IntExpr::Param(p) => IntExpr::Param(*p),
            IntExpr::Field(f) => field(*f),
            IntExpr::NextField(f) => IntExpr::NextField(*f),
            IntExpr::Neg(e) => IntExpr::Neg(Box::new(e.map_fields(field))),
            IntExpr::Add(a, b) => IntExpr::Add(Box::new(a.map_fields(field)), Box::new(b.map_fields(field))),
            IntExpr::Sub(a, b) => IntExpr::Sub(Box::new(a.map_fields(field)), Box::new(b.map_fields(field))),
            IntExpr::Mul(a, b) => IntExpr::Mul(Box::new(a.map_fields(field)), Box::new(b.map_fields(field))),
            IntExpr::If {
                cond,
                then_expr,
                else_expr,
            } => IntExpr::If {
                cond: Box::new(cond.map_fields(field)),
                then_expr: Box::new(then_expr.map_fields(field)),
                else_expr: Box::new(else_expr.map_fields(field)),
            },
        }
    }

    /// Evaluates an integer expression against `state`, optional `next_state`, and `params`.
    /// Returns `None` on `i32` arithmetic overflow.
    pub fn eval(&self, state: &[i32], next_state: Option<&[i32]>, params: &[i32]) -> Option<i32> {
        match self {
            IntExpr::Literal(v) => Some(*v),
            IntExpr::Param(p) => Some(params[*p]),
            IntExpr::Field(f) => Some(state[*f]),
            IntExpr::NextField(f) => Some(next_state.expect("next state required")[*f]),
            IntExpr::Neg(e) => e.eval(state, next_state, params)?.checked_neg(),
            IntExpr::Add(a, b) => a
                .eval(state, next_state, params)?
                .checked_add(b.eval(state, next_state, params)?),
            IntExpr::Sub(a, b) => a
                .eval(state, next_state, params)?
                .checked_sub(b.eval(state, next_state, params)?),
            IntExpr::Mul(a, b) => a
                .eval(state, next_state, params)?
                .checked_mul(b.eval(state, next_state, params)?),
            IntExpr::If {
                cond,
                then_expr,
                else_expr,
            } => {
                if cond.eval(state, next_state, params)? {
                    then_expr.eval(state, next_state, params)
                } else {
                    else_expr.eval(state, next_state, params)
                }
            }
        }
    }

    /// Constant-folds pure literal expressions.
    pub fn simplify(self) -> Self {
        match self {
            IntExpr::Neg(e) => match e.simplify() {
                IntExpr::Literal(v) => v
                    .checked_neg()
                    .map(IntExpr::Literal)
                    .unwrap_or_else(|| IntExpr::Neg(Box::new(IntExpr::Literal(v)))),
                other => IntExpr::Neg(Box::new(other)),
            },
            IntExpr::Add(a, b) => match (a.simplify(), b.simplify()) {
                (IntExpr::Literal(x), IntExpr::Literal(y)) => x
                    .checked_add(y)
                    .map(IntExpr::Literal)
                    .unwrap_or_else(|| IntExpr::Add(Box::new(IntExpr::Literal(x)), Box::new(IntExpr::Literal(y)))),
                (IntExpr::Literal(0), b) => b,
                (a, IntExpr::Literal(0)) => a,
                (a, b) => IntExpr::Add(Box::new(a), Box::new(b)),
            },
            IntExpr::Sub(a, b) => match (a.simplify(), b.simplify()) {
                (IntExpr::Literal(x), IntExpr::Literal(y)) => x
                    .checked_sub(y)
                    .map(IntExpr::Literal)
                    .unwrap_or_else(|| IntExpr::Sub(Box::new(IntExpr::Literal(x)), Box::new(IntExpr::Literal(y)))),
                (a, IntExpr::Literal(0)) => a,
                (a, b) => IntExpr::Sub(Box::new(a), Box::new(b)),
            },
            IntExpr::Mul(a, b) => match (a.simplify(), b.simplify()) {
                (IntExpr::Literal(x), IntExpr::Literal(y)) => x
                    .checked_mul(y)
                    .map(IntExpr::Literal)
                    .unwrap_or_else(|| IntExpr::Mul(Box::new(IntExpr::Literal(x)), Box::new(IntExpr::Literal(y)))),
                (IntExpr::Literal(1), b) => b,
                (a, IntExpr::Literal(1)) => a,
                (a, b) => IntExpr::Mul(Box::new(a), Box::new(b)),
            },
            IntExpr::If {
                cond,
                then_expr,
                else_expr,
            } => {
                let c = cond.simplify();
                let t = then_expr.simplify();
                let e = else_expr.simplify();
                match c {
                    BoolExpr::Literal(true) => t,
                    BoolExpr::Literal(false) => e,
                    other => IntExpr::If {
                        cond: Box::new(other),
                        then_expr: Box::new(t),
                        else_expr: Box::new(e),
                    },
                }
            }
            other => other,
        }
    }
}

impl BoolExpr {
    pub fn to_next(&self) -> Self {
        self.map_fields(&IntExpr::NextField)
    }

    pub fn map_fields(&self, field: &impl Fn(usize) -> IntExpr) -> Self {
        match self {
            BoolExpr::Literal(b) => BoolExpr::Literal(*b),
            BoolExpr::Compare { left, op, right } => BoolExpr::Compare {
                left: left.map_fields(field),
                op: *op,
                right: right.map_fields(field),
            },
            BoolExpr::Not(e) => BoolExpr::Not(Box::new(e.map_fields(field))),
            BoolExpr::And(a, b) => BoolExpr::And(Box::new(a.map_fields(field)), Box::new(b.map_fields(field))),
            BoolExpr::Or(a, b) => BoolExpr::Or(Box::new(a.map_fields(field)), Box::new(b.map_fields(field))),
            BoolExpr::Implies(a, b) => {
                BoolExpr::Implies(Box::new(a.map_fields(field)), Box::new(b.map_fields(field)))
            }
        }
    }

    /// Evaluates a boolean expression. Returns `None` if an inner integer expression overflows `i32`.
    pub fn eval(&self, state: &[i32], next_state: Option<&[i32]>, params: &[i32]) -> Option<bool> {
        match self {
            BoolExpr::Literal(b) => Some(*b),
            BoolExpr::Compare { left, op, right } => {
                let l = left.eval(state, next_state, params)?;
                let r = right.eval(state, next_state, params)?;
                Some(match op {
                    Comparison::Eq => l == r,
                    Comparison::Ne => l != r,
                    Comparison::Lt => l < r,
                    Comparison::Le => l <= r,
                    Comparison::Gt => l > r,
                    Comparison::Ge => l >= r,
                })
            }
            BoolExpr::Not(e) => Some(!e.eval(state, next_state, params)?),
            BoolExpr::And(a, b) => {
                if !a.eval(state, next_state, params)? {
                    Some(false)
                } else {
                    b.eval(state, next_state, params)
                }
            }
            BoolExpr::Or(a, b) => {
                if a.eval(state, next_state, params)? {
                    Some(true)
                } else {
                    b.eval(state, next_state, params)
                }
            }
            BoolExpr::Implies(a, b) => {
                if !a.eval(state, next_state, params)? {
                    Some(true)
                } else {
                    b.eval(state, next_state, params)
                }
            }
        }
    }

    /// Constant-folds static boolean expressions (e.g. `1 != 1` -> `false`).
    pub fn simplify(self) -> Self {
        match self {
            BoolExpr::Literal(b) => BoolExpr::Literal(b),
            BoolExpr::Compare { left, op, right } => {
                let l = left.simplify();
                let r = right.simplify();
                if let (IntExpr::Literal(a), IntExpr::Literal(b)) = (&l, &r) {
                    let res = match op {
                        Comparison::Eq => a == b,
                        Comparison::Ne => a != b,
                        Comparison::Lt => a < b,
                        Comparison::Le => a <= b,
                        Comparison::Gt => a > b,
                        Comparison::Ge => a >= b,
                    };
                    return BoolExpr::Literal(res);
                }
                BoolExpr::Compare {
                    left: l,
                    op,
                    right: r,
                }
            }
            BoolExpr::Not(e) => match e.simplify() {
                BoolExpr::Literal(b) => BoolExpr::Literal(!b),
                other => BoolExpr::Not(Box::new(other)),
            },
            BoolExpr::And(a, b) => match (a.simplify(), b.simplify()) {
                (BoolExpr::Literal(false), _) | (_, BoolExpr::Literal(false)) => {
                    BoolExpr::Literal(false)
                }
                (BoolExpr::Literal(true), b) => b,
                (a, BoolExpr::Literal(true)) => a,
                (a, b) => BoolExpr::And(Box::new(a), Box::new(b)),
            },
            BoolExpr::Or(a, b) => match (a.simplify(), b.simplify()) {
                (BoolExpr::Literal(true), _) | (_, BoolExpr::Literal(true)) => {
                    BoolExpr::Literal(true)
                }
                (BoolExpr::Literal(false), b) => b,
                (a, BoolExpr::Literal(false)) => a,
                (a, b) => BoolExpr::Or(Box::new(a), Box::new(b)),
            },
            BoolExpr::Implies(a, b) => match (a.simplify(), b.simplify()) {
                (BoolExpr::Literal(false), _) | (_, BoolExpr::Literal(true)) => {
                    BoolExpr::Literal(true)
                }
                (BoolExpr::Literal(true), b) => b,
                (a, BoolExpr::Literal(false)) => BoolExpr::Not(Box::new(a)),
                (a, b) => BoolExpr::Implies(Box::new(a), Box::new(b)),
            },
        }
    }
}

impl Model {
    pub fn starts(&self) -> impl Iterator<Item = Vec<&IntExpr>> {
        let first = self.fields.iter().map(|field| &field.initial).collect();
        std::iter::once(first).chain(self.additional_starts.iter().map(|row| row.iter().collect()))
    }

    pub fn format_value(&self, field_index: usize, value: i32) -> String {
        match self.fields[field_index].ty {
            FieldType::Int => value.to_string(),
            FieldType::Enum(enum_idx) => self.enums[enum_idx]
                .variants
                .get(value as usize)
                .cloned()
                .unwrap_or_else(|| value.to_string()),
        }
    }

    pub fn describe_state(&self, state: &[i32]) -> String {
        self.fields
            .iter()
            .enumerate()
            .zip(state)
            .map(|((idx, field), &value)| {
                format!("{} = {}", field.name, self.format_value(idx, value))
            })
            .collect::<Vec<_>>()
            .join(", ")
    }
}
