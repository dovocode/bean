//! Ground function calls share a result whenever all their arguments agree.
//! Add only the congruence constraints violated by a candidate assignment.
use super::*;

fn is_universe(t: &Term) -> bool {
    *t == name("Type") || matches!(t, App(f, _) if **f == name("Type"))
}

fn data(ctx: &Context, t: &Term) -> bool {
    matches!(t, Name(x) if x == "Nat" || ctx.get(x).is_some_and(is_universe))
}

// Only ordinary, fully applied local functions can be arbitrary tables.
// A constructor, a dependent result or a defined function has extra rules.
fn signature(ctx: &Context, mut ty: &Term) -> Option<(usize, bool)> {
    let mut arity = 0;
    while let Bind(All, x, domain, body) = ty {
        if x != "_" || !data(ctx, domain) {
            return None;
        }
        arity += 1;
        ty = body;
    }
    let predicate = *ty == name("Prop");
    (predicate || data(ctx, ty)).then_some((arity, predicate))
}

fn same_atom(i: usize, j: usize) -> Formula {
    let le = |x, y| {
        Formula::atom(LinLe::from_terms(
            vec![(x, BigInt::one()), (y, -BigInt::one())],
            BigInt::zero(),
        ))
    };
    Formula::and(vec![le(i, j), le(j, i)])
}

impl Linear<'_> {
    pub(super) fn equal_values(&mut self, a: &Term, b: &Term) -> Option<Formula> {
        let ty = self.checker.infer(self.ctx, a).ok()?;
        if ty == name("Nat") {
            return Some(Formula::and(vec![self.le(a, b)?, self.le(b, a)?]));
        }
        // A finite set of observed values of an abstract type can be
        // numbered. Only equality can observe these numbers.
        if !data(self.ctx, &ty) {
            return None;
        }
        self.checker.check(self.ctx, b, &ty).ok()?;
        Some(same_atom(self.poly.atom(a), self.poly.atom(b)))
    }

    pub(super) fn solve_with_functions(&mut self, mut constraints: Vec<Formula>) -> SolveResult {
        let mut start = 0;
        loop {
            self.domains(&mut constraints, start);
            start = self.poly.atoms.len();
            let formula = Formula::and(constraints);
            let result = solve(start, &formula, 10000);
            let SolveResult::Sat(model) = &result else {
                return result;
            };
            let candidate = Candidate {
                atoms: &self.poly.atoms,
                model,
            };
            let Some((i, j)) = candidate.conflict(self.ctx) else {
                return result;
            };
            let left = self.poly.atoms[i].clone();
            let right = self.poly.atoms[j].clone();
            let mut clause = vec![same_atom(i, j)];
            for (a, b) in left.args().1.into_iter().zip(right.args().1) {
                let Some(eq) = self.equal_values(a, b) else {
                    return SolveResult::Unknown;
                };
                clause.push(Formula::not(eq));
            }
            let rule = Formula::or(clause);
            // Nonlinear abstractions can disagree with actual argument
            // values. Never infer a contradiction from a stalled refinement.
            if start == self.poly.atoms.len() && rule.eval(model) {
                return SolveResult::Unknown;
            }
            constraints = vec![formula, rule];
        }
    }
}

struct Candidate<'a> {
    atoms: &'a [Term],
    model: &'a [BigInt],
}

impl Candidate<'_> {
    fn value(&self, t: &Term) -> BigInt {
        self.atoms
            .iter()
            .position(|v| v == t)
            .map_or_else(BigInt::zero, |i| self.model[i].clone())
    }

    fn argument(&self, t: &Term) -> BigInt {
        match t {
            Num(n) => BigInt::from_i128((*n).into()),
            Op('+', a, b) => &self.argument(a) + &self.argument(b),
            Op('-', a, b) => (&self.argument(a) - &self.argument(b)).max(BigInt::zero()),
            Op('*', a, b) => &self.argument(a) * &self.argument(b),
            _ => self.value(t),
        }
    }

    fn conflict(&self, ctx: &Context) -> Option<(usize, usize)> {
        let mut seen = BTreeMap::new();
        for (i, t) in self.atoms.iter().enumerate() {
            let (Name(f), args) = t.args() else { continue };
            if args.is_empty()
                || !ctx
                    .get(f)
                    .and_then(|ty| signature(ctx, ty))
                    .is_some_and(|(arity, _)| arity == args.len())
            {
                continue;
            }
            let inputs: Vec<_> = args.iter().map(|arg| self.argument(arg)).collect();
            if let Some(j) = seen.insert((f, inputs), i) {
                if self.model[i] != self.model[j] {
                    return Some((i, j));
                }
            }
        }
        None
    }
}

// Re-evaluate the original premises and conclusion with one consistent
// table per function. Unobserved rows can take the default value 0.
struct Interpretation<'a> {
    ctx: &'a Context,
    candidate: Candidate<'a>,
    rows: BTreeMap<(&'a str, Vec<BigInt>), Term>,
}

impl<'a> Interpretation<'a> {
    fn evaluate(&mut self, t: &'a Term) -> Option<Term> {
        match t {
            Num(_) => Some(t.clone()),
            Name(x) if x == "True" || x == "False" => Some(t.clone()),
            Op(k, a, b) => Some(op(*k, self.evaluate(a)?, self.evaluate(b)?)),
            Bind(All, x, a, b) if x == "_" => {
                Some(bind(All, x, self.evaluate(a)?, self.evaluate(b)?))
            }
            Name(_) | App(..) => {
                let (Name(f), args) = t.args() else {
                    return None;
                };
                let (arity, predicate) = signature(self.ctx, self.ctx.get(f)?)?;
                if args.len() != arity {
                    return None;
                }
                let inputs = args
                    .into_iter()
                    .map(|arg| ground_number(&self.evaluate(arg)?))
                    .collect::<Option<Vec<_>>>()?;
                let raw = self.candidate.value(t);
                let value = if predicate {
                    name(if raw.is_zero() { "True" } else { "False" })
                } else {
                    term::natural(&raw.to_string()).ok()?
                };
                Some(self.rows.entry((f, inputs)).or_insert(value).clone())
            }
            _ => None,
        }
    }
}

pub(super) fn counterexample(
    ctx: &Context,
    goal: &Term,
    atoms: &[Term],
    model: &[BigInt],
) -> Option<String> {
    let mut interpretation = Interpretation {
        ctx,
        candidate: Candidate { atoms, model },
        rows: BTreeMap::new(),
    };
    for (_, ty) in &ctx.0 {
        if !is_universe(ty)
            && signature(ctx, ty).is_none()
            && !ground_truth(&interpretation.evaluate(ty)?)?
        {
            return None;
        }
    }
    if ground_truth(&interpretation.evaluate(goal)?)? || interpretation.rows.is_empty() {
        return None;
    }
    Some(
        interpretation
            .rows
            .into_iter()
            .map(|((f, inputs), output)| {
                if inputs.is_empty() {
                    format!("{f} = {output}")
                } else {
                    let args = inputs
                        .iter()
                        .map(ToString::to_string)
                        .collect::<Vec<_>>()
                        .join(", ");
                    format!("{f}({args}) = {output}")
                }
            })
            .collect::<Vec<_>>()
            .join(", "),
    )
}
