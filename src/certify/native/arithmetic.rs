//! Interpret arithmetic over naturals. Keep other propositions independent
//! unless their normalized terms agree. A contradiction must hold for every
//! assignment of truth values to these opaque propositions.
use super::proof::ProofNote;
use super::*;
use crate::prove::{
    rat::BigInt,
    smt::{solve, Formula, LinLe, SolveResult},
};

mod functions;
mod squares;

struct Linear<'a> {
    checker: &'a Checker,
    ctx: &'a Context,
    poly: Expansion,
}

#[derive(Default)]
pub(super) struct Expansion {
    pub(super) atoms: Vec<Term>,
}

impl Expansion {
    fn atom(&mut self, t: &Term) -> usize {
        self.atoms.iter().position(|v| v == t).unwrap_or_else(|| {
            self.atoms.push(t.clone());
            self.atoms.len() - 1
        })
    }

    // Treat equal products as one unknown regardless of factor order.
    // If expansion is too large, the whole expression stays opaque.
    fn expand(&mut self, t: &Term) -> Vec<(Vec<usize>, BigInt)> {
        const LIMIT: usize = 256;
        match t {
            Num(n) => return vec![(vec![], BigInt::from_i128(*n as i128))],
            Op('+', a, b) => {
                let mut left = self.expand(a);
                let right = self.expand(b);
                if left.len() + right.len() <= LIMIT {
                    left.extend(right);
                    return left;
                }
            }
            Op('*', a, b) => {
                let left = self.expand(a);
                let right = self.expand(b);
                if left.len() * right.len() <= LIMIT {
                    let mut products = Vec::new();
                    for (xs, c) in &left {
                        for (ys, d) in &right {
                            if xs.len() + ys.len() > LIMIT {
                                return vec![(vec![self.atom(t)], BigInt::one())];
                            }
                            let mut factors = xs.clone();
                            factors.extend(ys);
                            factors.sort_unstable();
                            products.push((factors, c * d));
                        }
                    }
                    return products;
                }
            }
            _ => {}
        }
        vec![(vec![self.atom(t)], BigInt::one())]
    }

    pub(super) fn difference(&mut self, a: &Term, b: &Term) -> BTreeMap<Vec<usize>, BigInt> {
        let mut terms = BTreeMap::new();
        for (expr, sign) in [(a, BigInt::one()), (b, -BigInt::one())] {
            for (monomial, coefficient) in self.expand(expr) {
                let total = terms.entry(monomial).or_insert_with(BigInt::zero);
                *total = &*total + &(&sign * &coefficient);
            }
        }
        terms.retain(|_, c| !c.is_zero());
        terms
    }
}

impl Linear<'_> {
    fn le(&mut self, a: &Term, b: &Term) -> Option<Formula> {
        let mut rhs = BigInt::zero();
        let mut terms = vec![];
        for (t, sign) in [(a, BigInt::one()), (b, -BigInt::one())] {
            self.checker.check(self.ctx, t, &name("Nat")).ok()?;
            for (factors, coefficient) in self.poly.expand(t) {
                let weight = &sign * &coefficient;
                let product = factors
                    .into_iter()
                    .map(|i| self.poly.atoms[i].clone())
                    .reduce(|x, y| op('*', x, y));
                if let Some(product) = product {
                    terms.push((self.poly.atom(&product), weight));
                } else {
                    rhs = &rhs - &weight;
                }
            }
        }
        Some(Formula::atom(LinLe::from_terms(terms, rhs)))
    }

    fn domains(&mut self, constraints: &mut Vec<Formula>, mut i: usize) {
        // Expanding a difference can expose more differences below it.
        while i < self.poly.atoms.len() {
            constraints.push(Formula::atom(LinLe::from_terms(
                vec![(i, -BigInt::one())],
                BigInt::zero(),
            )));
            if let Op('-', a, b) = self.poly.atoms[i].clone() {
                // d = max(a - b, 0) iff d >= 0, d + b >= a, and either
                // d = 0 or d + b <= a.
                let restored = op('+', self.poly.atoms[i].clone(), *b);
                if let (Some(lower), Some(upper)) = (self.le(&a, &restored), self.le(&restored, &a))
                {
                    let zero =
                        Formula::atom(LinLe::from_terms(vec![(i, BigInt::one())], BigInt::zero()));
                    constraints.push(lower);
                    constraints.push(Formula::or(vec![zero, upper]));
                }
            }
            i += 1;
        }
    }

    fn formula(&mut self, t: &Term) -> Option<Formula> {
        if let Some(f) = self.structured(t) {
            return Some(f);
        }
        self.checker.check(self.ctx, t, &name("Prop")).ok()?;
        // Zero stands for true, any positive integer for false.
        let id = self.poly.atom(t);
        Some(Formula::atom(LinLe::from_terms(
            vec![(id, BigInt::one())],
            BigInt::zero(),
        )))
    }
    fn structured(&mut self, t: &Term) -> Option<Formula> {
        match t {
            Name(x) if x == "False" => Some(Formula::or(vec![])),
            Name(x) if x == "True" => Some(Formula::and(vec![])),
            Bind(All, x, a, b) if x == "_" => Some(Formula::or(vec![
                Formula::not(self.formula(a)?),
                self.formula(b)?,
            ])),
            Op('∧', a, b) => Some(Formula::and(vec![self.formula(a)?, self.formula(b)?])),
            Op('∨', a, b) => Some(Formula::or(vec![self.formula(a)?, self.formula(b)?])),
            Op('≤', a, b) | Op('≥', b, a) => self.le(a, b),
            Op('<', a, b) | Op('>', b, a) => Some(Formula::not(self.le(b, a)?)),
            Op(k @ ('=' | '≠'), a, b) => {
                let eq = self.equal_values(a, b)?;
                Some(if *k == '=' { eq } else { Formula::not(eq) })
            }
            _ => None,
        }
    }
}

fn cube_root(t: &Term) -> Option<Term> {
    match t {
        Num(n) => {
            // The cube root of any u64 is below 2^22. All trial cubes fit u128.
            let (mut lo, mut hi) = (0u64, 1u64 << 22);
            while lo < hi {
                let mid = (lo + hi) / 2;
                match u128::from(mid).pow(3).cmp(&u128::from(*n)) {
                    std::cmp::Ordering::Equal => return Some(Num(mid)),
                    std::cmp::Ordering::Less => lo = mid + 1,
                    std::cmp::Ordering::Greater => hi = mid,
                }
            }
            None
        }
        Op('*', a, b) => {
            for (single, pair) in [(a, b), (b, a)] {
                if let Op('*', x, y) = &**pair {
                    if x == single && y == single {
                        return Some(*single.clone());
                    }
                }
            }
            None
        }
        _ => None,
    }
}

// Keep repeated cubes and roots like (a + 1) intact before expanding products.
fn signed_cubes(a: &Term, b: &Term) -> Option<[(Term, bool); 3]> {
    for (sum, total) in [(a, b), (b, a)] {
        if let Op('+', x, y) = sum {
            if let (Some(x), Some(y), Some(z)) = (cube_root(x), cube_root(y), cube_root(total)) {
                return Some([(x, true), (y, true), (z, false)]);
            }
        }
    }

    // Cancel common terms. Every remaining monomial must itself be a cube.
    let mut expansion = Expansion::default();
    let terms = expansion.difference(a, b);
    if terms.len() != 3 {
        return None;
    }
    let mut roots = vec![];
    for (factors, coefficient) in terms {
        if coefficient.abs() != BigInt::one() {
            return None;
        }
        let mut root = None;
        for triple in factors.chunks(3) {
            let [x, y, z] = triple else { return None };
            if x != y || y != z {
                return None;
            }
            let factor = expansion.atoms[*x].clone();
            root = Some(match root {
                None => factor,
                Some(prev) => op('*', prev, factor),
            });
        }
        roots.push((root.unwrap_or(Num(1)), coefficient.is_pos()));
    }
    roots.try_into().ok()
}

impl Checker {
    fn solve_arithmetic(&self, c: &Context, target: &Term) -> Result<(SolveResult, Vec<Term>)> {
        let mut lin = Linear {
            checker: self,
            ctx: c,
            poly: Expansion::default(),
        };
        let mut constraints = vec![];
        for (_, t) in &c.0 {
            if let Some(f) = lin.formula(&self.normal(t)?) {
                constraints.push(f)
            }
        }
        let goal = lin
            .formula(&self.normal(target)?)
            .unwrap_or_else(|| Formula::or(vec![]));
        constraints.push(Formula::not(goal));
        let result = lin.solve_with_functions(constraints);
        Ok((result, lin.poly.atoms))
    }

    fn positive_root(&self, c: &Context, root: &Term) -> Result<bool> {
        if let Op('*', a, b) = root {
            return Ok(self.positive_root(c, a)? && self.positive_root(c, b)?);
        }
        let goal = op('<', Num(0), root.clone());
        Ok(matches!(
            self.solve_arithmetic(c, &goal)?.0,
            SolveResult::Unsat
        ))
    }

    pub(super) fn cubic_descent(&self, c: &Context, target: &Term) -> Result<bool> {
        use crate::prove::descent::{Descent, Root};
        let Op('≠', a, b) = target else {
            return Ok(false);
        };
        if self.check(c, a, &name("Nat")).is_err() {
            return Ok(false);
        }
        let Some([x, y, z]) = signed_cubes(a, b) else {
            return Ok(false);
        };
        let evidence = |(root, positive)| -> Result<_> {
            Ok(if !self.positive_root(c, &root)? {
                Root::Unknown(root)
            } else if positive {
                Root::Positive(root)
            } else {
                Root::Negative(root)
            })
        };
        Ok(Descent::derive([evidence(x)?, evidence(y)?, evidence(z)?]).is_some())
    }

    pub(super) fn arithmetic(
        &self,
        c: &Context,
        target: &Term,
        notes: &mut Vec<ProofNote>,
    ) -> Result<bool> {
        if let Some((_, invalid)) = intervals::exceptions(c, target) {
            return Ok(invalid.is_empty());
        }
        let mut linear = Expansion::default();
        if linear.proves(target) || squares::split_pair(target) {
            return Ok(true);
        }
        if squares::ordered_triples(target).is_some() {
            notes.push(ProofNote::OrderedTriple);
            return Ok(true);
        }
        let mut normalized = c.clone();
        for (_, premise) in &mut normalized.0 {
            *premise = self.normal(premise)?;
        }
        if let Some(p) = irrational::modulus(&normalized, target) {
            notes.push(ProofNote::Ratio(p));
            return Ok(true);
        }
        if let Some((_, outcome)) = bounded::exceptions(&normalized, target) {
            return Ok(matches!(outcome, bounded::Outcome::Impossible));
        }
        Ok(matches!(
            self.solve_arithmetic(c, target)?.0,
            SolveResult::Unsat
        ))
    }

    // Solve the constraints on all consecutive natural-number witnesses together.
    // The solver can treat nonlinear terms as independent variables, so a model
    // only suggests a choice. Unsatisfiability rules out even that wider set.
    fn natural_solutions(&self, c: &Context, mut claim: &Term) -> Option<(SolveResult, Vec<Term>)> {
        let mut local = c.clone();
        while let Bind(Exists, x, ty, body) = claim {
            if **ty != name("Nat") {
                return None;
            }
            self.extend(&mut local, x, name("Nat")).ok()?;
            claim = body;
        }
        self.check(&local, claim, &name("Prop")).ok()?;
        local.0.push(("#condition".into(), claim.clone()));
        self.solve_arithmetic(&local, &name("False")).ok()
    }

    pub(super) fn natural_witness(&self, c: &Context, claim: &Term) -> Option<String> {
        let Bind(Exists, x, _, _) = claim else {
            return None;
        };
        let normalized = self.normal(claim).ok()?;
        if let Some(ranges) = intervals::solutions(&normalized) {
            return Some(ranges.first()?.start.to_string());
        }
        if let Some(outcome) = bounded::search(&normalized) {
            return match outcome {
                bounded::Outcome::Found(values) => Some(values.first()?.to_string()),
                bounded::Outcome::Impossible => None,
            };
        }
        let (SolveResult::Sat(model), atoms) = self.natural_solutions(c, claim)? else {
            return None;
        };
        match atoms.iter().position(|t| t == &name(x)) {
            Some(i) if model[i].is_neg() => None,
            Some(i) => Some(model[i].to_string()),
            None => Some("0".into()),
        }
    }

    // A subgoal can be false because of a bad proof choice. Only refute the
    // original law, and check the candidate without the solver's opaque atoms.
    pub(super) fn counterexample(&self, mut law: &Term) -> Option<String> {
        let mut ctx = Context::default();
        while let Bind(All, x, ty, body) = law {
            if x == "_" {
                break;
            }
            ctx.0.push((x.clone(), self.normal(ty).ok()?));
            law = body;
        }
        let goal = self.normal(law).ok()?;
        let (model, atoms) = if let Some((id, invalid)) = intervals::exceptions(&ctx, &goal) {
            let input = i128::try_from(invalid.first()?.start).ok()?;
            (vec![BigInt::from_i128(input)], vec![name(id)])
        } else if let Some((ids, outcome)) = bounded::exceptions(&ctx, &goal) {
            let bounded::Outcome::Found(values) = outcome else {
                return None;
            };
            (
                values
                    .into_iter()
                    .map(|n| BigInt::from_i128(n.into()))
                    .collect(),
                ids.into_iter().map(name).collect(),
            )
        } else {
            let (SolveResult::Sat(model), atoms) = self.solve_arithmetic(&ctx, law).ok()? else {
                return None;
            };
            (model, atoms)
        };

        let mut inputs = Params::new();
        for (x, ty) in &ctx.0 {
            let ty = self.normal(&instantiate(ty, &inputs)).ok()?;
            if ty != name("Nat") && ty != name("Prop") {
                match ground_truth(&ty) {
                    Some(true) => continue,
                    Some(false) => return None,
                    None => return functions::counterexample(&ctx, &goal, &atoms, &model),
                }
            }
            let value = match atoms.iter().position(|t| matches!(t, Name(n) if n == x)) {
                Some(i) => model[i].clone(),
                None => BigInt::zero(),
            };
            let input = if ty == name("Nat") {
                term::natural(&value.to_string()).ok()?
            } else {
                name(if value.is_zero() { "True" } else { "False" })
            };
            inputs.push((x.clone(), input));
        }
        let claim = self.normal(&instantiate(law, &inputs)).ok()?;
        if matches!(claim, Bind(Exists, ..)) {
            match intervals::solutions(&claim) {
                Some(ranges) if ranges.is_empty() => {}
                Some(_) => return None,
                None if matches!(bounded::search(&claim), Some(bounded::Outcome::Impossible)) => {}
                None => {
                    let (SolveResult::Unsat, _) =
                        self.natural_solutions(&Context::default(), &claim)?
                    else {
                        return None;
                    };
                }
            }
            if inputs.is_empty() {
                return Some("no natural number satisfies the conditions".into());
            }
        } else if ground_truth(&claim)? {
            return None;
        } else if inputs.is_empty() {
            return Some("the claim evaluates to False".into());
        }
        Some(
            inputs
                .iter()
                .map(|(x, v)| {
                    let text = ground_number(v).map_or_else(|| v.to_string(), |n| n.to_string());
                    format!("{x} = {text}")
                })
                .collect::<Vec<_>>()
                .join(", "),
        )
    }
}

fn ground_number(t: &Term) -> Option<BigInt> {
    match t {
        Num(n) => Some(BigInt::from_i128((*n).into())),
        Op('+', a, b) => Some(&ground_number(a)? + &ground_number(b)?),
        Op('*', a, b) => Some(&ground_number(a)? * &ground_number(b)?),
        Op('-', a, b) => Some((&ground_number(a)? - &ground_number(b)?).max(BigInt::zero())),
        _ => None,
    }
}

pub(super) fn ground_truth(t: &Term) -> Option<bool> {
    match t {
        Name(x) if x == "True" => Some(true),
        Name(x) if x == "False" => Some(false),
        Bind(All, x, a, b) if x == "_" => Some(!ground_truth(a)? || ground_truth(b)?),
        Op('∧', a, b) => Some(ground_truth(a)? && ground_truth(b)?),
        Op('∨', a, b) => Some(ground_truth(a)? || ground_truth(b)?),
        Op(k, a, b) => {
            let (x, y) = (ground_number(a)?, ground_number(b)?);
            match k {
                '=' => Some(x == y),
                '≠' => Some(x != y),
                '<' => Some(x < y),
                '≤' => Some(x <= y),
                _ => None,
            }
        }
        _ => None,
    }
}
