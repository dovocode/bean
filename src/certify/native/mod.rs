//! Bean's small, fail-closed theory checker. Function definitions are
//! transparent. Completed laws are opaque constants with checked types.
mod arithmetic;
mod bounded;
mod declarations;
mod report;
pub(crate) use report::LawReport;
mod elaborate;
mod intervals;
mod irrational;
mod modular;
mod export;
use elaborate::argument_for;
mod level;
mod proof;
mod rocq;
use level::Level;
mod term;

use super::{identifier, Line};
use std::collections::BTreeMap;
use term::{bind, name, op, parse, Binder::*, Term, Term::*};

type Result<T> = std::result::Result<T, String>;
type Params = Vec<(String, Term)>;

#[derive(Clone, Default)]
struct Context(Params);

impl Context {
    fn get(&self, x: &str) -> Option<&Term> {
        self.0.iter().rev().find(|(n, _)| n == x).map(|(_, ty)| ty)
    }
    fn signature(&self, result: Term) -> Term {
        self.0
            .iter()
            .rev()
            .fold(result, |body, (x, t)| bind(All, x, t.clone(), body))
    }
}

struct Constructor {
    tag: String,
    fields: Params,
    indices: Vec<Term>,
}

impl Constructor {
    // Only independent fields may become separate goals. Check the original
    // binders before substituting names from the caller.
    fn independent_suffix(&self, supplied: usize) -> Result<()> {
        for (i, (x, _)) in self.fields.iter().enumerate().skip(supplied) {
            if self.fields[i + 1..].iter().any(|(_, t)| t.contains(x))
                || self.indices.iter().any(|t| t.contains(x))
            {
                return Err(format!("supply the dependent field '{x}' to apply"));
            }
        }
        Ok(())
    }
}

struct Family {
    params: Params,
    index_count: usize,
    constructors: Vec<Constructor>,
    coinductive: bool,
}

impl Family {
    fn arguments<'a, 'b>(&self, args: &'a [&'b Term]) -> Result<(&'a [&'b Term], &'a [&'b Term])> {
        if args.len() != self.params.len() + self.index_count {
            return Err(format!(
                "expected {} type parameters and {} indices",
                self.params.len(),
                self.index_count
            ));
        }
        Ok(args.split_at(self.params.len()))
    }
}

// Numeric patterns share coverage and structural recursion checks with user data.
fn natural_patterns() -> Family {
    Family {
        params: vec![],
        index_count: 0,
        coinductive: false,
        constructors: vec![
            Constructor {
                tag: "zero".into(),
                fields: vec![],
                indices: vec![],
            },
            Constructor {
                tag: "succ".into(),
                fields: vec![("previous".into(), name("Nat"))],
                indices: vec![],
            },
        ],
    }
}

struct Branch {
    fields: Vec<String>,
    value: Term,
}

enum Body {
    Return(Term),
    Match(usize, BTreeMap<String, Branch>),
}

struct Function {
    params: Params,
    body: Body,
}

#[derive(Default)]
pub(super) struct Checker {
    options: super::TheoryOptions,
    types: BTreeMap<String, Term>,
    functions: BTreeMap<String, Function>,
    implicit: BTreeMap<String, usize>,
    families: BTreeMap<String, Family>,
    pub(super) laws: Vec<String>,
    show: bool,
    pub(super) used_descent: bool,
    pub(super) trace: Vec<String>,
    pub(super) searches: Vec<(usize, Vec<String>)>,
}

impl Checker {
    fn builtin(x: &str) -> Option<Term> {
        Some(match x {
            "Nat" | "Prop" => name("Type"),
            "Type" => name("Type").app(Num(1)),
            "True" | "False" => name("Prop"),
            "Fin" => bind(All, "_", name("Nat"), name("Type")),
            "Fin.last" => bind(
                All,
                "n",
                name("Nat"),
                name("Fin").app(op('+', name("n"), Num(1))),
            ),
            "Nat.zero_le" => bind(All, "n", name("Nat"), op('≤', Num(0), name("n"))),
            "Nonempty" => bind(All, "_", name("Type"), name("Prop")),
            _ => return None,
        })
    }

    fn extend(&self, c: &mut Context, x: &str, ty: Term) -> Result<()> {
        if !x.starts_with(['_', '#']) && !x.ends_with('\'') {
            identifier(x)?
        }
        if x == "Type1"
            || self.types.contains_key(x)
            || Self::builtin(x).is_some()
            || c.get(x).is_some()
        {
            return Err(format!("name '{x}' already in use"));
        }
        c.0.push((x.into(), ty));
        Ok(())
    }

    fn parameter(&self, c: &mut Context, text: &str) -> Result<()> {
        let (x, s) = text.split_once(':').ok_or("expected name: type")?;
        let ty = self.term(c, s, None)?;
        self.sort(c, &ty)?;
        self.extend(c, x.trim(), ty)
    }

    // Prop has an impredicative function space. Data universes grow
    // with both the domain and the codomain of a dependent function.
    fn sort(&self, c: &Context, t: &Term) -> Result<Option<Level>> {
        let ty = self.normal(&self.infer(c, t)?)?;
        if ty == name("Prop") {
            Ok(None)
        } else {
            self.level(&ty)
                .map(Some)
                .map_err(|_| format!("expected a type, got {t} : {ty}"))
        }
    }

    fn equal(&self, a: &Term, b: &Term) -> Result<()> {
        if a.same(b) || self.normal(a)?.same(&self.normal(b)?) {
            Ok(())
        } else {
            Err(format!("type mismatch: expected {b}, got {a}"))
        }
    }

    fn check(&self, c: &Context, t: &Term, ty: &Term) -> Result<()> {
        if let Bind(Lambda, x, domain, body) = t {
            let Bind(All, formal, expected, result) = self.normal(ty)? else {
                return Err(format!("expected a function type, got {ty}"));
            };
            self.sort(c, domain)?;
            self.equal(domain, &expected)?;
            let mut local = c.clone();
            self.extend(&mut local, x, *domain.clone())?;
            return self.check(&local, body, &result.sub(&formal, &name(x)));
        }
        if let Pair(a, b) = t {
            let Bind(Sigma, x, dom, body) = self.normal(ty)? else {
                return Err("expected a dependent pair type".into());
            };
            self.check(c, a, &dom)?;
            return self.check(c, b, &body.sub(&x, a));
        }
        if let Some(result) = self.constructor(c, t, Some(ty), None)? {
            return self.equal(&result, ty);
        }
        self.equal(&self.infer(c, t)?, ty)
    }

    fn family_params(&self, ctx: &Context, family: &Family, args: &[&Term]) -> Result<Params> {
        let mut subst = Vec::new();
        if args.len() != family.params.len() {
            return Err("wrong number of family parameters".into());
        }
        for ((_, domain), arg) in family.params.iter().zip(args) {
            self.infer_level(ctx, domain, arg, &mut subst)?;
        }
        for ((x, domain), arg) in family.params.iter().zip(args) {
            self.check(ctx, arg, &instantiate(domain, &subst))?;
            subst.push((x.clone(), (*arg).clone()));
        }
        Ok(subst)
    }

    // Family parameters are implicit at constructor calls. Infer them from
    // the expected family or a field of the parameter type, then check every field.
    fn constructor(
        &self,
        c: &Context,
        t: &Term,
        expected: Option<&Term>,
        goals: Option<&mut Vec<Term>>,
    ) -> Result<Option<Term>> {
        let (Name(tag), args) = t.args() else {
            return Ok(None);
        };
        let Some((family, _)) = tag.split_once('.') else {
            return Ok(None);
        };
        let Some(data) = self.families.get(family) else {
            return Ok(None);
        };
        let ctor = data
            .constructors
            .iter()
            .find(|k| &k.tag == tag)
            .ok_or_else(|| format!("unknown constructor '{tag}'"))?;
        if args.len() > ctor.fields.len() || (goals.is_none() && args.len() != ctor.fields.len()) {
            return Err(format!("'{tag}' needs {} fields", ctor.fields.len()));
        }
        let mut result = name(family);
        let expected_args = expected.map(Term::args).filter(|(h, _)| **h == result);
        if args.len() < ctor.fields.len() && expected_args.is_none() {
            return Err(format!("expected a goal of type {family}"));
        }
        let mut inferred = Vec::new();
        let params = if let Some((_, a)) = &expected_args {
            data.arguments(a)?.0
        } else {
            for (p, _) in &data.params {
                let i = ctor
                    .fields
                    .iter()
                    .position(|(_, ty)| *ty == name(p))
                    .ok_or_else(|| format!("cannot infer {p} for {tag}"))?;
                inferred.push(self.infer(c, args[i])?);
            }
            &inferred.iter().collect::<Vec<_>>()
        };
        let mut subst = self.family_params(c, data, params)?;
        for p in params {
            result = result.app((*p).clone());
        }
        let remaining = &ctor.fields[args.len()..];
        for ((x, ty), &arg) in ctor.fields.iter().zip(&args) {
            self.check(c, arg, &instantiate(ty, &subst))?;
            subst.push((x.clone(), arg.clone()));
        }
        if let Some(goals) = goals {
            ctor.independent_suffix(args.len())?;
            goals.extend(remaining.iter().map(|(_, ty)| instantiate(ty, &subst)));
        }
        for index in &ctor.indices {
            result = result.app(instantiate(index, &subst));
        }
        Ok(Some(result))
    }

    fn infer(&self, c: &Context, t: &Term) -> Result<Term> {
        if let Some(ty) = self.constructor(c, t, None, None)? {
            return Ok(ty);
        }
        match t {
            Name(x) => c
                .get(x)
                .or_else(|| self.types.get(x).filter(|ty| **ty != name("#level")))
                .cloned()
                .or_else(|| Self::builtin(x))
                .ok_or_else(|| format!("Unknown identifier '{x}'")),
            Num(_) => Ok(name("Nat")),
            Pair(..) => Err("a pair needs an expected type".into()),
            Field(a, i) => {
                let Bind(Sigma, x, dom, body) = self.normal(&self.infer(c, a)?)? else {
                    return Err("expected a pair".into());
                };
                Ok(if *i == 1 {
                    *dom
                } else {
                    body.sub(&x, &Field(a.clone(), 1))
                })
            }
            App(f, _) if **f == name("Type") => self.level(t)?.next(),
            App(f, v) if **f == name("Nonempty") => {
                self.sort(c, v)?;
                Ok(name("Prop"))
            }
            App(..) => self.application(c, t),
            Bind(k, x, a, b) => {
                let d = self.sort(c, a)?;
                let mut local = c.clone();
                if x != "_" {
                    self.extend(&mut local, x, *a.clone())?
                }
                if *k == Lambda {
                    return Ok(bind(All, x, *a.clone(), self.infer(&local, b)?));
                }
                let r = self.sort(&local, b)?;
                match k {
                    Exists if r.is_some() => Err("existential needs a proposition".into()),
                    Sigma if d.is_none() || r.is_none() => Err("pair needs two data types".into()),
                    _ => Ok(r.map_or_else(|| name("Prop"), |r| r.join(d.unwrap_or_default()).ty())),
                }
            }
            Op(k, a, b) => {
                match k {
                    '∧' | '∨' => {
                        self.check(c, a, &name("Prop"))?;
                        self.check(c, b, &name("Prop"))?
                    }
                    '=' | '≠' => self.check(c, b, &self.infer(c, a)?)?,
                    _ => {
                        self.check(c, a, &name("Nat"))?;
                        self.check(c, b, &name("Nat"))?
                    }
                }
                Ok(name(if matches!(k, '+' | '-' | '*') {
                    "Nat"
                } else {
                    "Prop"
                }))
            }
        }
    }

    fn normal(&self, t: &Term) -> Result<Term> {
        self.reduce(t, &mut 30000, 0)
    }
    fn reduce(&self, t: &Term, fuel: &mut usize, depth: usize) -> Result<Term> {
        if *fuel == 0 || depth > 220 {
            return Err("normalization limit reached".into());
        }
        *fuel -= 1;
        let rec = |t: &Term, fuel: &mut usize| self.reduce(t, fuel, depth + 1);
        let reduced = match t {
            App(f, _) if **f == name("Type") => self.level(t)?.ty(),
            App(f, v) => {
                let f = rec(f, fuel)?;
                let v = rec(v, fuel)?;
                if let Bind(Lambda, x, _, b) = f {
                    return rec(&b.sub(&x, &v), fuel);
                }
                f.app(v)
            }
            Pair(a, b) => Pair(Box::new(rec(a, fuel)?), Box::new(rec(b, fuel)?)),
            Field(a, i) => match rec(a, fuel)? {
                Pair(l, r) => {
                    if *i == 1 {
                        *l
                    } else {
                        *r
                    }
                }
                a => Field(Box::new(a), *i),
            },
            Bind(k, x, a, b) if self.functions.contains_key(x) => {
                // A later definition may share the name of an earlier binder.
                let mut fresh = format!("{x}'");
                while b.contains(&fresh) {
                    fresh.push('\'');
                }
                bind(
                    *k,
                    &fresh,
                    rec(a, fuel)?,
                    rec(&b.sub(x, &name(&fresh)), fuel)?,
                )
            }
            Bind(k, x, a, b) => bind(*k, x, rec(a, fuel)?, rec(b, fuel)?),
            Op(k, a, b) => {
                let (l, r) = (rec(a, fuel)?, rec(b, fuel)?);
                if let (Num(x), Num(y)) = (&l, &r) {
                    if let Some(n) = match k {
                        '+' => x.checked_add(*y),
                        '-' => Some(x.saturating_sub(*y)),
                        '*' => x.checked_mul(*y),
                        _ => None,
                    } {
                        return Ok(Num(n));
                    }
                }
                match k {
                    '≥' => op('≤', r, l),
                    '>' => op('<', r, l),
                    _ => op(*k, l, r),
                }
            }
            _ => t.clone(),
        };
        // Eta reduction is definitional in both Lean and Rocq. A wrapper
        // that also uses its argument inside the callee cannot be removed.
        if let Bind(Lambda, x, _, body) = &reduced {
            if let App(f, arg) = &**body {
                if **arg == name(x) && !f.contains(x) {
                    return Ok(*f.clone());
                }
            }
        }
        let (Name(head), args) = reduced.args() else {
            return Ok(reduced);
        };
        let Some(f) = self.functions.get(head) else {
            return Ok(reduced);
        };
        if args.len() != f.params.len() {
            return Ok(reduced);
        }
        let mut subst: Params = f
            .params
            .iter()
            .zip(&args)
            .map(|((x, _), a)| (x.clone(), (*a).clone()))
            .collect();
        let body = match &f.body {
            Body::Return(t) => t,
            Body::Match(i, branches) if f.params[*i].1 == name("Nat") => {
                let previous = match args[*i] {
                    Num(0) => None,
                    Num(n) => Some(Num(n - 1)),
                    Op('+', n, one) if **one == Num(1) => Some(*n.clone()),
                    _ => return Ok(reduced),
                };
                if let Some(value) = previous {
                    let step = &branches["succ"];
                    subst.push((step.fields[0].clone(), value));
                    &step.value
                } else {
                    &branches["zero"].value
                }
            }
            Body::Match(i, branches) => {
                let (Name(tag), fields) = args[*i].args() else {
                    return Ok(reduced);
                };
                let Some(branch) = branches.get(tag) else {
                    return Ok(reduced);
                };
                subst.extend(
                    branch
                        .fields
                        .iter()
                        .cloned()
                        .zip(fields.into_iter().cloned()),
                );
                &branch.value
            }
        };
        // Open arguments may not determine their universe during reduction.
        // Leave those calls opaque instead of using a declaration's rigid level.
        if self
            .types
            .iter()
            .any(|(n, ty)| *ty == name("#level") && body.contains(n))
        {
            let mut levels = Params::new();
            for ((_, domain), arg) in f.params.iter().zip(args) {
                if self
                    .infer_level(&Context::default(), domain, arg, &mut levels)
                    .is_err()
                {
                    return Ok(reduced);
                }
            }
            subst.extend(levels);
        }
        rec(&instantiate(body, &subst), fuel)
    }

    pub(super) fn query(&self, text: &str, types: bool) -> Result<String> {
        let t = self.term(&Context::default(), text, None)?;
        let ty = self.infer(&Context::default(), &t)?;
        if types {
            Ok(format!("{text} : {}", self.normal(&ty)?))
        } else {
            Ok(self.normal(&t)?.to_string())
        }
    }
}

// Match only terms in the current scope. Descending under a binder
// would allow a local name to escape.
fn occurs(part: &Term, whole: &Term) -> bool {
    part.same(whole)
        || match whole {
            App(a, b) | Pair(a, b) | Op(_, a, b) => occurs(part, a) || occurs(part, b),
            Field(a, _) => occurs(part, a),
            _ => false,
        }
}

// Simultaneous substitution: a caller's argument may use the same name as
// another formal. Internal names cannot be spelled in a source expression.
fn instantiate(t: &Term, values: &Params) -> Term {
    let mut result = t.clone();
    for (i, (x, _)) in values.iter().enumerate() {
        result = result.sub(x, &name(&format!("#arg{i}")))
    }
    for (i, (_, v)) in values.iter().enumerate() {
        result = result.sub(&format!("#arg{i}"), v)
    }
    result
}
