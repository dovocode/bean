//! Fill omitted arguments before type checking. Only explicit terms reach
//! the normalizer, termination checker, and proof rules.
mod sizes;
use super::*;
use crate::certify::Budget;

const HOLE: &str = "#domain";

impl Checker {
    pub(super) fn term(&self, ctx: &Context, text: &str, expected: Option<&Term>) -> Result<Term> {
        self.elaborate(ctx, &parse(text)?, expected)
    }

    pub(super) fn elaborate(
        &self,
        ctx: &Context,
        term: &Term,
        expected: Option<&Term>,
    ) -> Result<Term> {
        if !term.contains(HOLE)
            && !term.contains("#explicit")
            && !self.implicit.keys().any(|id| term.contains(id))
        {
            return Ok(term.clone());
        }
        let plain = |t| self.elaborate(ctx, t, None);
        match term {
            App(..) => {
                let (head, args) = term.args();
                let (mut call, implicit, args) = match head {
                    Name(marker) if marker == "#explicit" => {
                        let Some((Name(id), rest)) = args.split_first() else {
                            return Err("expected a function after 'explicit'".into());
                        };
                        let count = self
                            .implicit
                            .get(id)
                            .ok_or_else(|| format!("'{id}' has no inferred arguments"))?;
                        if rest.len() < *count {
                            return Err(format!("supply all {count} inferred arguments to '{id}'"));
                        }
                        (name(id), 0, rest)
                    }
                    Name(id) => (
                        head.clone(),
                        self.implicit.get(id).copied().unwrap_or(0),
                        args.as_slice(),
                    ),
                    _ => (plain(head)?, 0, args.as_slice()),
                };
                // A later argument can determine the type of an earlier lambda.
                let values = args
                    .iter()
                    .map(|&arg| {
                        if arg.contains(HOLE) && !matches!(arg, App(..)) {
                            Ok(None)
                        } else {
                            plain(arg).map(Some)
                        }
                    })
                    .collect::<Result<Vec<_>>>()?;
                if implicit != 0 {
                    let signature = self.infer(ctx, &call)?;
                    for arg in
                        self.inferred_args(ctx, &signature, implicit, args, &values, expected)?
                    {
                        call = call.app(arg);
                    }
                }
                for (&raw, value) in args.iter().zip(values) {
                    let arg = if let Some(value) = value {
                        value
                    } else {
                        let Bind(All, _, domain, _) = self.normal(&self.infer(ctx, &call)?)? else {
                            return Err(format!("expected a function, got {call}"));
                        };
                        self.elaborate(ctx, raw, Some(&domain))?
                    };
                    call = call.app(arg);
                }
                Ok(call)
            }
            Bind(kind, x, domain, body) => {
                let signature = if *kind == Lambda {
                    expected.map(|ty| self.normal(ty)).transpose()?
                } else {
                    None
                };
                let (param, result) = match signature {
                    Some(Bind(All, formal, a, b)) => (Some(*a), Some(b.sub(&formal, &name(x)))),
                    _ => (None, None),
                };
                let domain = if **domain == name(HOLE) {
                    param.ok_or_else(|| {
                        format!("cannot infer the type of '{x}'. Write 'fun {x}: TYPE => ...'")
                    })?
                } else {
                    plain(domain)?
                };
                let mut local = ctx.clone();
                if x != "_" {
                    self.extend(&mut local, x, domain.clone())?;
                }
                let body = self.elaborate(&local, body, result.as_ref())?;
                Ok(bind(*kind, x, domain, body))
            }
            Pair(a, b) => {
                let signature = expected.map(|t| self.normal(t)).transpose()?;
                let (left, ty) = match signature {
                    Some(Bind(Sigma, x, domain, body)) => {
                        let left = self.elaborate(ctx, a, Some(&domain))?;
                        let ty = body.sub(&x, &left);
                        (left, Some(ty))
                    }
                    _ => (plain(a)?, None),
                };
                Ok(Pair(
                    Box::new(left),
                    Box::new(self.elaborate(ctx, b, ty.as_ref())?),
                ))
            }
            Op(k, a, b) => {
                let left = plain(a)?;
                let ty = if matches!(k, '=' | '≠') && b.contains(HOLE) {
                    Some(self.infer(ctx, &left)?)
                } else {
                    None
                };
                Ok(op(*k, left, self.elaborate(ctx, b, ty.as_ref())?))
            }
            Field(a, i) => Ok(Field(Box::new(plain(a)?), *i)),
            _ => Ok(term.clone()),
        }
    }

    fn inferred_args(
        &self,
        ctx: &Context,
        signature: &Term,
        count: usize,
        raw: &[&Term],
        args: &[Option<Term>],
        expected: Option<&Term>,
    ) -> Result<Vec<Term>> {
        // Keep unknowns separate from caller names, even on recursive calls.
        let mut signature = signature.clone();
        let mut unknowns = Vec::new();
        for index in 0..count {
            let Bind(All, x, domain, body) = signature else {
                return Err("invalid inferred parameter".into());
            };
            let id = format!("#implicit{index}");
            signature = body.sub(&x, &name(&id));
            unknowns.push((x, id, *domain));
        }

        // Solve in rounds. An argument at the end of a call may determine
        // the input of a callback that reveals a second unknown.
        let mut solved = Params::new();
        while solved.len() < count {
            let mut evidence = Vec::new();
            let mut rest = instantiate(&signature, &solved);
            for (&source, value) in raw.iter().zip(args) {
                let Bind(All, formal, domain, body) = rest else {
                    break;
                };
                let value = value
                    .clone()
                    .or_else(|| self.elaborate(ctx, source, Some(&domain)).ok());
                if let Some(value) = value {
                    if let Ok(actual) = self.infer(ctx, &value) {
                        evidence.push((*domain, actual));
                    }
                    rest = body.sub(&formal, &value);
                } else {
                    rest = *body;
                }
            }
            if let Some(result) = expected {
                evidence.push((rest, result.clone()));
            }
            // Resolve independent indices before guessing a family. In
            // Size n = Fin 2, the 2 alone tells us neither Size nor n.
            let previous = solved.len();
            let mut independent = Vec::new();
            if count - previous > 1 {
                independent.extend(
                    evidence
                        .iter()
                        .filter(|(pattern, _)| {
                            unknowns
                                .iter()
                                .filter(|(_, key, _)| pattern.contains(key))
                                .count()
                                == 1
                        })
                        .cloned(),
                );
            }
            for (only_indices, equations) in [(true, &independent), (false, &evidence)] {
                if equations.is_empty() {
                    continue;
                }
                for (_, id, domain) in &unknowns {
                    if solved.iter().any(|(key, _)| key == id) {
                        continue;
                    }
                    let ty = instantiate(domain, &solved);
                    if only_indices && matches!(ty, Bind(All, ..)) {
                        continue;
                    }
                    let mut budget = self.options.budget();
                    let candidate =
                        self.solve_argument(id, &ty, equations, &solved, &unknowns, &mut budget)?;
                    budget.check_time("inference")?;
                    if let Some(value) = candidate {
                        solved.push((id.clone(), value));
                    }
                }
                if previous != solved.len() {
                    break;
                }
            }
            if previous == solved.len() {
                break;
            }
        }
        unknowns
            .into_iter()
            .map(|(x, id, _)| {
                solved
                    .iter()
                    .find(|(key, _)| key == &id)
                    .map(|(_, t)| t.clone())
                    .ok_or_else(|| {
                        format!("inconclusive: cannot infer '{x}' from the arguments or expected result")
                    })
            })
            .collect()
    }

    fn solve_argument(
        &self,
        id: &str,
        ty: &Term,
        evidence: &[(Term, Term)],
        solved: &Params,
        unknowns: &[(String, String, Term)],
        budget: &mut Budget,
    ) -> Result<Option<Term>> {
        let unresolved = |t: &Term| unknowns.iter().any(|(_, key, _)| t.contains(key));
        // A non-pattern equation can have several solutions. For
        // example, F 0 = Fin 1 can describe a constant family or
        // one that varies with the index. Check all ready equations.
        let consistent = |candidate: &Term| {
            let mut trial = solved.clone();
            trial.push((id.to_owned(), candidate.clone()));
            evidence
                .iter()
                .filter(|(p, _)| p.contains(id))
                .all(|(p, t)| {
                    let p = instantiate(p, &trial);
                    unresolved(&p) || self.equal(&p, t).is_ok()
                })
        };
        for (pattern, actual) in evidence {
            let Some(primary) = argument_for(id, ty, pattern, actual) else {
                continue;
            };
            if unresolved(&primary) {
                continue;
            }
            if !matches!(ty, Bind(All, ..)) {
                return Ok(Some(primary));
            }
            budget.attempt("inference")?;
            if consistent(&primary) {
                return Ok(Some(primary));
            }
            budget.attempt("inference")?;
            if let Some(constant) = match_argument(id, ty, pattern, actual, Some(&[])) {
                if !unresolved(&constant) && consistent(&constant) {
                    return Ok(Some(constant));
                }
            }
        }
        // Compare all observations before enumerating subsets of a wide call.
        if let Some(candidate) = family_from_calls(self, id, ty, evidence, budget) {
            budget.attempt("inference")?;
            if !unresolved(&candidate) && consistent(&candidate) {
                return Ok(Some(candidate));
            }
        }
        let mut arity = 0;
        let mut result = ty;
        while let Bind(All, _, _, body) = result {
            arity += 1;
            result = body;
        }
        for (pattern, actual) in evidence {
            if !pattern.contains(id) {
                continue;
            }
            let mut slots = Vec::new();
            while next_subset(&mut slots, arity) {
                budget.attempt("inference")?;
                if let Some(term) = match_argument(id, ty, pattern, actual, Some(&slots)) {
                    if !unresolved(&term) && consistent(&term) {
                        return Ok(Some(term));
                    }
                }
            }
        }
        // A declared function can solve equations outside the arithmetic
        // templates. Do not select one by declaration order on a tie.
        if matches!(ty, Bind(All, ..))
            && evidence.iter().any(|(p, _)| {
                p.contains(id)
                    && !unknowns
                        .iter()
                        .any(|(_, key, _)| key != id && p.contains(key))
            })
        {
            let mut found = None;
            for function in self.functions.keys() {
                if self.equal(&self.types[function], ty).is_err() {
                    continue;
                }
                budget.attempt("inference")?;
                let candidate = name(function);
                if consistent(&candidate) {
                    if found.is_some() {
                        return Err(
                            "inconclusive: several functions match. Use 'explicit' to choose one"
                                .into(),
                        );
                    }
                    found = Some(candidate);
                }
            }
            return Ok(found);
        }
        Ok(None)
    }
}

// Visit every single argument, then pairs and so on.
// A late argument costs linear work to try, regardless of machine word size.
fn next_subset(slots: &mut Vec<usize>, arity: usize) -> bool {
    let count = slots.len();
    for i in (0..count).rev() {
        if slots[i] < arity - count + i {
            let first = slots[i] + 1;
            for (offset, slot) in slots[i..].iter_mut().enumerate() {
                *slot = first + offset;
            }
            return true;
        }
    }
    if count == arity {
        return false;
    }
    slots.clear();
    slots.extend(0..=count);
    true
}

// Abstract the arguments of a flexible head over the other side of the
// equation. A permutation or subset of distinct bound variables is a
// higher-order pattern. For a compound argument, try exact subterm abstraction.
// The ordinary type checker must validate the entire instantiated call.
fn abstract_over(
    domain: &Term,
    args: &[&Term],
    target: &Term,
    slots: Option<&[usize]>,
) -> Option<Term> {
    let mut ty = domain.clone();
    let mut result = target.clone();
    let mut params = Vec::new();
    for (i, arg) in args.iter().enumerate() {
        let Bind(All, formal, input, body) = ty else {
            return None;
        };
        let local = format!("#slot{i}");
        ty = body.sub(&formal, &name(&local));
        if slots.is_none_or(|selected| selected.contains(&i)) {
            result = result.replace(arg, &name(&local));
        }
        params.push((local, input));
    }
    for (x, input) in params.into_iter().rev() {
        result = bind(Lambda, &x, *input, result);
    }
    Some(result)
}

pub(super) fn argument_for(x: &str, domain: &Term, pattern: &Term, target: &Term) -> Option<Term> {
    match_argument(x, domain, pattern, target, None)
}

fn match_argument(
    x: &str,
    domain: &Term,
    pattern: &Term,
    target: &Term,
    slots: Option<&[usize]>,
) -> Option<Term> {
    fn visit(
        x: &str,
        domain: &Term,
        pattern: &Term,
        target: &Term,
        depth: usize,
        slots: Option<&[usize]>,
    ) -> Option<Term> {
        let (head, args) = pattern.args();
        if matches!(head, Name(n) if n == x) {
            // Prefer a direct head match when both sides already use the same arguments.
            let (other, actual) = target.args();
            if slots.is_none() && args == actual {
                return Some(other.clone());
            }
            return abstract_over(domain, &args, target, slots);
        }
        let descend = |a, b| visit(x, domain, a, b, depth, slots);
        match (pattern, target) {
            (Bind(k, var, a, body), Bind(l, local, b, result)) if k == l => {
                if let Some(value) = descend(a, b) {
                    return Some(value);
                }
                if var == x {
                    return None;
                }
                // Alpha-rename the binders together. Reject a solution that
                // would refer to a variable outside its original scope.
                let fresh = format!("#scope{depth}");
                let left = body.sub(var, &name(&fresh));
                let right = result.sub(local, &name(&fresh));
                visit(x, domain, &left, &right, depth + 1, slots).filter(|t| !t.contains(&fresh))
            }
            (App(a, b), App(c, d)) | (Pair(a, b), Pair(c, d)) => {
                descend(a, c).or_else(|| descend(b, d))
            }
            (Op('+', a, b), Num(total)) => match (&**a, &**b) {
                (Name(n), Num(offset)) | (Num(offset), Name(n)) if n == x => {
                    total.checked_sub(*offset).map(Num)
                }
                _ => None,
            },
            (Op(k, a, b), Op(l, c, d)) if k == l => descend(a, c).or_else(|| descend(b, d)),
            (Field(a, i), Field(b, j)) if i == j => descend(a, b),
            _ => None,
        }
    }
    visit(x, domain, pattern, target, 0, slots)
}

// Compare applications together. With Row Nat = Record Nat Nat and
// Row T = Record T Nat, only the first position follows the argument.
fn family_from_calls(
    checker: &Checker,
    id: &str,
    ty: &Term,
    evidence: &[(Term, Term)],
    budget: &mut Budget,
) -> Option<Term> {
    let mut result = ty.clone();
    let mut params = Vec::new();
    while let Bind(All, x, input, body) = result {
        let slot = format!("#slot{}", params.len());
        result = body.sub(&x, &name(&slot));
        params.push((slot, *input));
    }
    if params.is_empty() {
        return None;
    }
    let mut inputs = Vec::new();
    let mut outputs = Vec::new();
    // One container can hold several observations of the same family.
    let mut scopes = 0;
    let mut pending = evidence.to_vec();
    while let Some((pattern, actual)) = pending.pop() {
        let (head, args) = pattern.args();
        if *head == name(id) && args.len() == params.len() {
            inputs.push(
                args.into_iter()
                    .map(|a| checker.normal(a))
                    .collect::<Result<Vec<_>>>()
                    .ok()?,
            );
            outputs.push(checker.normal(&actual).ok()?);
            continue;
        }
        // Each callback has its own local input, even if several use
        // the same name. Only a family argument can carry that input out.
        match (pattern, actual) {
            (Bind(k, x, a, b), Bind(l, y, c, d)) if k == l => {
                let local = name(&format!("#scope{scopes}"));
                scopes += 1;
                pending.push((*a, *c));
                pending.push((b.sub(&x, &local), d.sub(&y, &local)));
            }
            (App(a, b), App(c, d)) | (Pair(a, b), Pair(c, d)) => {
                pending.push((*a, *c));
                pending.push((*b, *d));
            }
            _ => {}
        }
    }
    if outputs.len() < 2 {
        return None;
    }
    // Extra columns can make a previously determined numeric fit ambiguous.
    // Try the original inputs first.
    let outputs = outputs.iter().collect::<Vec<_>>();
    let mut family = generalize(&inputs, &outputs, budget, 0)
        .or_else(|| generalize_callbacks(checker, &params, &mut inputs, &outputs, budget))?;
    if (0..scopes).any(|i| family.contains(&format!("#scope{i}"))) {
        return None;
    }
    for (slot, domain) in params.into_iter().rev() {
        family = bind(Lambda, &slot, domain, family);
    }
    Some(family)
}

// Compare the result of applying each callback to a compatible argument
// across all observations. The inferred body must use the actual call.
fn generalize_callbacks(
    checker: &Checker,
    params: &Params,
    inputs: &mut [Vec<Term>],
    outputs: &[&Term],
    budget: &mut Budget,
) -> Option<Term> {
    let mut calls = Vec::new();
    let mut columns: Vec<_> = params.iter().map(|(x, ty)| (name(x), ty.clone())).collect();
    let mut arguments: Vec<_> = (0..params.len()).collect();
    let mut start = 0;
    // Each round uses at least one new column. A curried callback can
    // receive another argument, and its result can feed another callback.
    loop {
        let end = columns.len();
        let mut next_arguments = vec![];
        for i in 0..end {
            let (function, Bind(All, formal, domain, body)) = columns[i].clone() else {
                continue;
            };
            for &j in &arguments {
                if i < start && j < start {
                    continue;
                }
                let (arg, input) = &columns[j];
                if checker.equal(&domain, input).is_err() {
                    continue;
                }
                budget.attempt("inference").ok()?;
                let values = inputs
                    .iter()
                    .map(|row| checker.normal(&row[i].clone().app(row[j].clone())))
                    .collect::<Result<Vec<_>>>();
                let Ok(values) = values else { continue };
                let result = body.sub(&formal, arg);
                if columns.iter().enumerate().any(|(k, (_, ty))| {
                    ty.same(&result) && inputs.iter().zip(&values).all(|(row, v)| row[k].same(v))
                }) {
                    continue;
                }
                // Feeding every computed value back as an argument can
                // generate an endless chain such as f (f (f ...)).
                let column = columns.len();
                if values.iter().zip(outputs).all(|(v, out)| occurs(v, out)) {
                    next_arguments.push(column);
                }
                let call = function.clone().app(arg.clone());
                calls.push((format!("#slot{column}"), call.clone()));
                columns.push((call, result));
                for (row, value) in inputs.iter_mut().zip(values) {
                    row.push(value);
                }
            }
        }
        if columns.len() == end {
            break;
        }
        if let Some(body) = generalize(inputs, outputs, budget, 0) {
            return Some(instantiate(&body, &calls));
        }
        arguments.extend(next_arguments);
        start = end;
    }
    None
}

fn generalize(
    inputs: &[Vec<Term>],
    outputs: &[&Term],
    budget: &Budget,
    depth: usize,
) -> Option<Term> {
    let first = outputs[0];
    if outputs.iter().all(|t| first.same(t)) {
        return Some(first.clone());
    }
    for i in 0..inputs[0].len() {
        if inputs
            .iter()
            .zip(outputs)
            .all(|(row, output)| row[i].same(output))
        {
            return Some(name(&format!("#slot{i}")));
        }
    }
    if matches!(first, Num(_)) {
        return sizes::fit(inputs, outputs, budget);
    }
    if let Bind(kind, ..) = first {
        // Compare dependent results under the same local name, distinct
        // from the family parameters and from enclosing binders.
        let local = format!("#bound{depth}");
        let mut domains = Vec::new();
        let mut bodies = Vec::new();
        for output in outputs {
            let Bind(k, x, domain, body) = output else {
                return None;
            };
            if k != kind {
                return None;
            }
            domains.push(domain.as_ref());
            bodies.push(body.sub(x, &name(&local)));
        }
        let domain = generalize(inputs, &domains, budget, depth)?;
        let bodies = bodies.iter().collect::<Vec<_>>();
        let body = generalize(inputs, &bodies, budget, depth + 1)?;
        return Some(bind(*kind, &local, domain, body));
    }
    let mut left = Vec::new();
    let mut right = Vec::new();
    for t in outputs {
        let (a, b) = match (first, t) {
            (App(..), App(a, b)) | (Pair(..), Pair(a, b)) => (a, b),
            (Op(k, ..), Op(l, a, b)) if k == l => (a, b),
            _ => return None,
        };
        left.push(a.as_ref());
        right.push(b.as_ref());
    }
    let a = generalize(inputs, &left, budget, depth)?;
    let b = generalize(inputs, &right, budget, depth)?;
    Some(match first {
        App(..) => a.app(b),
        Pair(..) => Pair(Box::new(a), Box::new(b)),
        Op(k, ..) => op(*k, a, b),
        _ => unreachable!(),
    })
}
