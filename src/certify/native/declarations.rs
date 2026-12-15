use super::*;
use crate::certify::Plugin;

fn signature(text: &str) -> Result<(&str, Vec<&str>, &str)> {
    let end = text
        .find([' ', ':', '('])
        .ok_or("missing declaration type")?;
    let id = &text[..end];
    identifier(id)?;
    let mut rest = text[end..].trim_start();
    let mut fields = vec![];
    while let Some(t) = rest.strip_prefix('(') {
        let (field, tail) =
            crate::certify::theory::split_outer(t, ")").ok_or("missing ')' in constructor")?;
        fields.push(field);
        rest = tail.trim_start();
    }
    Ok((
        id,
        fields,
        rest.strip_prefix(':').ok_or("expected ':'")?.trim(),
    ))
}

#[derive(Default)]
pub(crate) struct LawReport {
    pub verified: usize,
    pub unverified: usize,
    pub disproved: usize,
    pub details: Vec<String>,
}

struct Reporter<'a> {
    report: LawReport,
    locate: &'a dyn Fn(String) -> String,
}

impl Reporter<'_> {
    fn record(
        &mut self,
        id: &str,
        line: usize,
        outcome: std::result::Result<(), proof::ProofFailure>,
    ) {
        use proof::ProofFailure::*;
        let report = &mut self.report;
        let (status, reason) = match outcome {
            Ok(()) => {
                report.verified += 1;
                report.details.push(format!("verified {id}"));
                return;
            }
            Err(Unverified(reason)) => {
                report.unverified += 1;
                ("unverified", reason)
            }
            Err(Disproved(reason)) => {
                report.disproved += 1;
                ("disproved", reason)
            }
        };
        let diagnostic = if reason.starts_with("line ") {
            reason
        } else {
            format!("line {line}: {reason}")
        };
        let located = (self.locate)(diagnostic);
        report.details.push(format!("{status} {id}\n  {located}"));
    }
}

impl Checker {
    fn new(show: bool, options: &super::super::TheoryOptions) -> Self {
        Self {
            show,
            options: options.clone(),
            ..Self::default()
        }
    }

    pub(in crate::certify) fn load(
        lines: &[Line<'_>],
        require_law: bool,
        show: bool,
        options: &super::super::TheoryOptions,
    ) -> Result<Self> {
        let mut checker = Self::new(show, options);
        checker.declarations(lines, None)?;
        if require_law && checker.laws.is_empty() {
            return Err("add a law to check".into());
        }
        Ok(checker)
    }

    pub(in crate::certify) fn report(
        lines: &[Line<'_>],
        show: bool,
        options: &super::super::TheoryOptions,
        locate: &dyn Fn(String) -> String,
    ) -> Result<LawReport> {
        let mut checker = Self::new(show, options);
        let mut reporter = Reporter {
            report: LawReport::default(),
            locate,
        };
        checker.declarations(lines, Some(&mut reporter))?;
        if reporter.report.details.is_empty() {
            return Err("add a law to check".into());
        }
        // Never expose a partial checker to an exporter.
        Ok(reporter.report)
    }

    fn declarations(
        &mut self,
        lines: &[Line<'_>],
        mut reporter: Option<&mut Reporter<'_>>,
    ) -> Result<()> {
        let mut rest = lines;
        while let Some((header, tail)) = rest.split_first() {
            let end = tail
                .iter()
                .position(|l| l.indent <= 2)
                .unwrap_or(tail.len());
            let (body, next) = tail.split_at(end);
            rest = next;
            let (kind, id) = header.after(2, "")?.split_once(' ').ok_or("missing name")?;
            let result = match kind {
                "universe" if body.is_empty() => self.declare(id, name("#level")),
                "helper" => {
                    let mut source = format!("helper {id}\n");
                    for line in body {
                        source.push_str(&format!(
                            "{:width$}{}\n",
                            "",
                            line.text,
                            width = line.indent - 2
                        ));
                    }
                    self.options.add_plugin(id, Plugin::Bean(source.into()))
                }
                "function" => self.function(id, body),
                "law" => {
                    // Only law() can publish a fact, after all its goals close.
                    let outcome = self.law(id, body);
                    if let Some(reporter) = &mut reporter {
                        reporter.record(id, header.number, outcome);
                        reporter.report.details.append(&mut self.trace);
                        self.searches.clear();
                        Ok(())
                    } else {
                        outcome.map_err(proof::ProofFailure::message)
                    }
                }
                "data" | "proposition" | "coinductive" => self.family(kind, id, body),
                _ => Err(format!("unknown declaration '{kind}'")),
            };
            result.map_err(|e| format!("line {} ({id}): {e}", header.number))?;
        }
        Ok(())
    }

    pub(super) fn declare(&mut self, id: &str, ty: Term) -> Result<()> {
        identifier(id)?;
        self.extend(&mut Context::default(), id, ty.clone())?;
        self.types.insert(id.into(), ty);
        Ok(())
    }

    fn family(&mut self, kind: &str, text: &str, lines: &[Line<'_>]) -> Result<()> {
        let (id, params, result) = signature(text)?;
        if lines.is_empty() {
            return Err("expected at least one constructor".into());
        }
        let mut scope = Context::default();
        for p in params {
            self.parameter(&mut scope, p)?;
        }
        let ty = self.term(&scope, result, None)?;
        self.sort(&scope, &ty)?;
        let mut sort = &ty;
        let mut index_count = 0;
        while let Bind(All, _, _, body) = sort {
            index_count += 1;
            sort = body;
        }
        let limit = if kind == "data" {
            Some(self.level(sort)?)
        } else {
            self.equal(sort, &name("Prop"))?;
            None
        };
        self.declare(id, scope.signature(ty.clone()))?;
        let mut constructors = vec![];
        let head = scope
            .0
            .iter()
            .fold(name(id), |head, (x, _)| head.app(name(x)));
        // A recursive field must preserve all type parameters. Only indices vary.
        let indices = |t: &Term| -> Result<Vec<Term>> {
            let (family, args) = t.args();
            if *family != name(id)
                || args.len() != scope.0.len() + index_count
                || scope
                    .0
                    .iter()
                    .zip(&args)
                    .any(|((x, _), arg)| **arg != name(x))
                || args[scope.0.len()..].iter().any(|arg| arg.contains(id))
            {
                return Err(format!("expected {head} with {index_count} indices"));
            }
            Ok(args.into_iter().skip(scope.0.len()).cloned().collect())
        };
        for l in lines {
            let (tag, fields, res) = signature(l.after(4, "")?)?;
            let tag = format!("{id}.{tag}");
            if constructors.iter().any(|k: &Constructor| k.tag == tag) {
                return Err("duplicate constructor".into());
            }
            let mut ctx = scope.clone();
            for f in fields {
                self.parameter(&mut ctx, f)?;
                let (_, ty) = ctx.0.last().unwrap();
                // Only direct, strictly positive recursion at the same parameters.
                if ty.contains(id) && indices(ty).is_err() {
                    return Err("recursive fields must be direct children".into());
                }
                if let (Some(level), Some(max)) = (self.sort(&ctx, ty)?, &limit) {
                    if max.clone().join(level) != *max {
                        return Err("constructor field exceeds family universe".into());
                    }
                }
            }
            let res = self.term(&ctx, res, Some(sort))?;
            self.check(&ctx, &res, sort)?;
            let indices = indices(&res)?;
            let fields = ctx.0.split_off(scope.0.len());
            constructors.push(Constructor {
                tag,
                fields,
                indices,
            });
        }
        let coinductive = kind == "coinductive";
        if coinductive {
            let [ctor] = constructors.as_slice() else {
                return Err("expected one guarded constructor".into());
            };
            if !scope.0.is_empty() || index_count == 0 || ctor.fields.len() <= index_count {
                return Err("expected state variables followed by a guarded step".into());
            }
            let (state, obligations) = ctor.fields.split_at(index_count);
            for ((x, _), index) in state.iter().zip(&ctor.indices) {
                if *index != name(x) {
                    return Err("return the state variables in declaration order".into());
                }
            }
            // Each guard or successor must depend on the state alone.
            let ctx = Context(state.to_vec());
            for (_, claim) in obligations {
                self.check(&ctx, claim, &name("Prop"))?;
            }
            if !obligations.iter().any(|(_, claim)| claim.args().0 == &head) {
                return Err("expected a recursive step".into());
            }
        }
        self.families.insert(
            id.into(),
            Family {
                params: scope.0,
                index_count,
                constructors,
                coinductive,
            },
        );
        Ok(())
    }

    fn function(&mut self, id: &str, lines: &[Line<'_>]) -> Result<()> {
        let mut c = Context::default();
        let mut iter = lines.iter().peekable();
        while let Some(l) = iter.next_if(|l| l.text.starts_with("infer ")) {
            self.parameter(&mut c, l.after(4, "infer ")?)?;
        }
        let inferred = c.0.len();
        while let Some(l) = iter.next_if(|l| l.text.starts_with("takes ")) {
            self.parameter(&mut c, l.after(4, "takes ")?)?
        }
        if inferred > 0 {
            if inferred == c.0.len() {
                return Err("give at least one explicit 'takes' argument after 'infer'".into());
            }
            self.implicit.insert(id.into(), inferred);
        }
        let ty = self.term(
            &c,
            iter.next()
                .ok_or("missing return type")?
                .after(4, "returns ")?,
            None,
        )?;
        self.sort(&c, &ty)?;
        let value = iter.next().ok_or("missing return value")?.after(4, "")?;
        if c.get(id).is_some() {
            return Err("function shadows a parameter".into());
        }
        let body = if let Some(subject) = value.strip_prefix("match ") {
            let i =
                c.0.iter()
                    .position(|(n, _)| n == subject)
                    .ok_or("match a parameter")?;
            let (Name(f), args) = c.0[i].1.args() else {
                return Err("expected a data family".into());
            };
            let naturals;
            let data = if f == "Nat" {
                naturals = natural_patterns();
                &naturals
            } else {
                self.families.get(f).ok_or("unknown data family")?
            };
            let (params, indices) = data.arguments(&args)?;
            if data.coinductive || self.sort(&c, &c.0[i].1)?.is_none() {
                return Err("match requires inductive data".into());
            }
            let mut branches = BTreeMap::new();
            for l in iter {
                let (pattern, rhs) = l
                    .after(6, "")?
                    .split_once(" => ")
                    .ok_or("expected 'Constructor fields => value'")?;
                let (tag, words) = crate::certify::pattern_parts(pattern)?;
                let k = data
                    .constructors
                    .iter()
                    .find(|k| k.tag == tag)
                    .ok_or("unknown branch")?;
                let fields: Vec<_> = words
                    .enumerate()
                    .map(|(j, w)| {
                        if w == "_" {
                            format!("#unused{j}")
                        } else {
                            w.to_string()
                        }
                    })
                    .collect();
                if fields.len() != k.fields.len() {
                    return Err(format!("wrong field count for {tag}"));
                }
                let mut local = c.clone();
                let mut sub = self.family_params(&c, data, params)?;
                let mut smaller = vec![];
                for ((formal, t), x) in k.fields.iter().zip(&fields) {
                    if x == id {
                        return Err("field shadows function".into());
                    }
                    if t.args().0 == &name(f) {
                        smaller.push(x.clone())
                    }
                    self.extend(&mut local, x, instantiate(t, &sub))?;
                    sub.push((formal.clone(), name(x)));
                }
                let term = parse(rhs)?;
                if term.contains(id) {
                    self.extend(&mut local, id, c.signature(ty.clone()))?;
                }
                // Matching a constructor determines the variable indices of
                // the input. Check this branch at those same output indices.
                let mut refinement = Params::new();
                if f == "Nat" {
                    let value = match fields.as_slice() {
                        [] => Num(0),
                        [previous] => op('+', name(previous), Num(1)),
                        _ => unreachable!(),
                    };
                    refinement.push((subject.to_string(), value));
                }
                for (index, value) in indices.iter().zip(&k.indices) {
                    if let Name(x) = index {
                        if c.get(x).is_some()
                            && !params.iter().any(|p| p.contains(x))
                            && !refinement.iter().any(|(n, _)| n == x)
                        {
                            refinement.push((x.clone(), instantiate(value, &sub)));
                        }
                    }
                }
                for (_, t) in &mut local.0 {
                    *t = instantiate(t, &refinement);
                }
                let term = self.elaborate(&local, &term, Some(&instantiate(&ty, &refinement)))?;
                smaller_calls(&term, id, i, &smaller)?;
                self.check(
                    &local,
                    &instantiate(&term, &refinement),
                    &instantiate(&ty, &refinement),
                )?;
                if branches
                    .insert(
                        tag.into(),
                        Branch {
                            fields,
                            value: term,
                        },
                    )
                    .is_some()
                {
                    return Err("duplicate match case".into());
                }
            }
            for k in &data.constructors {
                if !branches.contains_key(&k.tag)
                    && !indices.iter().zip(&k.indices).any(|(a, b)| disjoint(a, b))
                {
                    return Err(format!("Missing cases: {}", k.tag));
                }
            }
            Body::Match(i, branches)
        } else {
            if iter.next().is_some() {
                return Err("expected one return value".into());
            }
            let value = self.term(&c, value, Some(&ty))?;
            self.check(&c, &value, &ty)?;
            Body::Return(value)
        };
        self.declare(id, c.signature(ty))?;
        self.functions
            .insert(id.into(), Function { params: c.0, body });
        Ok(())
    }
}

fn disjoint(a: &Term, b: &Term) -> bool {
    match (a, b) {
        (Num(x), Num(y)) => x != y,
        (Num(x), Op('+', _, n)) | (Op('+', _, n), Num(x)) => matches!(**n,Num(y) if y>*x),
        _ => false,
    }
}

fn smaller_calls(t: &Term, id: &str, i: usize, smaller: &[String]) -> Result<()> {
    let check = |t: &Term| smaller_calls(t, id, i, smaller);
    match t {
        App(..) => {
            let (head, args) = t.args();
            if head == &name(id) {
                if !matches!(args.get(i),Some(Name(x)) if smaller.contains(x)) {
                    return Err("recursive call must use a direct child".into());
                }
            } else {
                check(head)?
            }
            for a in args {
                check(a)?
            }
        }
        Name(x) if x == id => return Err("recursive reference must be applied".into()),
        Field(a, _) => check(a)?,
        Bind(_, _, a, b) | Op(_, a, b) | Pair(a, b) => {
            check(a)?;
            check(b)?
        }
        _ => (),
    }
    Ok(())
}
