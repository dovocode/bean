mod build;
mod combinations;
mod dependent_equality;
mod higher_order;
mod instances;
mod plugin;
mod search;
mod smtlib;
mod tautology;
mod witness;
use super::*;
use std::rc::Rc;

// A diagnostic from a tactic or a plugin cannot certify a counterexample.
#[derive(Debug)]
pub(in crate::certify) enum ProofFailure {
    Unverified(String),
    Disproved(String),
}

type ProofResult<T> = std::result::Result<T, ProofFailure>;

#[derive(Clone, Copy)]
enum Completion {
    ClosesGoal,
    MayLeaveGoals,
}

impl Completion {
    fn of_choice(header: &str) -> Option<Self> {
        match header {
            "first that works" => Some(Self::ClosesGoal),
            "first that applies" => Some(Self::MayLeaveGoals),
            _ => None,
        }
    }
}

impl From<String> for ProofFailure {
    fn from(reason: String) -> Self {
        Self::Unverified(reason)
    }
}

impl From<&str> for ProofFailure {
    fn from(reason: &str) -> Self {
        Self::Unverified(reason.into())
    }
}

impl ProofFailure {
    fn counterexample(values: String) -> Self {
        Self::Disproved(format!("law disproved\n  counterexample: {values}"))
    }

    fn context(self, explain: impl FnOnce(String) -> String) -> Self {
        match self {
            Self::Unverified(reason) => Self::Unverified(explain(reason)),
            Self::Disproved(reason) => Self::Disproved(explain(reason)),
        }
    }

    pub(super) fn message(self) -> String {
        match self {
            Self::Unverified(reason) | Self::Disproved(reason) => reason,
        }
    }
}

pub(super) enum ProofNote {
    CubicDescent,
    OrderedTriple,
    Ratio(u64),
}

#[derive(Clone)]
struct Goal {
    law: Rc<Term>,
    ctx: Context,
    target: Term,
    case: String,
}

impl Context {
    // Preserve the order of local dependencies for both generalization and substitution.
    fn extract(&mut self, x: &str) -> Result<Context> {
        identifier(x)?;
        if self.get(x).is_none() {
            return Err(format!("unknown local name '{x}'"));
        }
        let mut moved = Context::default();
        for (local, ty) in std::mem::take(&mut self.0) {
            if local == x || moved.0.iter().any(|(v, _)| ty.contains(v)) {
                moved.0.push((local, ty));
            } else {
                self.0.push((local, ty));
            }
        }
        Ok(moved)
    }
}

impl Goal {
    fn with(&self, target: Term) -> Self {
        Self {
            law: self.law.clone(),
            ctx: self.ctx.clone(),
            target,
            case: String::new(),
        }
    }
    fn clear(&mut self, x: &str) -> Result<()> {
        identifier(x)?;
        if self.ctx.get(x).is_none() {
            return Err(format!("unknown local name '{x}'"));
        }
        if self.target.contains(x) || self.ctx.0.iter().any(|(_, ty)| ty.contains(x)) {
            return Err(format!("cannot clear '{x}' while it is still in use"));
        }
        self.ctx.0.retain(|(n, _)| n != x);
        Ok(())
    }

    fn describe(&self) -> String {
        let mut lines: Vec<_> = self
            .ctx
            .0
            .iter()
            .map(|(x, ty)| format!("  {x} : {ty}"))
            .collect();
        if !self.case.is_empty() {
            lines.push(format!("case {}", self.case))
        }
        lines.push(format!("⊢ {}", self.target));
        lines.join("\n")
    }
}

impl Checker {
    pub(super) fn law(&mut self, id: &str, lines: &[Line<'_>]) -> ProofResult<()> {
        let mut ctx = Context::default();
        let mut it = lines.iter();
        while let Some(line) = it.as_slice().first().filter(|l| l.text.starts_with("infer ")) {
            self.parameter(&mut ctx, line.after(4, "infer ")?)?;
            it.next();
        }
        let inferred = ctx.0.len();
        let target = loop {
            let s = it.next().ok_or("missing 'then' claim")?.after(4, "")?;
            if let Some(t) = s.strip_prefix("then ") {
                break self.term(&ctx, t, Some(&name("Prop")))?;
            }
            self.parameter(
                &mut ctx,
                s.strip_prefix("for any ")
                    .or_else(|| s.strip_prefix("given "))
                    .ok_or("expected 'given', 'for any' or 'then'")?,
            )?;
        };
        self.check(&ctx, &target, &name("Prop"))?;
        if inferred > 0 && inferred == ctx.0.len() {
            return Err("give an explicit 'for any' or 'given' after 'infer'".into());
        }
        let sig = Rc::new(ctx.signature(target.clone()));
        self.steps(
            Goal {
                law: sig.clone(),
                ctx,
                target,
                case: String::new(),
            },
            it.as_slice(),
            4,
        )?;
        self.declare(id, Rc::unwrap_or_clone(sig))?;
        if inferred > 0 {
            self.implicit.insert(id.into(), inferred);
        }
        self.laws.push(id.to_owned());
        Ok(())
    }

    fn steps(&mut self, goal: Goal, lines: &[Line<'_>], indent: usize) -> ProofResult<()> {
        match self.run(goal, lines, indent)?.last() {
            Some(open) => Err(format!("unsolved goals\n{}", open.describe()).into()),
            None => Ok(()),
        }
    }

    // Run one alternative on a copy of the goal. A failed attempt leaves no
    // goal, trace line, recorded search or descent flag behind, even when
    // its first steps succeeded.
    fn attempt(
        &mut self,
        goal: &Goal,
        proof: &[Line<'_>],
        indent: usize,
        completion: Completion,
    ) -> ProofResult<std::result::Result<Vec<Goal>, String>> {
        let trace = self.trace.len();
        let searches = self.searches.len();
        let descent = self.used_descent;
        let result = self.run(goal.clone(), proof, indent).and_then(|open| {
            match (completion, open.last()) {
                (Completion::ClosesGoal, Some(left)) => {
                    Err(format!("unsolved goals\n{}", left.describe()).into())
                }
                _ => Ok(open),
            }
        });
        match result {
            Ok(open) => Ok(Ok(open)),
            // A refutation is checked against the original law, not this branch.
            Err(e @ ProofFailure::Disproved(_)) => Err(e),
            Err(ProofFailure::Unverified(why)) => {
                self.trace.truncate(trace);
                self.searches.truncate(searches);
                self.used_descent = descent;
                Ok(Err(why))
            }
        }
    }

    // Return the goals that the steps leave open, next goal last.
    fn run(&mut self, goal: Goal, mut lines: &[Line<'_>], indent: usize) -> ProofResult<Vec<Goal>> {
        for (i, line) in lines.iter().enumerate().filter(|(_, l)| l.indent == indent) {
            if super::super::starts_proof_block(line.text)
                && !lines.get(i + 1).is_some_and(|next| next.indent > indent)
            {
                return Err(format!(
                    "line {}: add a proof step under this case or intermediate claim",
                    line.number
                ).into());
            }
        }
        let mut pending = vec![goal];
        while let Some((line, rest)) = lines.split_first() {
            let mut g = pending
                .pop()
                .ok_or_else(|| format!("line {}: no remaining goals", line.number))?;
            let s = line.after(indent, "")?;
            lines = rest;
            if self.show {
                self.trace.push(g.describe());
            }
            let end = rest
                .iter()
                .position(|l| l.indent <= indent)
                .unwrap_or(rest.len());
            if !g.case.is_empty() && !s.starts_with("case ") {
                return Err(format!("expected case {}", g.case).into());
            }
            if let Some(header) = s.strip_prefix("case ") {
                if header.split_whitespace().next() != Some(g.case.as_str()) || g.case.is_empty() {
                    return Err(format!("expected case '{}', got '{header}'", g.case).into());
                }
                g.case.clear();
                self.steps(g, &rest[..end], indent + 2)?;
                lines = &rest[end..];
            } else if let Some(id) = s.strip_prefix("ask ") {
                self.ask(g, line, id)
                    .map_err(|e| e.context(|why| format!("line {} (ask {id}): {why}", line.number)))?;
            } else if s == "prove automatically" {
                self.automatic(g, line)?;
            } else if let Some(declared) = s.strip_prefix(crate::certify::tactics::FIND_INSTANCE) {
                let declared = declared.strip_prefix(" among").unwrap_or(declared);
                self.find_instance(g, line, declared)?;
            } else if s == "tautology" {
                self.tautology(g, line)?;
            } else if let Some(inputs) = s.strip_prefix(crate::certify::tactics::COMBINATIONS) {
                self.combinations(g, line, inputs)?;
            } else if s == "search" {
                self.search(g, line, &rest[..end])?;
                lines = &rest[end..];
            } else if let Some(completion) = Completion::of_choice(s) {
                let attempts = super::super::tactics::attempts(&rest[..end], indent + 2)?;
                let mut failures = Vec::new();
                let mut chosen = None;
                for proof in attempts {
                    match self.attempt(&g, proof, indent + 4, completion)? {
                        Ok(open) => {
                            chosen = Some(open);
                            break;
                        }
                        Err(why) => failures.push(why),
                    }
                }
                let Some(open) = chosen else {
                    let outcome = match completion {
                        Completion::ClosesGoal => "closed the goal",
                        Completion::MayLeaveGoals => "applied to the goal",
                    };
                    return Err(format!(
                        "line {}: no attempt {outcome}\n{}",
                        line.number,
                        failures.join("\n")
                    ).into());
                };
                pending.extend(open);
                lines = &rest[end..];
            } else if s == "if possible" {
                match self.attempt(&g, &rest[..end], indent + 2, Completion::MayLeaveGoals)? {
                    Ok(open) => pending.extend(open),
                    Err(_) => pending.push(g),
                }
                lines = &rest[end..];
            } else if s == "try" {
                return Err(format!(
                    "line {}: use 'try' under 'first that works' or 'first that applies'. \
                     Use 'if possible' for optional steps",
                    line.number
                ).into());
            } else if s == "all goals" {
                pending.push(g);
                while let Some(goal) = pending.pop() {
                    if !goal.case.is_empty() {
                        return Err(format!("expected case {}", goal.case).into());
                    }
                    self.steps(goal, &rest[..end], indent + 2)?;
                }
                lines = &rest[end..];
            } else if let Some(header) = s
                .strip_prefix("have ")
                .or_else(|| s.strip_prefix("suffices "))
            {
                let (x, claim) = header.split_once(':').ok_or("expected NAME: CLAIM")?;
                identifier(x.trim())?;
                let t = self.term(&g.ctx, claim, Some(&name("Prop")))?;
                self.check(&g.ctx, &t, &name("Prop"))?;
                let claim_goal = g.with(t.clone());
                self.extend(&mut g.ctx, x.trim(), t)?;
                // The claim is never in scope for its own proof.
                let (nested, later) = if s.starts_with("have ") {
                    (claim_goal, g)
                } else {
                    (g, claim_goal)
                };
                self.steps(nested, &rest[..end], indent + 2)?;
                pending.push(later);
                lines = &rest[end..];
            } else {
                let law = g.law.clone();
                let mut notes = Vec::new();
                let next = self.step(g, s, rest, indent, &mut notes).map_err(|error| {
                    let why = if matches!(s, "arithmetic" | "solve" | "decide" | "by descent") {
                        self.search_failure(&law, &error)
                    } else {
                        error.into()
                    };
                    why.context(|reason| format!("line {}: {reason}", line.number))
                })?;
                for note in notes {
                    if matches!(note, ProofNote::CubicDescent) {
                        self.used_descent = true;
                    }
                    if self.show {
                        match note {
                            ProofNote::CubicDescent => {
                                self.trace.push("  Infinite descent".into());
                                self.trace.extend(crate::prove::descent::STEPS.map(|s| format!("    {s}")));
                            }
                            ProofNote::OrderedTriple => self.trace.push(
                                "  All six input orders leave only nonnegative terms after substituting the gaps.".into(),
                            ),
                            ProofNote::Ratio(p) => self.trace.push(format!(
                                "  Divide out common factors. No nonzero remainder pair solves the equation modulo {p}."
                            )),
                        }
                    }
                }
                pending.extend(next.into_iter().rev());
            }
        }
        Ok(pending)
    }

    fn search_failure(&self, law: &Term, reason: &str) -> ProofFailure {
        match self.counterexample(law) {
            Some(values) => ProofFailure::counterexample(values),
            None => format!("inconclusive: {reason}").into(),
        }
    }

    fn step(
        &self,
        mut g: Goal,
        s: &str,
        rest: &[Line<'_>],
        indent: usize,
        notes: &mut Vec<ProofNote>,
    ) -> Result<Vec<Goal>> {
        let ty = |text: &str| self.infer(&g.ctx, &self.term(&g.ctx, text, None)?);
        if let Some((x, f)) = crate::certify::tactics::induction_step(s) {
            if g.ctx.get(x) != Some(&name("Nat"))
                || !g.target.contains(x)
                || !g.target.contains(f)
                || !self.functions.contains_key(f)
            {
                return Err("give a natural number and a function in the goal".into());
            }
            // Use the ordinary induction rule, including its checks for dependent facts.
            let n = g.fresh_names(self, "previous").next().unwrap();
            let ih = g.fresh_names(self, "proved").next().unwrap();
            let successor = format!("case succ {n} {ih}");
            let cases = ["case zero", &successor].map(|text| Line {
                text,
                indent,
                number: 0,
                index: 0,
            });
            for branch in self.induction(g, x, &cases, indent, true)? {
                if !self.step(branch, "solve", &[], indent, notes)?.is_empty() {
                    return Err("induction left an open case".into());
                }
            }
            return Ok(vec![]);
        } else if let Some(text) = s.strip_prefix("use ") {
            self.check(
                &g.ctx,
                &self.term(&g.ctx, text, Some(&g.target))?,
                &g.target,
            )?;
            return Ok(vec![]);
        } else if let Some(text) = s.strip_prefix("apply ") {
            let term = self.term(&g.ctx, text, None)?;
            let mut fields = Vec::new();
            if let Some(result) = self.constructor(&g.ctx, &term, Some(&g.target), Some(&mut fields))? {
                self.equal(&result, &g.target)?;
                return Ok(fields.into_iter().map(|t| g.with(t)).collect());
            }
            let mut t = self.infer(&g.ctx, &term)?;
            let mut goals = vec![];
            while self.equal(&t, &g.target).is_err() {
                let Bind(All, x, a, b) = t else {
                    return Err("result does not match the goal".into());
                };
                if b.contains(&x) {
                    let mut conclusion = b.as_ref();
                    while let Bind(All, _, _, rest) = conclusion {
                        conclusion = rest;
                    }
                    // Matching only proposes a term. Check its type here and
                    // the fully instantiated conclusion before returning goals.
                    let arg = argument_for(&x, &a, conclusion, &g.target)
                        .ok_or_else(|| format!("supply the dependent argument '{x}' to apply"))?;
                    self.check(&g.ctx, &arg, &a)?;
                    t = b.sub(&x, &arg);
                } else {
                    goals.push(g.with(*a));
                    t = *b;
                }
            }
            return Ok(goals);
        } else if let Some(names) = s.strip_prefix("introduce ") {
            for x in names.split_whitespace() {
                identifier(x)?;
                let Bind(All, v, a, b) = g.target else {
                    return Err("expected a universal goal or implication".into());
                };
                self.extend(&mut g.ctx, x, *a)?;
                g.target = b.sub(&v, &name(x));
            }
        } else if let Some(x) = s.strip_prefix("clear ") {
            g.clear(x)?;
        } else if let Some(x) = s.strip_prefix("substitute ") {
            self.substitute(&mut g, x)?;
        } else if s == "prove false" {
            g.target = name("False");
        } else if let Some(mid) = s.strip_prefix("transitivity ") {
            let Op('=', left, right) = &g.target else {
                return Err("transitivity needs an equality".into());
            };
            let mid = self.term(&g.ctx, mid, Some(&self.infer(&g.ctx, left)?))?;
            self.check(&g.ctx, &mid, &self.infer(&g.ctx, left)?)?;
            let first = op('=', *left.clone(), mid.clone());
            let second = op('=', mid, *right.clone());
            self.check(&g.ctx, &second, &name("Prop"))?;
            return Ok(vec![g.with(first), g.with(second)]);
        } else if s == "congruence" {
            let Op('=', left, right) = &g.target else {
                return Err("congruence needs an equality".into());
            };
            let (App(f, a), App(h, b)) = (&**left, &**right) else {
                return Err("expected two calls to the same function".into());
            };
            self.equal(f, h)?;
            let Bind(All, x, _, result) = self.normal(&self.infer(&g.ctx, f)?)? else {
                return Err("expected a function".into());
            };
            if result.contains(&x) {
                return Err("rewrite the dependent argument first".into());
            }
            g.target = op('=', *a.clone(), *b.clone());
            self.check(&g.ctx, &g.target, &name("Prop"))?;
        } else if let Some(x) = s.strip_prefix("generalize ") {
            let moved = g.ctx.extract(x)?;
            g.target = moved.signature(g.target);
            self.sort(&g.ctx, &g.target)?;
        } else if let Some(text) = s.strip_prefix("choose using ")
            .or_else(|| s.strip_prefix("choose through "))
        {
            let Bind(Exists, x, domain, body) = &g.target else {
                return Err("expected an existential goal".into());
            };
            let prefix = self.term(&g.ctx, text, None)?;
            let mut fields = Vec::new();
            let result = self.constructor(&g.ctx, &prefix, Some(domain), Some(&mut fields))?
                .ok_or("expected a constructor for the witness")?;
            self.equal(&result, domain)?;
            let [field] = fields.as_slice() else {
                return Err("leave exactly one final field for the witness".into());
            };
            let condition = body.sub(x, &prefix.app(name("#tail")));
            if s.starts_with("choose through ") {
                // Keep the original predicate on the remaining witness.
                let remaining = bind(Exists, "#tail", field.clone(), self.normal(&condition)?);
                return Ok(vec![g.with(remaining)]);
            }
            // A proof for every possible tail still needs a real tail.
            let all = bind(All, "#tail", field.clone(), condition);
            return Ok(vec![g.with(all), g.with(name("Nonempty").app(field.clone()))]);
        } else if let Some(text) = s.strip_prefix("choose ") {
            let Bind(Exists, x, a, b) = g.target else {
                return Err("expected an existential goal".into());
            };
            let v = self.term(&g.ctx, text, Some(&a))?;
            self.check(&g.ctx, &v, &a)?;
            g.target = b.sub(&x, &v);
        } else if let Some(text) = s.strip_prefix("take apart ") {
            let (proof, vars) = text.split_once(" as ").ok_or("expected 'as'")?;
            let vars: Vec<_> = vars.split_whitespace().collect();
            if let [left, "or", right] = vars.as_slice() {
                identifier(left)?;
                identifier(right)?;
                let Op('∨', a, b) = ty(proof)? else {
                    return Err("expected an 'or' fact".into());
                };
                self.check(&g.ctx, &g.target, &name("Prop"))?;
                let mut other = g.clone();
                self.extend(&mut g.ctx, left, *a)?;
                self.extend(&mut other.ctx, right, *b)?;
                return Ok(vec![g, other]);
            }
            let [x, h] = vars.as_slice() else {
                return Err("expected two names".into());
            };
            let (a, b) = match ty(proof)? {
                Bind(Exists, v, a, b) if self.sort(&g.ctx, &g.target)?.is_none() => {
                    (*a, b.sub(&v, &name(x)))
                }
                Op('∧', a, b) => (*a, *b),
                _ => return Err("expected an existential or conjunction".into()),
            };
            self.extend(&mut g.ctx, x, a)?;
            self.extend(&mut g.ctx, h, b)?;
        } else if let Some(x) = s.strip_prefix("by contradiction as ") {
            identifier(x)?;
            self.check(&g.ctx, &g.target, &name("Prop"))?;
            self.extend(&mut g.ctx, x, bind(All, "_", g.target, name("False")))?;
            g.target = name("False");
        } else if let Some(text) = s.strip_prefix("consider ") {
            let (claim, x) = text.rsplit_once(" as ").ok_or("expected 'as'")?;
            let t = self.term(&g.ctx, claim, Some(&name("Prop")))?;
            self.check(&g.ctx, &t, &name("Prop"))?;
            let mut neg = g.clone();
            self.extend(&mut neg.ctx, x, bind(All, "_", t.clone(), name("False")))?;
            self.extend(&mut g.ctx, x, t)?;
            g.case = "pos".into();
            neg.case = "neg".into();
            return Ok(vec![g, neg]);
        } else if let Some(x) = s.strip_prefix("compare at ") {
            if self.options.funext == crate::certify::Funext::Disabled {
                return Err("compare at requires functional extensionality. To compare outputs, state 'for every x: T, f x is g x'".into());
            }
            let Op('=', a, b) = g.target else {
                return Err("expected function equality".into());
            };
            let Bind(All, _, dom, _) = self.normal(&self.infer(&g.ctx, &a)?)? else {
                return Err("expected functions".into());
            };
            self.extend(&mut g.ctx, x, *dom)?;
            g.target = op('=', a.app(name(x)), b.app(name(x)));
        } else if let Some(text) = s.strip_prefix("specialize ") {
            let x = text.split_whitespace().next().ok_or("missing fact")?;
            let t = ty(text)?;
            replace_fact(&mut g, x, t)?;
        } else if let Some(text) = s.strip_prefix("rewrite ") {
            let (text, at) = text
                .rsplit_once(" in ")
                .map_or((text, None), |(a, b)| (a, Some(b)));
            let back = text.starts_with("backwards ");
            let Op('=', a, b) = ty(text.strip_prefix("backwards ").unwrap_or(text))? else {
                return Err("expected an equality".into());
            };
            let (old, new) = if back { (b, a) } else { (a, b) };
            let target = if let Some(x) = at {
                g.ctx.get(x).ok_or("unknown fact")?
            } else {
                &g.target
            };
            let result = target.replace(&old, &new);
            if &result == target {
                return Err("no matching term to rewrite".into());
            }
            self.sort(&g.ctx, &result)?;
            if let Some(x) = at {
                replace_fact(&mut g, x, result)?
            } else {
                g.target = result
            }
        } else if let Some(x) = s
            .strip_prefix("induct on ")
            .or_else(|| s.strip_prefix("split on "))
        {
            return self.induction(g, x, rest, indent, s.starts_with("induct"));
        } else if let Some(text) = s.strip_prefix("coinduct with ") {
            return self.coinduction(g, text);
        } else if let Some(t) = s
            .strip_prefix("show ")
            .or_else(|| s.strip_prefix("change to "))
        {
            let t = self.term(&g.ctx, t, None)?;
            self.sort(&g.ctx, &t)?;
            self.equal(&t, &g.target)?;
            g.target = t;
        } else if let Some(x) = s.strip_prefix("unfold ") {
            if !self.functions.contains_key(x) || !g.target.contains(x) {
                return Err("expected a function in the goal".into());
            }
            g.target = self.normal(&g.target)?;
        } else if matches!(s, "both" | "construct" | "split branches") {
            match &g.target {
                Op('∧', a, b) => return Ok(vec![g.with(*a.clone()), g.with(*b.clone())]),
                App(h, a) if **h == name("Nonempty") => g.target = *a.clone(),
                _ => return Err("expected a conjunction or Nonempty".into()),
            }
        } else if matches!(s, "left" | "right") {
            let Op('∨', a, b) = g.target else {
                return Err("expected a disjunction".into());
            };
            g.target = if s == "left" { *a } else { *b };
        } else if s == "symmetry" {
            let Op('=', a, b) = g.target else {
                return Err("expected an equality".into());
            };
            g.target = Op('=', b, a);
        } else if s == "fail" {
            return Err("proof branch failed".into());
        } else if s == "?" {
            return Err(format!("unsolved goals\n{}", g.describe()));
        } else {
            let mut target = self.normal(&g.target)?;
            if s == "by descent" {
                if !self.cubic_descent(&g.ctx, &target)? {
                    return Err("descent needs three integer cubes with nonzero roots".into());
                }
                notes.push(ProofNote::CubicDescent);
                return Ok(vec![]);
            }
            if s == "simplify all" {
                for (_, fact) in &g.ctx.0 {
                    if let Op('=', a, b) = self.normal(fact)? {
                        target = self.normal(&target.replace(&a, &b))?;
                    }
                }
            } else if let Some(names) = s.strip_prefix("simplify using ") {
                for x in names.split_whitespace() {
                    if self.functions.contains_key(x) {
                        continue;
                    }
                    let Op('=', a, b) = self.normal(&ty(x)?)? else {
                        return Err("expected an equality".into());
                    };
                    target = self.normal(&target.replace(&a, &b))?;
                }
            } else if !matches!(
                s,
                "by definition"
                    | "arithmetic"
                    | "assumption"
                    | "contradiction"
                    | "solve"
                    | "decide"
                    | "simplify"
                    | "simplify all"
            ) {
                return Err(format!("unknown proof step '{s}'"));
            }
            if matches!(&target, Op('=', a, b) if a.same(b) || arithmetic::ground_truth(&target) == Some(true))
                || target == name("True")
                || g.ctx.0.iter().any(|(_, t)| self.equal(t, &target).is_ok())
                || (s != "by definition"
                    && s != "assumption"
                    && self.arithmetic(&g.ctx, &target, notes)?)
            {
                return Ok(vec![]);
            }
            if matches!(s, "solve" | "arithmetic" | "decide")
                && self.cubic_descent(&g.ctx, &target)?
            {
                notes.push(ProofNote::CubicDescent);
                return Ok(vec![]);
            }
            return Err(format!("{s} could not prove {target}"));
        }
        Ok(vec![g])
    }
}

// Changing a local type must not invalidate terms already using that local.
fn replace_fact(g: &mut Goal, x: &str, t: Term) -> Result<()> {
    if g.target.contains(x) || g.ctx.0.iter().any(|(_, ty)| ty.contains(x)) || t.contains(x) {
        return Err(format!("dependent uses of '{x}' prevent replacing it"));
    }
    // A specialization or rewrite may refer to a more recent local.
    // Keep facts after their dependencies so generalize can move both.
    let index = g
        .ctx
        .0
        .iter()
        .position(|(n, _)| n == x)
        .ok_or("unknown fact")?;
    let (local, _) = g.ctx.0.remove(index);
    g.ctx.0.push((local, t));
    Ok(())
}

impl Checker {
    fn substitute(&self, g: &mut Goal, x: &str) -> Result<()> {
        identifier(x)?;
        let (proof, value) = g
            .ctx
            .0
            .iter()
            .find_map(|(proof, claim)| {
                let Op('=', a, b) = claim else { return None };
                let value = if **a == name(x) {
                    b
                } else if **b == name(x) {
                    a
                } else {
                    return None;
                };
                (!value.contains(x)).then(|| (proof.clone(), *value.clone()))
            })
            .ok_or_else(|| format!("no non-circular equality for '{x}'"))?;
        g.clear(&proof)?;
        let moved = g.ctx.extract(x)?;
        self.check(&g.ctx, &value, &moved.0[0].1)?;
        for (local, domain) in moved.0.into_iter().skip(1) {
            let domain = domain.sub(x, &value);
            self.sort(&g.ctx, &domain)?;
            self.extend(&mut g.ctx, &local, domain)?;
        }
        g.target = g.target.sub(x, &value);
        self.sort(&g.ctx, &g.target)?;
        Ok(())
    }

    fn coinduction(&self, g: Goal, text: &str) -> Result<Vec<Goal>> {
        let (id, rest) = text.split_once(" keeping ").ok_or("missing invariant")?;
        let (names, claim) = rest.split_once(" where ").ok_or("missing condition")?;
        let data = self
            .families
            .get(id)
            .filter(|d| d.coinductive)
            .ok_or("expected a coinductive family")?;
        let (head, start) = g.target.args();
        if *head != name(id) {
            return Err("wrong coinductive family".into());
        }
        let vars: Vec<_> = names.split_whitespace().collect();
        if vars.len() != data.index_count || start.len() != data.index_count {
            return Err(format!("expected {} state variables", data.index_count));
        }
        let (state, fields) = data.constructors[0].fields.split_at(data.index_count);
        let mut ctx = g.ctx.clone();
        let mut rename = Params::new();
        for ((formal, domain), x) in state.iter().zip(&vars) {
            identifier(x)?;
            self.extend(&mut ctx, x, instantiate(domain, &rename))?;
            rename.push((formal.clone(), name(x)));
        }
        let inv = self.term(&ctx, claim, Some(&name("Prop")))?;
        self.check(&ctx, &inv, &name("Prop"))?;
        let at = |args: &[&Term]| {
            let values = vars
                .iter()
                .zip(args)
                .map(|(x, v)| (x.to_string(), (*v).clone()))
                .collect();
            instantiate(&inv, &values)
        };
        // Keep the guards and require the invariant at every recursive successor.
        let step = fields
            .iter()
            .rev()
            .map(|(_, ty)| {
                let field = instantiate(ty, &rename);
                let (family, args) = field.args();
                if family == head {
                    at(&args)
                } else {
                    field
                }
            })
            .reduce(|tail, first| op('∧', first, tail))
            .ok_or("missing coinduction step")?;
        let binders = Context(ctx.0.split_off(g.ctx.0.len()));
        let closure = binders.signature(bind(All, "_", inv.clone(), step));
        self.check(&g.ctx, &closure, &name("Prop"))?;
        Ok(vec![g.with(closure), g.with(at(&start))])
    }

    fn induction(
        &self,
        g: Goal,
        x: &str,
        rest: &[Line<'_>],
        indent: usize,
        induct: bool,
    ) -> Result<Vec<Goal>> {
        let ty = g.ctx.get(x).ok_or("unknown induction variable")?;
        if let Op('∨', a, b) = ty {
            if induct || self.sort(&g.ctx, &g.target)?.is_some() {
                return Err("split a disjunction to prove a proposition".into());
            }
            let mut headers = rest.iter().filter(|l| l.indent == indent);
            let mut goals = vec![];
            for (tag, side) in [("inl", a), ("inr", b)] {
                let mut branch = g.clone();
                branch.case = tag.into();
                if let Some(header) = headers.next() {
                    let prefix = format!("case {tag} ");
                    let var = header.after(indent, &prefix)?;
                    identifier(var)?;
                    self.extend(&mut branch.ctx, var, *side.clone())?;
                }
                goals.push(branch);
            }
            return Ok(goals);
        }
        let mut scope = g.ctx.clone();
        let nat = ty == &name("Nat");
        let mut removed = vec![x];
        let (params, data) = if nat {
            (Vec::new(), None)
        } else {
            let (Name(f), args) = ty.args() else {
                return Err("expected a data family".into());
            };
            let data = self
                .families
                .get(f)
                .filter(|d| !d.coinductive)
                .ok_or("expected an inductive family")?;
            let (params, indices) = data.arguments(&args)?;
            for i in indices {
                let Name(index) = i else {
                    return Err("induct on variable indices".into());
                };
                if removed.contains(&index.as_str())
                    || params.iter().any(|p| p.contains(index))
                    || g.ctx.get(index).is_none()
                {
                    return Err(
                        "expected distinct index variables separate from the parameters".into(),
                    );
                }
                removed.push(index);
            }
            (params.to_vec(), Some(data))
        };
        scope.0.retain(|(n, _)| !removed.contains(&n.as_str()));
        if scope
            .0
            .iter()
            .any(|(_, t)| removed.iter().any(|n| t.contains(n)))
        {
            return Err("generalize dependent hypotheses before induction".into());
        }
        let mut headers = rest.iter().filter(|l| l.indent == indent).map(|l| l.text);
        let mut goals = vec![];
        let tags = if let Some(d) = data {
            d.constructors
                .iter()
                .map(|k| k.tag.split_once('.').unwrap().1)
                .collect()
        } else {
            vec!["zero", "succ"]
        };
        for (i, tag) in tags.into_iter().enumerate() {
            let Some(text) = headers.next().and_then(|s| s.strip_prefix("case ")) else {
                // Keep earlier branches live in the interactive checker.
                // This goal cannot be discharged without the missing header.
                let mut missing = g.clone();
                missing.case = tag.to_string();
                goals.push(missing);
                break;
            };
            let mut vars = text.split_whitespace();
            if vars.next() != Some(tag) {
                return Err(format!("expected case {tag}"));
            }
            let mut ctx = scope.clone();
            let target = if let Some(d) = data {
                let ctor = &d.constructors[i];
                let mut subst = self.family_params(&ctx, d, &params)?;
                let mut value = name(&ctor.tag);
                let mut children = vec![];
                for (field, ty) in &ctor.fields {
                    let v = vars.next().ok_or("missing field name")?;
                    let field_ty = instantiate(ty, &subst);
                    // A payload may itself be an instance of this family.
                    // Only a field declared recursive gets a hypothesis.
                    let (head, args) = ty.args();
                    if head == &name(ctor.tag.split_once('.').unwrap().0) {
                        let (_, indices) = d.arguments(&args)?;
                        children.push((
                            v,
                            indices
                                .iter()
                                .map(|n| instantiate(n, &subst))
                                .collect::<Vec<_>>(),
                        ));
                    }
                    self.extend(&mut ctx, v, field_ty)?;
                    subst.push((field.clone(), name(v)));
                    value = value.app(name(v));
                }
                let motive = |item: Term, indices: Vec<Term>| {
                    let values = std::iter::once(item).chain(indices);
                    let replacements = removed
                        .iter()
                        .zip(values)
                        .map(|(x, t)| ((*x).into(), t))
                        .collect();
                    instantiate(&g.target, &replacements)
                };
                if induct {
                    for (child, indices) in children {
                        let ih = vars.next().ok_or("missing induction hypothesis")?;
                        self.extend(&mut ctx, ih, motive(name(child), indices))?;
                    }
                }
                motive(
                    value,
                    ctor.indices
                        .iter()
                        .map(|n| instantiate(n, &subst))
                        .collect(),
                )
            } else if tag == "zero" {
                g.target.sub(x, &Num(0))
            } else {
                let n = vars.next().ok_or("expected predecessor name")?;
                self.extend(&mut ctx, n, name("Nat"))?;
                if induct {
                    let previous = vars.next().ok_or("expected induction hypothesis")?;
                    self.extend(&mut ctx, previous, g.target.sub(x, &name(n)))?;
                }
                g.target.sub(x, &op('+', name(n), Num(1)))
            };
            if vars.next().is_some() {
                return Err(format!("too many names for case {tag}"));
            }
            goals.push(Goal {
                law: g.law.clone(),
                ctx,
                target,
                case: tag.into(),
            });
        }
        Ok(goals)
    }
}
