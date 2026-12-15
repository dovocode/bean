//! Decide constructive propositional goals and write the proof as ordinary steps.
//!
//! The search (Dyckhoff's contraction-free calculus) only proposes a script.
//! The checker then runs every step, so a wrong script cannot pass.
use super::*;

use crate::certify::Budget;

type Facts = Vec<(String, Term)>;
type Script = Vec<String>;

fn implication(t: &Term) -> Option<(&Term, &Term)> {
    match t {
        Bind(All, x, a, b) if !b.contains(x) => Some((a, b)),
        _ => None,
    }
}

fn implies(a: &Term, b: &Term) -> Term {
    bind(All, "_", a.clone(), b.clone())
}

fn nested(steps: Script) -> impl Iterator<Item = String> {
    steps.into_iter().map(|step| format!("  {step}"))
}

// Restate a fact in Bean syntax. The checker parses it again.
fn bean(t: &Term) -> Result<String> {
    let inner = |t: &Term| match t {
        Name(_) | Num(_) => bean(t),
        _ => Ok(format!("({})", bean(t)?)),
    };
    let infix = |a: &Term, word: &str, b: &Term| Ok(format!("{} {word} {}", inner(a)?, inner(b)?));
    match t {
        Name(x) if identifier(x).is_ok() => Ok(x.clone()),
        Num(n) => Ok(n.to_string()),
        Op('∧', a, b) => infix(a, "and", b),
        Op('∨', a, b) => infix(a, "or", b),
        Op('=', a, b) => infix(a, "==", b),
        Op(k @ ('+' | '*' | '-' | '<' | '>'), a, b) => infix(a, &k.to_string(), b),
        App(f, a) => {
            let head = if matches!(**f, App(..)) {
                bean(f)?
            } else {
                inner(f)?
            };
            Ok(format!("{head} {}", inner(a)?))
        }
        _ => match implication(t) {
            Some((a, b)) => infix(a, "implies", b),
            None => Err(format!(
                "tautology cannot restate '{t}'. Name it with 'have' first"
            )),
        },
    }
}

struct Search<'a> {
    checker: &'a Checker,
    goal: &'a Goal,
    names: usize,
    budget: Budget,
}

impl Search<'_> {
    fn fresh(&mut self) -> String {
        loop {
            self.names += 1;
            let x = format!("fact{}", self.names);
            if !self.checker.types.contains_key(&x) && self.goal.ctx.get(&x).is_none() {
                return x;
            }
        }
    }

    // Proofs never occur in these terms, so the starting context is enough.
    fn proposition(&self, t: &Term) -> bool {
        self.checker.check(&self.goal.ctx, t, &name("Prop")).is_ok()
    }

    // Replace fact `i` with facts that follow from it. `proof` shows each one.
    fn derive(
        &mut self,
        mut facts: Facts,
        i: usize,
        derived: Vec<(Term, Script)>,
        target: &Term,
    ) -> Result<Option<Script>> {
        facts.remove(i);
        let mut script = Vec::new();
        for (claim, proof) in derived {
            let x = self.fresh();
            script.push(format!("have {x}: {}", bean(&claim)?));
            script.extend(nested(proof));
            facts.push((x, claim));
        }
        Ok(self.prove(facts, target)?.map(|rest| {
            script.extend(rest);
            script
        }))
    }

    fn prove(&mut self, mut facts: Facts, target: &Term) -> Result<Option<Script>> {
        self.budget.attempt("tautology")?;
        let after = |first: String, rest: Option<Script>| {
            rest.map(|rest| std::iter::once(first).chain(rest).collect())
        };
        if let Some((a, b)) = implication(target).filter(|(a, _)| self.proposition(a)) {
            let x = self.fresh();
            facts.push((x.clone(), a.clone()));
            return Ok(after(format!("introduce {x}"), self.prove(facts, b)?));
        }
        if let Op('∧', a, b) = target {
            let Some(mut script) = after("both".into(), self.prove(facts.clone(), a)?) else {
                return Ok(None);
            };
            return Ok(self.prove(facts, b)?.map(|second| {
                script.extend(second);
                script
            }));
        }
        if *target == name("True") {
            return Ok(Some(vec!["by definition".into()]));
        }
        if let Some((x, _)) = facts.iter().find(|(_, fact)| fact == target) {
            return Ok(Some(vec![format!("use {x}")]));
        }
        for i in 0..facts.len() {
            let (h, fact) = facts[i].clone();
            match &fact {
                Name(x) if x == "False" => {
                    return Ok(Some(vec!["prove false".into(), format!("use {h}")]));
                }
                Name(x) if x == "True" => {
                    facts.remove(i);
                    return self.prove(facts, target);
                }
                Op('∧', a, b) => {
                    let (x, y) = (self.fresh(), self.fresh());
                    facts.remove(i);
                    facts.push((x.clone(), *a.clone()));
                    facts.push((y.clone(), *b.clone()));
                    let step = format!("take apart {h} as {x} {y}");
                    return Ok(after(step, self.prove(facts, target)?));
                }
                Op('∨', a, b) => {
                    let (x, y) = (self.fresh(), self.fresh());
                    facts.remove(i);
                    let mut left = facts.clone();
                    left.push((x.clone(), *a.clone()));
                    facts.push((y.clone(), *b.clone()));
                    let step = format!("take apart {h} as {x} or {y}");
                    let Some(mut script) = after(step, self.prove(left, target)?) else {
                        return Ok(None);
                    };
                    return Ok(self.prove(facts, target)?.map(|second| {
                        script.extend(second);
                        script
                    }));
                }
                _ => {}
            }
            let Some((a, b)) = implication(&fact) else {
                continue;
            };
            let apply = format!("apply {h}");
            match a {
                Name(x) if x == "False" => {
                    facts.remove(i);
                    return self.prove(facts, target);
                }
                Name(x) if x == "True" => {
                    let proof = vec![apply, "by definition".into()];
                    return self.derive(facts, i, vec![(b.clone(), proof)], target);
                }
                Op('∧', c, d) => {
                    let (x, y) = (self.fresh(), self.fresh());
                    let proof = vec![
                        format!("introduce {x} {y}"),
                        apply,
                        "both".into(),
                        format!("use {x}"),
                        format!("use {y}"),
                    ];
                    let curried = implies(c, &implies(d, b));
                    return self.derive(facts, i, vec![(curried, proof)], target);
                }
                Op('∨', c, d) => {
                    let mut side = |from: &Term, side: &str| {
                        let x = self.fresh();
                        let proof = vec![
                            format!("introduce {x}"),
                            apply.clone(),
                            side.into(),
                            format!("use {x}"),
                        ];
                        (implies(from, b), proof)
                    };
                    let derived = vec![side(c, "left"), side(d, "right")];
                    return self.derive(facts, i, derived, target);
                }
                _ if implication(a).is_some() => {}
                _ => {
                    if let Some((x, _)) = facts.iter().find(|(_, known)| known == a) {
                        let proof = vec![apply, format!("use {x}")];
                        return self.derive(facts, i, vec![(b.clone(), proof)], target);
                    }
                }
            }
        }
        if let Op('∨', a, b) = target {
            for (side, t) in [("left", a), ("right", b)] {
                if let Some(script) = after(side.into(), self.prove(facts.clone(), t)?) {
                    return Ok(Some(script));
                }
            }
        }
        // From (c implies d) implies b, prove d from c and d implies b. Then use b.
        for i in 0..facts.len() {
            let (h, fact) = facts[i].clone();
            let Some((a, b)) = implication(&fact) else {
                continue;
            };
            let Some((c, d)) = implication(a) else {
                continue;
            };
            let mut rest = facts.clone();
            rest.remove(i);
            let [x, y, given, reached, unused] = [(); 5].map(|()| self.fresh());
            let mut premise = rest.clone();
            premise.push((y.clone(), implies(d, b)));
            premise.push((given.clone(), c.clone()));
            let Some(reach) = self.prove(premise, d)? else {
                continue;
            };
            rest.push((x.clone(), b.clone()));
            // b follows from the facts here, so failing with b means failing without it.
            let Some(finish) = self.prove(rest, target)? else {
                return Ok(None);
            };
            let mut script = vec![
                format!("have {x}: {}", bean(b)?),
                format!("  apply {h}"),
                format!("  introduce {given}"),
                format!("  have {y}: {}", bean(&implies(d, b))?),
                format!("    introduce {reached}"),
                format!("    apply {h}"),
                format!("    introduce {unused}"),
                format!("    use {reached}"),
            ];
            script.extend(nested(reach));
            script.extend(finish);
            return Ok(Some(script));
        }
        Ok(None)
    }
}

impl Checker {
    pub(super) fn tautology(&mut self, goal: Goal, header: &Line<'_>) -> ProofResult<()> {
        let mut search = Search {
            checker: self,
            goal: &goal,
            names: 0,
            budget: self.options.budget(),
        };
        let facts = goal
            .ctx
            .0
            .iter()
            .filter(|(_, fact)| search.proposition(fact))
            .cloned()
            .collect();
        let found = search
            .prove(facts, &goal.target)
            .and_then(|proof| {
                proof.ok_or_else(|| {
                    "tautology found no constructive proof from 'and', 'or', 'implies', True \
                     and False alone. A claim that needs excluded middle needs \
                     'consider CONDITION as NAME' or 'by contradiction as NAME'"
                        .to_string()
                })
            })
            .map_err(|why| format!("line {}: {why}\n{}", header.number, goal.describe()))?;
        self.replay(goal, header, found)
    }
}
