//! Function reasoning for automatic proof search. This module only proposes
//! the next ordinary proof step. `Checker::step` decides what each one proves.
use super::*;

/// A local fact `for every x.., left is right` with only named inputs.
struct Pointwise<'a> {
    fact: &'a str,
    inputs: Vec<&'a str>,
    left: &'a Term,
    right: &'a Term,
}

type Match<'t> = Vec<Option<&'t Term>>;

impl<'a> Pointwise<'a> {
    fn read(fact: &'a str, mut claim: &'a Term) -> Option<Self> {
        identifier(fact).ok()?;
        let mut inputs = vec![];
        while let Bind(All, x, _, body) = claim {
            // A premise needs a proof argument that matching cannot supply.
            if x == "_" || inputs.contains(&x.as_str()) {
                return None;
            }
            inputs.push(x.as_str());
            claim = body;
        }
        let Op('=', left, right) = claim else {
            return None;
        };
        Some(Self {
            fact,
            inputs,
            left,
            right,
        })
    }

    fn matches<'t>(&self, pattern: &[(&Term, &'t Term)]) -> Option<Vec<&'t Term>> {
        let mut found = vec![None; self.inputs.len()];
        pattern
            .iter()
            .all(|(p, t)| unify(p, t, &self.inputs, &mut found))
            .then_some(())?;
        found.into_iter().collect()
    }

    fn instance(&self, side: &Term, values: &[&Term]) -> Term {
        let values = self
            .inputs
            .iter()
            .zip(values)
            .map(|(x, v)| (x.to_string(), (*v).clone()))
            .collect();
        instantiate(side, &values)
    }

    fn call(&self, values: &[&Term]) -> String {
        let mut text = self.fact.to_owned();
        for value in values {
            match value {
                Name(_) | Num(_) => text.push_str(&format!(" {value}")),
                _ => text.push_str(&format!(" ({value})")),
            }
        }
        text
    }

    // Each distinct call of `old` in the goal gives one rewrite. Skip a
    // rewrite whose result contains the same call again.
    fn rewrites(&self, old: &Term, new: &Term, calls: &[&Term], prefix: &str) -> Vec<String> {
        if matches!(old, Name(x) if self.inputs.contains(&x.as_str())) {
            return vec![];
        }
        let mut steps = vec![];
        for call in calls {
            let Some(values) = self.matches(&[(old, call)]) else {
                continue;
            };
            if occurs(call, &self.instance(new, &values)) {
                continue;
            }
            let text = self.call(&values);
            // The rewrite step reads a trailing ' in FACT' as its location.
            if !text.contains(" in ") {
                steps.push(format!("{prefix}{text}"));
            }
        }
        steps
    }
}

fn unify<'t>(pattern: &Term, term: &'t Term, inputs: &[&str], found: &mut Match<'t>) -> bool {
    if let Name(x) = pattern {
        if let Some(i) = inputs.iter().position(|input| input == x) {
            return match found[i] {
                Some(earlier) => earlier.same(term),
                None => {
                    found[i] = Some(term);
                    true
                }
            };
        }
    }
    match (pattern, term) {
        (App(a, b), App(c, d)) | (Pair(a, b), Pair(c, d)) => {
            unify(a, c, inputs, found) && unify(b, d, inputs, found)
        }
        (Op(k, a, b), Op(l, c, d)) => {
            k == l && unify(a, c, inputs, found) && unify(b, d, inputs, found)
        }
        (Field(a, i), Field(b, j)) => i == j && unify(a, b, inputs, found),
        _ => pattern == term,
    }
}

// Stop at binders so every matched argument only uses names in scope.
fn calls<'t>(term: &'t Term, found: &mut Vec<&'t Term>) {
    if found.iter().any(|seen| seen.same(term)) {
        return;
    }
    found.push(term);
    match term {
        App(a, b) | Pair(a, b) | Op(_, a, b) => {
            calls(a, found);
            calls(b, found);
        }
        Field(a, _) => calls(a, found),
        _ => {}
    }
}

impl Checker {
    pub(super) fn higher_order_steps(&self, goal: &Goal) -> Vec<String> {
        let Op('=', left, right) = &goal.target else {
            return vec![];
        };
        if left.same(right) {
            return vec![];
        }
        let facts: Vec<_> = goal
            .ctx
            .0
            .iter()
            .filter_map(|(x, claim)| Pointwise::read(x, claim))
            .collect();

        let mut steps = vec![];
        for fact in facts.iter().filter(|fact| !fact.inputs.is_empty()) {
            let sides = [(fact.left, &**left), (fact.right, &**right)];
            if let Some(values) = fact.matches(&sides) {
                steps.push(format!("use {}", fact.call(&values)));
            }
        }

        if facts.iter().any(|fact| {
            !fact.inputs.is_empty()
                && fact
                    .matches(&[(fact.left, &**right), (fact.right, &**left)])
                    .is_some()
        }) {
            steps.push("symmetry".to_owned());
        }
        // A defined consumer may only inspect a few outputs. Expose those
        // calls before asking for equality of the callbacks themselves.
        if facts.iter().any(|fact| !fact.inputs.is_empty()) {
            for side in [left, right] {
                let (Name(id), args) = side.args() else {
                    continue;
                };
                let Some(function) = self.functions.get(id) else {
                    continue;
                };
                if args.len() == function.params.len()
                    && function
                        .params
                        .iter()
                        .any(|(_, ty)| matches!(ty, Bind(All, ..)))
                {
                    steps.push(format!("unfold {id}"));
                    break;
                }
            }
        }
        if let (App(f, a), App(h, b)) = (&**left, &**right) {
            if !a.same(b) && self.equal(f, h).is_ok() {
                steps.push("congruence".to_owned());
            }
        }

        let mut subterms = vec![];
        calls(left, &mut subterms);
        calls(right, &mut subterms);
        for fact in &facts {
            // A plain equality is the general rewrite rule's job unless it
            // equates two functions.
            if fact.inputs.is_empty() && self.function_input(goal, fact.left).is_none() {
                continue;
            }
            let mut found = fact.rewrites(fact.left, fact.right, &subterms, "rewrite ");
            if found.is_empty() {
                found = fact.rewrites(fact.right, fact.left, &subterms, "rewrite backwards ");
            }
            steps.extend(found);
        }
        // Prefer rewriting by existing equalities. Only pointwise-to-function
        // equality needs the additional axiom in Rocq.
        if self.options.funext != crate::certify::Funext::Disabled {
            if let Some(input) = self.function_input(goal, left) {
                steps.push(format!("compare at {input}"));
            }
        }
        steps
    }

    // The name for `compare at` when both sides are functions, not proofs.
    fn function_input(&self, goal: &Goal, function: &Term) -> Option<String> {
        let ty = self.normal(&self.infer(&goal.ctx, function).ok()?).ok()?;
        let Bind(All, input, _, _) = &ty else {
            return None;
        };
        self.sort(&goal.ctx, &ty).ok()??;
        let free = |x: &str| {
            identifier(x).is_ok()
                && self.extend(&mut goal.ctx.clone(), x, name("Prop")).is_ok()
                && !goal.target.contains(x)
        };
        if input != "_" && free(input) {
            return Some(input.clone());
        }
        goal.fresh_names(self, "input").find(|x| free(x))
    }
}
