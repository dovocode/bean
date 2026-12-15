//! Resolve a goal from declared instances and write the result as 'apply' steps.
//!
//! Resolution only proposes the steps. The checker then runs each one, so a
//! wrong candidate order or a wrong match cannot make a law pass.
use super::*;

const MAX_DEPTH: usize = 32;

struct Resolution<'a> {
    checker: &'a Checker,
    declared: Vec<&'a str>,
    budget: crate::certify::Budget,
    cut_off: bool,
}

impl Resolution<'_> {
    // Facts of the current law come first, newest first. Declared instances
    // follow in the order the theory gave them.
    fn candidates(&self, goal: &Goal) -> Vec<String> {
        let local = goal.ctx.0.iter().rev().filter(|(x, fact)| {
            identifier(x).is_ok() && self.checker.check(&goal.ctx, fact, &name("Prop")).is_ok()
        });
        local
            .map(|(x, _)| x.clone())
            .chain(self.declared.iter().map(|x| x.to_string()))
            .collect()
    }

    // Each candidate starts from its own copy of the goal. A candidate that
    // fails on a later premise leaves nothing behind for the next one.
    fn resolve(&mut self, goal: &Goal, depth: usize) -> Result<Option<Vec<String>>> {
        if depth > MAX_DEPTH {
            self.cut_off = true;
            return Ok(None);
        }
        'candidate: for candidate in self.candidates(goal) {
            self.budget.attempt("find instance")?;
            let step = format!("apply {candidate}");
            let Ok(premises) = self.checker.step(goal.clone(), &step, &[], 0, &mut Vec::new()) else {
                continue;
            };
            let mut script = vec![step];
            for premise in premises {
                match self.resolve(&premise, depth + 1)? {
                    Some(steps) => script.extend(steps),
                    None => continue 'candidate,
                }
            }
            return Ok(Some(script));
        }
        Ok(None)
    }
}

impl Checker {
    pub(super) fn find_instance(
        &mut self,
        goal: Goal,
        header: &Line<'_>,
        declared: &str,
    ) -> ProofResult<()> {
        let mut resolution = Resolution {
            checker: self,
            declared: declared.split_whitespace().collect(),
            budget: self.options.budget(),
            cut_off: false,
        };
        let found = resolution
            .resolve(&goal, 0)
            .and_then(|steps| {
                steps.ok_or_else(|| {
                    let limit = if resolution.cut_off {
                        format!(" within {MAX_DEPTH} nested premises")
                    } else {
                        String::new()
                    };
                    let tried = match resolution.candidates(&goal).join(", ") {
                        names if names.is_empty() => "no instance is in scope".to_string(),
                        names => format!("tried {names}"),
                    };
                    format!(
                        "find instance found no instance{limit}: {tried}. Declare 'instance LAW' \
                         above this law or write 'find instance using LAW'"
                    )
                })
            })
            .map_err(|why| format!("line {}: {why}\n{}", header.number, goal.describe()))?;
        self.replay(goal, header, found)
    }
}
