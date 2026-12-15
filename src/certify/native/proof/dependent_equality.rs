//! Move evidence between types with equal indices. Search tries each suggestion
//! through the ordinary substitute, rewrite and use steps.
use super::*;

impl Checker {
    pub(super) fn dependent_equality_steps(&self, goal: &Goal) -> Vec<String> {
        let facts = &goal.ctx.0;
        // A dependent pair contains a value indexed by its own first field.
        for (local, ty) in facts {
            if let Bind(Sigma, x, _, body) = ty {
                let index = Field(Box::new(name(local)), 1);
                if self.equal(&body.sub(x, &index), &goal.target).is_ok() {
                    return vec![format!("use {local}.2")];
                }
            }
        }

        let mut steps = vec![];
        let mut rewrites = vec![];
        for (proof, ty) in facts {
            let Op('=', a, b) = ty else { continue };
            if a.same(b) || identifier(proof).is_err() {
                continue;
            }
            for (old, new, direction) in [(a, b, ""), (b, a, "backwards ")] {
                // Substitution also updates any later types that depend on x.
                if let Name(x) = &**old {
                    if goal.ctx.get(x).is_some()
                        && !new.contains(x)
                        && (goal.target.contains(x)
                            || facts
                                .iter()
                                .any(|(local, t)| local != proof && t.contains(x)))
                    {
                        let step = format!("substitute {x}");
                        if !steps.contains(&step) {
                            steps.push(step);
                        }
                    }
                }
                // A computed index like order(first) cannot be substituted
                // as a variable. Rewrite the evidence that needs that index.
                for (local, domain) in facts {
                    if local == proof
                        || identifier(local).is_err()
                        || !matches!(domain, App(..) | Bind(..))
                    {
                        continue;
                    }
                    let rewritten = domain.replace(old, new);
                    if rewritten != *domain && self.equal(&rewritten, &goal.target).is_ok() {
                        steps.push(format!("rewrite {direction}{proof} in {local}"));
                    }
                }
                // Two computed indices may meet at an intermediate value.
                // Prefer a direct match before moving the goal along the chain.
                if matches!(&**old, App(..) | Op(..) | Field(..))
                    && occurs(old, &goal.target)
                    && !occurs(old, new)
                {
                    rewrites.push(format!("rewrite {direction}{proof}"));
                }
            }
        }
        steps.extend(rewrites);
        steps
    }
}
