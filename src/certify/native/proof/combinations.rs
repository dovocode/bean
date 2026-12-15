//! Produce a complete tree of ordinary case splits, then check every leaf.
use super::*;

impl Checker {
    pub(super) fn combinations(
        &mut self,
        goal: Goal,
        header: &Line<'_>,
        inputs: &str,
    ) -> ProofResult<()> {
        let mut columns = Vec::new();
        for input in inputs.split(',').map(str::trim) {
            identifier(input)?;
            if columns.iter().any(|(name, _)| *name == input) {
                return Err(format!("line {}: repeated input '{input}'", header.number).into());
            }
            let family = goal
                .ctx
                .get(input)
                .and_then(|ty| match ty.args().0 {
                    Name(n) => self.families.get(n),
                    _ => None,
                })
                .filter(|data| {
                    !data.coinductive
                        && data.index_count == 0
                        && !data.constructors.is_empty()
                        && data.constructors.iter().all(|ctor| ctor.fields.is_empty())
                })
                .ok_or_else(|| {
                    format!(
                        "line {}: '{input}' needs a finite enum without fields",
                        header.number
                    )
                })?;
            columns.push((input, family));
        }
        // Each split nests another checked proof block on the Rust stack.
        if columns.len() > 32 {
            return Err("split the claim into groups of at most 32 enum inputs".into());
        }
        let mut steps = Vec::new();
        let mut budget = self.options.budget();
        branches(&columns, "", &mut steps, &mut budget)?;
        self.replay(goal, header, steps)
    }
}

fn branches(
    columns: &[(&str, &Family)],
    indent: &str,
    steps: &mut Vec<String>,
    budget: &mut crate::certify::Budget,
) -> Result<()> {
    let Some(((input, family), remaining)) = columns.split_first() else {
        budget.attempt("finite cases")?;
        steps.push(format!("{indent}by definition"));
        return Ok(());
    };
    steps.push(format!("{indent}split on {input}"));
    let nested = format!("{indent}  ");
    for ctor in &family.constructors {
        let (_, tag) = ctor
            .tag
            .split_once('.')
            .ok_or("expected an enum constructor")?;
        steps.push(format!("{indent}case {tag}"));
        branches(remaining, &nested, steps, budget)?;
    }
    Ok(())
}
