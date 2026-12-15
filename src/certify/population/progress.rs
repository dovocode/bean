use super::{model::counts, Population};
use crate::prove::{
    rat::BigInt,
    smt::{solve, Formula, LinLe, SolveResult},
};
use std::fmt::Write;

impl Population<'_> {
    /// Rules that change the population counts must remove at least one unit
    /// of work in total, even if some participants move further behind.
    fn weights(&self, budget: usize) -> Result<Vec<BigInt>, String> {
        let nonnegative = (0..self.names.len())
            .map(|i| Formula::atom(LinLe::from_terms(vec![(i, -BigInt::one())], BigInt::zero())));
        let decreases = self
            .rules
            .iter()
            .filter(|r| counts(&r.inputs) != counts(&r.outputs))
            .map(|rule| {
                let inputs = rule.inputs.iter().map(|&i| (i, -BigInt::one()));
                let outputs = rule.outputs.iter().map(|&i| (i, BigInt::one()));
                Formula::atom(LinLe::from_terms(
                    inputs.chain(outputs).collect(),
                    -BigInt::one(),
                ))
            });
        let constraints = Formula::and(nonnegative.chain(decreases).collect());
        match solve(self.names.len(), &constraints, budget) {
            SolveResult::Sat(weights) if constraints.eval(&weights) => Ok(weights),
            SolveResult::Sat(_) => Err("invalid decreasing measure".into()),
            SolveResult::Unsat => Err(
                "no nonnegative linear measure decreases on every rule that changes the counts"
                    .into(),
            ),
            SolveResult::Unknown => {
                Err("the solver exhausted its search for a decreasing measure".into())
            }
        }
    }

    pub(super) fn prove_progress(
        &self,
        goal: usize,
        budget: usize,
        lean: &mut String,
        details: &mut Vec<String>,
    ) -> Result<(), String> {
        let fair: Vec<_> = self
            .rules
            .iter()
            .filter(|r| r.fair)
            .map(|r| (&r.inputs, &r.outputs))
            .collect();
        let possible = self
            .start
            .iter()
            .chain([&self.other])
            .chain(self.rules.iter().flat_map(|r| &r.outputs));
        for &s in possible {
            if s != goal
                && !fair
                    .iter()
                    .any(|(inputs, outputs)| inputs.as_slice() == [s] && inputs != outputs)
            {
                return Err(format!(
                    "no single-agent rule marked 'must run eventually' leaves '{}'",
                    self.names[s]
                ));
            }
        }
        let weights = self.weights(budget)?;
        let scores = self
            .names
            .iter()
            .zip(&weights)
            .map(|(name, w)| format!("{name} = {w}"))
            .collect::<Vec<_>>()
            .join(", ");
        details.push(format!("Remaining work per agent: {scores}."));
        details.push(
            "Every rule that changes the counts reduces total work. Fairness prevents waiting forever while work remains."
                .into(),
        );
        let values = weights
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join(", ");
        let start = &self.start;
        let other = self.other;
        writeln!(
            lean,
            "{}
def fair : Population.Rules := {fair:?}
def weight (s : Nat) : Nat := [{values}].getD s 0

theorem population_progress (extra : Nat) (trace : Population.Trace)
    (run : Population.FairRun rules fair ({start:?} ++ List.replicate extra {other}) trace) :
    ∃ t, ∀ k ≥ t, ∀ s ∈ trace k, s = {goal} := by
  apply Population.progress rules fair _ {goal} weight _ _ _ _ trace run
  · simp [rules, fair] <;> grind
  · simp [rules, Population.work, weight, List.getD] <;> decide
  · simp [Population.HasExit, fair] <;> grind
  · simp [Population.HasExit, rules, fair] <;> grind",
            include_str!("../Progress.lean")
        )
        .unwrap();
        Ok(())
    }
}
