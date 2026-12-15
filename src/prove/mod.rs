//! Unbounded symbolic theorem prover for Bean models using QF_LIA SMT + k-induction.
//!
//! Proves safety invariants, transition invariants, and deadlock freedom for ALL valid
//! parameter assignments and ALL reachable states (infinite state spaces) over exact
//! mathematical integers.

pub(crate) mod descent;
mod observed;
mod progress;
pub(crate) use progress::population_failure;
pub mod rat;
pub mod smt;
mod strengthen;
mod temporal;
mod weights;

use crate::model::{
    Action, BoolExpr, Claim, ClaimKind, Comparison, FieldType, IntExpr, Model, UpdateKind,
};
use rat::BigInt;
use smt::{solve, Formula, LinLe, SolveResult};

const MAX_BB_NODES: usize = 50_000;

#[derive(Debug, Clone)]
pub struct ProofSummary {
    pub k: usize,
    pub proved_invariants: usize,
    pub proved_transitions: usize,
    pub proved_no_deadlock: usize,
    pub progress: Vec<String>,
    pub inferred: Vec<String>,
}

#[derive(Clone)]
pub(crate) struct LinExpr {
    terms: Vec<(usize, BigInt)>,
    constant: BigInt,
}

impl LinExpr {
    pub(crate) fn constant(v: BigInt) -> Self {
        Self {
            terms: Vec::new(),
            constant: v,
        }
    }

    pub(crate) fn var(v: usize) -> Self {
        Self {
            terms: vec![(v, BigInt::one())],
            constant: BigInt::zero(),
        }
    }

    fn neg(&self) -> Self {
        Self {
            terms: self.terms.iter().map(|(v, c)| (*v, -c)).collect(),
            constant: -&self.constant,
        }
    }

    pub(crate) fn add(&self, other: &Self) -> Self {
        let mut terms = self.terms.clone();
        terms.extend(other.terms.iter().cloned());
        Self {
            terms,
            constant: &self.constant + &other.constant,
        }
    }

    pub(crate) fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }

    pub(crate) fn scale(&self, factor: &BigInt) -> Self {
        if factor.is_zero() {
            return Self::constant(BigInt::zero());
        }
        Self {
            terms: self.terms.iter().map(|(v, c)| (*v, c * factor)).collect(),
            constant: &self.constant * factor,
        }
    }

    pub(crate) fn compare(&self, op: Comparison, rhs: &Self) -> Formula {
        let diff = self.sub(rhs);
        match op {
            Comparison::Eq => Formula::and(vec![diff.le_zero(), diff.neg().le_zero()]),
            Comparison::Ne => Formula::or(vec![diff.lt_zero(), diff.neg().lt_zero()]),
            Comparison::Lt => diff.lt_zero(),
            Comparison::Le => diff.le_zero(),
            Comparison::Gt => diff.neg().lt_zero(),
            Comparison::Ge => diff.neg().le_zero(),
        }
    }

    /// Encodes `self <= 0`, i.e., `sum(terms) <= -constant`.
    fn le_zero(&self) -> Formula {
        Formula::atom(LinLe::from_terms(self.terms.clone(), -&self.constant))
    }

    /// Encodes `self < 0`, i.e., `sum(terms) <= -constant - 1`.
    fn lt_zero(&self) -> Formula {
        Formula::atom(LinLe::from_terms(
            self.terms.clone(),
            &(-&self.constant) - &BigInt::one(),
        ))
    }
}

struct Encoder<'a> {
    model: &'a Model,
    next_var: usize,
    param_vars: Vec<usize>,
    side_constraints: Vec<Formula>,
}

impl<'a> Encoder<'a> {
    fn new(model: &'a Model) -> Self {
        let mut next_var = 0;
        let mut param_vars = Vec::with_capacity(model.params.len());
        for _ in &model.params {
            param_vars.push(next_var);
            next_var += 1;
        }
        Self {
            model,
            next_var,
            param_vars,
            side_constraints: Vec::new(),
        }
    }

    fn fresh_var(&mut self) -> usize {
        let v = self.next_var;
        self.next_var += 1;
        v
    }

    fn alloc_state(&mut self) -> Vec<usize> {
        (0..self.model.fields.len())
            .map(|_| self.fresh_var())
            .collect()
    }

    fn encode_int(
        &mut self,
        expr: &IntExpr,
        cur: &[usize],
        next: Option<&[usize]>,
    ) -> Result<LinExpr, String> {
        match expr {
            IntExpr::Literal(v) => Ok(LinExpr::constant(BigInt::from_i64(*v as i64))),
            IntExpr::Param(p) => Ok(LinExpr::var(self.param_vars[*p])),
            IntExpr::Field(f) => Ok(LinExpr::var(cur[*f])),
            IntExpr::NextField(f) => {
                let n = next.ok_or_else(|| "internal error: missing next state".to_string())?;
                Ok(LinExpr::var(n[*f]))
            }
            IntExpr::Neg(e) => Ok(self.encode_int(e, cur, next)?.neg()),
            IntExpr::Add(a, b) => {
                let la = self.encode_int(a, cur, next)?;
                let lb = self.encode_int(b, cur, next)?;
                Ok(la.add(&lb))
            }
            IntExpr::Sub(a, b) => {
                let la = self.encode_int(a, cur, next)?;
                let lb = self.encode_int(b, cur, next)?;
                Ok(la.sub(&lb))
            }
            IntExpr::Mul(a, b) => {
                let la = self.encode_int(a, cur, next)?;
                let lb = self.encode_int(b, cur, next)?;
                if la.terms.is_empty() {
                    Ok(lb.scale(&la.constant))
                } else if lb.terms.is_empty() {
                    Ok(la.scale(&lb.constant))
                } else {
                    Err("non-linear multiplication between non-constants is not supported by 'bean prove'".to_string())
                }
            }
            IntExpr::If {
                cond,
                then_expr,
                else_expr,
            } => {
                let fc = self.encode_bool(cond, cur, next)?;
                let lt = self.encode_int(then_expr, cur, next)?;
                let le = self.encode_int(else_expr, cur, next)?;
                let v = self.fresh_var();
                let lv = LinExpr::var(v);
                let eq_then = eq_lin(&lv, &lt);
                let eq_else = eq_lin(&lv, &le);
                self.side_constraints.push(Formula::or(vec![
                    Formula::and(vec![fc.clone(), eq_then]),
                    Formula::and(vec![Formula::not(fc), eq_else]),
                ]));
                Ok(lv)
            }
        }
    }

    fn encode_bool(
        &mut self,
        expr: &BoolExpr,
        cur: &[usize],
        next: Option<&[usize]>,
    ) -> Result<Formula, String> {
        match expr {
            BoolExpr::Literal(true) => Ok(Formula::True),
            BoolExpr::Literal(false) => Ok(Formula::False),
            BoolExpr::Compare { left, op, right } => {
                let l = self.encode_int(left, cur, next)?;
                let r = self.encode_int(right, cur, next)?;
                Ok(l.compare(*op, &r))
            }
            BoolExpr::Not(e) => Ok(Formula::not(self.encode_bool(e, cur, next)?)),
            BoolExpr::And(a, b) => Ok(Formula::and(vec![
                self.encode_bool(a, cur, next)?,
                self.encode_bool(b, cur, next)?,
            ])),
            BoolExpr::Or(a, b) => Ok(Formula::or(vec![
                self.encode_bool(a, cur, next)?,
                self.encode_bool(b, cur, next)?,
            ])),
            BoolExpr::Implies(a, b) => Ok(Formula::or(vec![
                Formula::not(self.encode_bool(a, cur, next)?),
                self.encode_bool(b, cur, next)?,
            ])),
        }
    }

    fn encode_param_assumptions(&mut self) -> Result<Formula, String> {
        let mut items = Vec::new();
        for a in &self.model.param_assumptions {
            items.push(self.encode_bool(a, &[], None)?);
        }
        Ok(Formula::and(items))
    }

    fn encode_init(&mut self, state: &[usize]) -> Result<Formula, String> {
        let mut roots = Vec::new();
        for start in self.model.starts() {
            let mut fields = Vec::new();
            for (var, value) in state.iter().zip(start) {
                let initial = self.encode_int(value, &[], None)?;
                fields.push(eq_lin(&LinExpr::var(*var), &initial));
            }
            roots.push(Formula::and(fields));
        }
        Ok(Formula::or(roots))
    }

    fn encode_enum_bounds(&self, state: &[usize]) -> Formula {
        let mut items = Vec::new();
        for (i, field) in self.model.fields.iter().enumerate() {
            if let FieldType::Enum(enum_idx) = field.ty {
                let max_v = (self.model.enums[enum_idx].variants.len() - 1) as i64;
                items.push(Formula::atom(LinLe::from_terms(
                    vec![(state[i], BigInt::from_i64(-1))],
                    BigInt::zero(),
                )));
                items.push(Formula::atom(LinLe::from_terms(
                    vec![(state[i], BigInt::one())],
                    BigInt::from_i64(max_v),
                )));
            }
        }
        Formula::and(items)
    }

    fn encode_invariants(&mut self, state: &[usize]) -> Result<Formula, String> {
        let mut items = vec![self.encode_enum_bounds(state)];
        for claim in &self.model.claims {
            if let ClaimKind::Invariant(expr) = &claim.kind {
                items.push(self.encode_bool(expr, state, None)?);
            }
        }
        Ok(Formula::and(items))
    }

    fn encode_neg_invariants(&mut self, state: &[usize]) -> Result<Formula, String> {
        let mut negs = Vec::new();
        for claim in &self.model.claims {
            if let ClaimKind::Invariant(expr) = &claim.kind {
                let f = self.encode_bool(expr, state, None)?;
                negs.push(Formula::not(f));
            }
        }
        Ok(Formula::or(negs))
    }

    fn encode_action(
        &mut self,
        action: &Action,
        cur: &[usize],
        next: &[usize],
        act_var: Option<usize>,
        act_idx: usize,
    ) -> Result<Formula, String> {
        let mut items = Vec::new();
        if let Some(av) = act_var {
            items.push(eq_lin(
                &LinExpr::var(av),
                &LinExpr::constant(BigInt::from_i64(act_idx as i64)),
            ));
        }
        for guard in &action.guards {
            items.push(self.encode_bool(guard, cur, None)?);
        }
        items.push(self.encode_updates(action, cur, next)?);
        Ok(Formula::and(items))
    }

    fn encode_updates(
        &mut self,
        action: &Action,
        cur: &[usize],
        next: &[usize],
    ) -> Result<Formula, String> {
        let mut items = Vec::new();
        let mut written = vec![false; self.model.fields.len()];
        for update in &action.updates {
            written[update.field] = true;
            let rhs = self.encode_int(&update.value, cur, None)?;
            let target = match update.kind {
                UpdateKind::Set => rhs,
                UpdateKind::Increase => LinExpr::var(cur[update.field]).add(&rhs),
                UpdateKind::Decrease => LinExpr::var(cur[update.field]).sub(&rhs),
            };
            items.push(eq_lin(&LinExpr::var(next[update.field]), &target));
        }
        for (i, was_written) in written.into_iter().enumerate() {
            if !was_written {
                items.push(eq_lin(&LinExpr::var(next[i]), &LinExpr::var(cur[i])));
            }
        }
        Ok(Formula::and(items))
    }

    fn encode_step(
        &mut self,
        cur: &[usize],
        next: &[usize],
        act_var: Option<usize>,
    ) -> Result<Formula, String> {
        if self.model.actions.is_empty() {
            return Ok(Formula::False);
        }
        let mut branches = Vec::with_capacity(self.model.actions.len());
        for (idx, action) in self.model.actions.iter().enumerate() {
            branches.push(self.encode_action(action, cur, next, act_var, idx)?);
        }
        Ok(Formula::or(branches))
    }

    fn selected_step(&mut self, id: usize, cur: &[usize], next: &[usize]) -> Result<Formula, String> {
        if id == self.model.actions.len() {
            return Ok(Formula::not(self.encode_states_distinct(cur, next)));
        }
        self.encode_action(&self.model.actions[id], cur, next, None, id)
    }

    fn encode_states_distinct(&self, a: &[usize], b: &[usize]) -> Formula {
        let mut diffs = Vec::with_capacity(a.len());
        for (&va, &vb) in a.iter().zip(b.iter()) {
            let diff = LinExpr::var(va).sub(&LinExpr::var(vb));
            diffs.push(diff.lt_zero());
            diffs.push(diff.neg().lt_zero());
        }
        Formula::or(diffs)
    }

    fn finalize(&mut self, main: Formula) -> Formula {
        let mut all = std::mem::take(&mut self.side_constraints);
        all.push(main);
        Formula::and(all)
    }
}

fn eq_lin(a: &LinExpr, b: &LinExpr) -> Formula {
    a.compare(Comparison::Eq, b)
}

// A checked temporal counterexample is conclusive on either pass.
// Only a failed proof attempt should trigger another search.
enum Verdict<T> {
    Proved(T),
    Disproved(String),
}

/// Prove safety by k-induction, then use established invariants to check
/// progress by decreasing ranks or predicate abstraction.
pub fn prove(model: &Model, max_k: usize, limit: usize) -> Result<ProofSummary, String> {
    let result = verify(model, max_k, limit).or_else(|first| {
        if max_k == 0 {
            return Err(first);
        }
        let Ok(bounds) = strengthen::discover(model) else {
            return Err(first);
        };
        if bounds.is_empty() {
            return Err(first);
        }
        let mut strengthened = model.clone();
        let inferred: Vec<_> = bounds.iter().map(|c| c.label.clone()).collect();
        strengthened.claims.extend(bounds);
        // Keep the original diagnostic if the extra facts do not help.
        let mut retry = verify(&strengthened, max_k, limit).map_err(|_| first)?;
        if let Verdict::Proved(summary) = &mut retry {
            summary.proved_invariants -= inferred.len();
            summary.inferred = inferred;
        }
        Ok(retry)
    })?;
    match result {
        Verdict::Proved(summary) => Ok(summary),
        Verdict::Disproved(trace) => Err(trace),
    }
}

fn verify(model: &Model, max_k: usize, limit: usize) -> Result<Verdict<ProofSummary>, String> {
    if max_k == 0 {
        return Err("max_k must be at least 1".to_string());
    }
    // 0. Sanity-check parameter assumptions so inconsistent assumptions can't vacuously prove anything.
    if !model.param_assumptions.is_empty() {
        let mut enc = Encoder::new(model);
        let pa = enc.encode_param_assumptions()?;
        let formula = enc.finalize(pa);
        match solve(enc.next_var, &formula, MAX_BB_NODES) {
            SolveResult::Unsat => {
                return Err(
                    "parameter assumptions are unsatisfiable; no valid parameter assignment exists"
                        .to_string(),
                );
            }
            SolveResult::Unknown => {
                return Err(
                    "inconclusive: solver exceeded budget checking parameter assumptions".to_string(),
                );
            }
            SolveResult::Sat(_) => {}
        }
    }

    let inv_claims: Vec<&Claim> = model
        .claims
        .iter()
        .filter(|c| matches!(c.kind, ClaimKind::Invariant(_)))
        .collect();
    let trans_claims: Vec<&Claim> = model
        .claims
        .iter()
        .filter(|c| matches!(c.kind, ClaimKind::Transition(_)))
        .collect();
    let deadlock_claims: Vec<&Claim> = model
        .claims
        .iter()
        .filter(|c| matches!(c.kind, ClaimKind::NoDeadlock { .. }))
        .collect();

    // 1. Prove state invariants via k-induction (k = 1 ..= max_k).
    let mut proved_k: Option<usize> = None;
    let mut last_cti: Option<String> = None;

    if inv_claims.is_empty() {
        proved_k = Some(1);
    } else {
        for k in 1..=max_k {
            // Base case at depth `k - 1`
            check_invariant_base_case(model, k - 1)?;

            // Inductive step at depth `k`
            let mut enc = Encoder::new(model);
            let pa = enc.encode_param_assumptions()?;
            let mut states = Vec::with_capacity(k + 1);
            for _ in 0..=k {
                states.push(enc.alloc_state());
            }
            let mut act_vars = Vec::with_capacity(k);
            for _ in 0..k {
                act_vars.push(enc.fresh_var());
            }

            let mut parts = vec![pa];
            for t in 0..k {
                parts.push(enc.encode_invariants(&states[t])?);
                parts.push(enc.encode_step(&states[t], &states[t + 1], Some(act_vars[t]))?);
            }
            // Simple-path constraint for k > 1 (sound for shortest counterexamples!)
            for i in 0..k {
                for j in (i + 1)..k {
                    parts.push(enc.encode_states_distinct(&states[i], &states[j]));
                }
            }
            parts.push(enc.encode_neg_invariants(&states[k])?);
            let formula = enc.finalize(Formula::and(parts));

            match solve(enc.next_var, &formula, MAX_BB_NODES) {
                SolveResult::Unsat => {
                    proved_k = Some(k);
                    break;
                }
                SolveResult::Sat(assignment) => {
                    last_cti = Some(format_cti(
                        model,
                        &enc.param_vars,
                        &states,
                        &act_vars,
                        &assignment,
                        "invariant",
                    ));
                }
                SolveResult::Unknown => {
                    return Err(format!(
                        "inconclusive: SMT solver reached search budget during inductive step k={k}"
                    ));
                }
            }
        }
    }

    let Some(k) = proved_k else {
        // Check base case at depth `max_k` before declaring inconclusive so real bugs at depth `max_k` are caught!
        check_invariant_base_case(model, max_k)?;
        let cti_msg = last_cti.unwrap_or_default();
        return Err(format!(
            "inconclusive: invariants are not {max_k}-inductive (base cases 0..={max_k} hold; add a strengthening 'always' invariant or increase --max-k)\nCounterexample to induction (CTI, may be unreachable):\n{cti_msg}"
        ));
    };

    // 2. Prove transition invariants using the proved inductive invariant (with k-step strengthening).
    for claim in &trans_claims {
        let ClaimKind::Transition(expr) = &claim.kind else {
            unreachable!();
        };
        prove_transition_claim(model, claim, expr, k)?;
    }

    // 3. Prove deadlock freedom using the proved inductive invariant.
    for claim in &deadlock_claims {
        let ClaimKind::NoDeadlock { unless } = &claim.kind else {
            unreachable!();
        };
        prove_no_deadlock_claim(model, claim, unless.as_ref(), k)?;
    }

    let mut progress = Vec::new();
    for claim in model.claims.iter().filter(|c| c.is_temporal()) {
        let describe = |detail| format!("claim '{}': {detail}", claim.label);
        match progress::prove(model, claim, limit, max_k).map_err(describe)? {
            Verdict::Proved(proof) => progress.push(proof),
            Verdict::Disproved(trace) => return Ok(Verdict::Disproved(describe(trace))),
        }
    }
    Ok(Verdict::Proved(ProofSummary {
        inferred: vec![],
        progress,
        k,
        proved_invariants: inv_claims.len(),
        proved_transitions: trans_claims.len(),
        proved_no_deadlock: deadlock_claims.len(),
    }))
}

fn check_invariant_base_case(model: &Model, depth: usize) -> Result<(), String> {
    let mut enc = Encoder::new(model);
    let pa = enc.encode_param_assumptions()?;
    let mut states = Vec::with_capacity(depth + 1);
    for _ in 0..=depth {
        states.push(enc.alloc_state());
    }
    let mut act_vars = Vec::with_capacity(depth);
    for _ in 0..depth {
        act_vars.push(enc.fresh_var());
    }

    let mut parts = vec![pa, enc.encode_init(&states[0])?];
    for t in 0..depth {
        parts.push(enc.encode_invariants(&states[t])?);
        parts.push(enc.encode_step(&states[t], &states[t + 1], Some(act_vars[t]))?);
    }
    parts.push(enc.encode_neg_invariants(&states[depth])?);
    let formula = enc.finalize(Formula::and(parts));

    match solve(enc.next_var, &formula, MAX_BB_NODES) {
        SolveResult::Unsat => Ok(()),
        SolveResult::Sat(assignment) => {
            let broken = find_broken_invariant_label(model, &enc.param_vars, &states[depth], &assignment);
            let trace = format_concrete_trace(model, &enc.param_vars, &states, &act_vars, &assignment);
            Err(format!(
                "claim '{broken}' disproved after {depth} steps\n{trace}"
            ))
        }
        SolveResult::Unknown => Err(format!(
            "inconclusive: SMT solver reached search budget during base check depth={depth}"
        )),
    }
}

fn prove_transition_claim(
    model: &Model,
    claim: &Claim,
    expr: &BoolExpr,
    k: usize,
) -> Result<(), String> {
    // Try inductive proof with 0..k prior steps
    let mut last_cti = None;
    for depth in 0..k {
        let mut enc = Encoder::new(model);
        let pa = enc.encode_param_assumptions()?;
        let mut states = Vec::with_capacity(depth + 2);
        for _ in 0..=(depth + 1) {
            states.push(enc.alloc_state());
        }
        let mut act_vars = Vec::with_capacity(depth + 1);
        for _ in 0..=depth {
            act_vars.push(enc.fresh_var());
        }

        let mut parts = vec![pa];
        for t in 0..=depth {
            parts.push(enc.encode_invariants(&states[t])?);
            parts.push(enc.encode_step(&states[t], &states[t + 1], Some(act_vars[t]))?);
        }
        let t_holds = enc.encode_bool(expr, &states[depth], Some(&states[depth + 1]))?;
        parts.push(Formula::not(t_holds));
        let formula = enc.finalize(Formula::and(parts));

        match solve(enc.next_var, &formula, MAX_BB_NODES) {
            SolveResult::Unsat => return Ok(()),
            SolveResult::Sat(assignment) => {
                last_cti = Some(format_cti(
                    model,
                    &enc.param_vars,
                    &states,
                    &act_vars,
                    &assignment,
                    &claim.label,
                ));
            }
            SolveResult::Unknown => {
                return Err(format!(
                    "inconclusive: SMT solver reached budget proving transition claim '{}'",
                    claim.label
                ));
            }
        }
    }

    // Check if actually reachable from Init within `k` steps!
    for depth in 0..=k {
        let mut enc = Encoder::new(model);
        let pa = enc.encode_param_assumptions()?;
        let mut states = Vec::with_capacity(depth + 2);
        for _ in 0..=(depth + 1) {
            states.push(enc.alloc_state());
        }
        let mut act_vars = Vec::with_capacity(depth + 1);
        for _ in 0..=depth {
            act_vars.push(enc.fresh_var());
        }

        let mut parts = vec![pa, enc.encode_init(&states[0])?];
        for t in 0..=depth {
            parts.push(enc.encode_step(&states[t], &states[t + 1], Some(act_vars[t]))?);
        }
        let t_holds = enc.encode_bool(expr, &states[depth], Some(&states[depth + 1]))?;
        parts.push(Formula::not(t_holds));
        let formula = enc.finalize(Formula::and(parts));

        if let SolveResult::Sat(assignment) = solve(enc.next_var, &formula, MAX_BB_NODES) {
            let trace =
                format_concrete_trace(model, &enc.param_vars, &states, &act_vars, &assignment);
            return Err(format!(
                "transition claim '{}' disproved after {} steps\n{trace}",
                claim.label,
                depth + 1
            ));
        }
    }

    Err(format!(
        "inconclusive: transition claim '{}' could not be proved inductively\nCounterexample to induction (CTI):\n{}",
        claim.label,
        last_cti.unwrap_or_default()
    ))
}

fn prove_no_deadlock_claim(
    model: &Model,
    claim: &Claim,
    unless: Option<&BoolExpr>,
    k: usize,
) -> Result<(), String> {
    let mut last_cti = None;
    for depth in 0..k {
        let mut enc = Encoder::new(model);
        let pa = enc.encode_param_assumptions()?;
        let mut states = Vec::with_capacity(depth + 1);
        for _ in 0..=depth {
            states.push(enc.alloc_state());
        }
        let mut act_vars = Vec::with_capacity(depth);
        for _ in 0..depth {
            act_vars.push(enc.fresh_var());
        }

        let mut parts = vec![pa];
        for t in 0..depth {
            parts.push(enc.encode_invariants(&states[t])?);
            parts.push(enc.encode_step(&states[t], &states[t + 1], Some(act_vars[t]))?);
        }
        parts.push(enc.encode_invariants(&states[depth])?);
        if let Some(u) = unless {
            let f = enc.encode_bool(u, &states[depth], None)?;
            parts.push(Formula::not(f));
        }
        // Every action must be disabled in `states[depth]`
        for action in &model.actions {
            let mut g_parts = Vec::new();
            for g in &action.guards {
                g_parts.push(enc.encode_bool(g, &states[depth], None)?);
            }
            parts.push(Formula::not(Formula::and(g_parts)));
        }
        let formula = enc.finalize(Formula::and(parts));

        match solve(enc.next_var, &formula, MAX_BB_NODES) {
            SolveResult::Unsat => return Ok(()),
            SolveResult::Sat(assignment) => {
                last_cti = Some(format_cti(
                    model,
                    &enc.param_vars,
                    &states,
                    &act_vars,
                    &assignment,
                    &claim.label,
                ));
            }
            SolveResult::Unknown => {
                return Err(format!(
                    "inconclusive: SMT solver reached budget proving '{}'",
                    claim.label
                ));
            }
        }
    }

    // Check reachability from Init
    for depth in 0..=k {
        let mut enc = Encoder::new(model);
        let pa = enc.encode_param_assumptions()?;
        let mut states = Vec::with_capacity(depth + 1);
        for _ in 0..=depth {
            states.push(enc.alloc_state());
        }
        let mut act_vars = Vec::with_capacity(depth);
        for _ in 0..depth {
            act_vars.push(enc.fresh_var());
        }
        let mut parts = vec![pa, enc.encode_init(&states[0])?];
        for t in 0..depth {
            parts.push(enc.encode_step(&states[t], &states[t + 1], Some(act_vars[t]))?);
        }
        if let Some(u) = unless {
            let f = enc.encode_bool(u, &states[depth], None)?;
            parts.push(Formula::not(f));
        }
        for action in &model.actions {
            let mut g_parts = Vec::new();
            for g in &action.guards {
                g_parts.push(enc.encode_bool(g, &states[depth], None)?);
            }
            parts.push(Formula::not(Formula::and(g_parts)));
        }
        let formula = enc.finalize(Formula::and(parts));
        if let SolveResult::Sat(assignment) = solve(enc.next_var, &formula, MAX_BB_NODES) {
            let trace =
                format_concrete_trace(model, &enc.param_vars, &states, &act_vars, &assignment);
            return Err(format!(
                "claim '{}' disproved: deadlock after {depth} steps\n{trace}",
                claim.label
            ));
        }
    }

    Err(format!(
        "inconclusive: claim '{}' could not be proved inductively\nCounterexample to induction (CTI):\n{}",
        claim.label,
        last_cti.unwrap_or_default()
    ))
}

fn find_broken_invariant_label(
    model: &Model,
    param_vars: &[usize],
    state_vars: &[usize],
    assignment: &[BigInt],
) -> String {
    let params: Vec<BigInt> = param_vars.iter().map(|&v| assignment[v].clone()).collect();
    let state: Vec<BigInt> = state_vars.iter().map(|&v| assignment[v].clone()).collect();
    for claim in &model.claims {
        if let ClaimKind::Invariant(expr) = &claim.kind {
            if !eval_bool_bigint(expr, &state, &params) {
                return claim.label.clone();
            }
        }
    }
    model
        .claims
        .first()
        .map(|c| c.label.clone())
        .unwrap_or_else(|| "invariant".to_string())
}

fn eval_int_bigint(expr: &IntExpr, state: &[BigInt], params: &[BigInt]) -> BigInt {
    match expr {
        IntExpr::Literal(v) => BigInt::from_i64(*v as i64),
        IntExpr::Param(p) => params[*p].clone(),
        IntExpr::Field(f) | IntExpr::NextField(f) => state[*f].clone(),
        IntExpr::Neg(e) => -&eval_int_bigint(e, state, params),
        IntExpr::Add(a, b) => &eval_int_bigint(a, state, params) + &eval_int_bigint(b, state, params),
        IntExpr::Sub(a, b) => &eval_int_bigint(a, state, params) - &eval_int_bigint(b, state, params),
        IntExpr::Mul(a, b) => &eval_int_bigint(a, state, params) * &eval_int_bigint(b, state, params),
        IntExpr::If {
            cond,
            then_expr,
            else_expr,
        } => {
            if eval_bool_bigint(cond, state, params) {
                eval_int_bigint(then_expr, state, params)
            } else {
                eval_int_bigint(else_expr, state, params)
            }
        }
    }
}

fn eval_bool_bigint(expr: &BoolExpr, state: &[BigInt], params: &[BigInt]) -> bool {
    match expr {
        BoolExpr::Literal(b) => *b,
        BoolExpr::Compare { left, op, right } => {
            let l = eval_int_bigint(left, state, params);
            let r = eval_int_bigint(right, state, params);
            match op {
                Comparison::Eq => l == r,
                Comparison::Ne => l != r,
                Comparison::Lt => l < r,
                Comparison::Le => l <= r,
                Comparison::Gt => l > r,
                Comparison::Ge => l >= r,
            }
        }
        BoolExpr::Not(e) => !eval_bool_bigint(e, state, params),
        BoolExpr::And(a, b) => {
            eval_bool_bigint(a, state, params) && eval_bool_bigint(b, state, params)
        }
        BoolExpr::Or(a, b) => {
            eval_bool_bigint(a, state, params) || eval_bool_bigint(b, state, params)
        }
        BoolExpr::Implies(a, b) => {
            !eval_bool_bigint(a, state, params) || eval_bool_bigint(b, state, params)
        }
    }
}

fn describe_bigint_state(model: &Model, state_vars: &[usize], assignment: &[BigInt]) -> String {
    model
        .fields
        .iter()
        .enumerate()
        .map(|(idx, field)| {
            let val = &assignment[state_vars[idx]];
            let formatted = match field.ty {
                FieldType::Int => val.to_string(),
                FieldType::Enum(e_idx) => val
                    .to_i128()
                    .and_then(|v| usize::try_from(v).ok())
                    .and_then(|v| model.enums[e_idx].variants.get(v).cloned())
                    .unwrap_or_else(|| val.to_string()),
            };
            format!("{} = {formatted}", field.name)
        })
        .collect::<Vec<_>>()
        .join(", ")
}

fn format_params(model: &Model, param_vars: &[usize], assignment: &[BigInt]) -> Option<String> {
    if model.params.is_empty() {
        return None;
    }
    let parts: Vec<String> = model
        .params
        .iter()
        .enumerate()
        .map(|(i, p)| format!("{} = {}", p.name, assignment[param_vars[i]]))
        .collect();
    Some(format!("  parameters: {}", parts.join(", ")))
}

fn format_concrete_trace(
    model: &Model,
    param_vars: &[usize],
    states: &[Vec<usize>],
    act_vars: &[usize],
    assignment: &[BigInt],
) -> String {
    let mut lines = Vec::new();
    if let Some(p_line) = format_params(model, param_vars, assignment) {
        lines.push(p_line);
    }
    lines.push(format!(
        "  initial: {}",
        describe_bigint_state(model, &states[0], assignment)
    ));
    for (t, &av) in act_vars.iter().enumerate() {
        let act_idx = assignment[av].to_i128().unwrap_or(0) as usize;
        let act_name = model
            .actions
            .get(act_idx)
            .map(|a| a.name.as_str())
            .unwrap_or("stutter");
        lines.push(format!(
            "  step {}: {} -> {}",
            t + 1,
            act_name,
            describe_bigint_state(model, &states[t + 1], assignment)
        ));
    }
    lines.join("\n")
}

fn format_cti(
    model: &Model,
    param_vars: &[usize],
    states: &[Vec<usize>],
    act_vars: &[usize],
    assignment: &[BigInt],
    _claim_label: &str,
) -> String {
    let mut lines = Vec::new();
    if let Some(p_line) = format_params(model, param_vars, assignment) {
        lines.push(p_line);
    }
    lines.push(format!(
        "  assumed state 0: {}",
        describe_bigint_state(model, &states[0], assignment)
    ));
    for (t, &av) in act_vars.iter().enumerate() {
        let act_idx = assignment[av].to_i128().unwrap_or(0) as usize;
        let act_name = model
            .actions
            .get(act_idx)
            .map(|a| a.name.as_str())
            .unwrap_or("?");
        lines.push(format!(
            "  step {}: {} -> {}",
            t + 1,
            act_name,
            describe_bigint_state(model, &states[t + 1], assignment)
        ));
    }
    lines.join("\n")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::parse;

    #[test]
    fn proves_unbounded_seat_booking_for_all_capacities() {
        let src = r#"
model Seat Booking
  parameter capacity >= 0
  seats taken starts at 0

  action reserve
    when seats taken < capacity
    increase seats taken by 1

  action cancel
    when seats taken > 0
    decrease seats taken by 1

  always seats taken <= capacity
  always seats taken >= 0
"#;
        let model = parse(src).unwrap();
        let summary = prove(&model, 8, 1000).expect("should prove for all capacities >= 0");
        assert_eq!(summary.k, 1);
        assert_eq!(summary.proved_invariants, 2);

        // Break the guard: <= instead of <. Prover must disprove with concrete parameter!
        let broken = parse(&src.replace("< capacity", "<= capacity")).unwrap();
        let err = prove(&broken, 8, 1000).unwrap_err();
        assert!(err.contains("disproved after 1 steps"), "{err}");
        assert!(err.contains("parameters: capacity ="), "{err}");
    }

    #[test]
    fn proves_unbounded_escrow_conservation_and_deadlock_freedom() {
        let src = r#"
model Unbounded Bank
  parameter initial alice >= 0
  parameter initial bob >= 0
  alice starts at initial alice
  bob starts at initial bob
  escrow starts at 0

  action lock alice
    when alice >= 1
    decrease alice by 1
    increase escrow by 1

  action release to bob
    when escrow >= 1
    decrease escrow by 1
    increase bob by 1

  action refund alice
    when escrow >= 1
    decrease escrow by 1
    increase alice by 1

  action bob sends to alice
    when bob >= 1
    decrease bob by 1
    increase alice by 1

  always alice >= 0 and bob >= 0 and escrow >= 0
  always alice + bob + escrow == initial alice + initial bob
  always (alice + bob + escrow) never changes
  never deadlocks unless initial alice + initial bob == 0
"#;
        let model = parse(src).unwrap();
        let summary = prove(&model, 8, 1000).expect("should prove conservation and deadlock freedom");
        assert_eq!(summary.k, 1);
        assert_eq!(summary.proved_invariants, 2);
        assert_eq!(summary.proved_transitions, 1);
        assert_eq!(summary.proved_no_deadlock, 1);
    }

    #[test]
    fn requires_k_greater_than_one_for_two_step_inductive_protocol() {
        // State machine cycles phase 0 -> 1 -> 2 -> 0, incrementing `x` on 0->1 and resetting on 2->0.
        // `x <= 1` is NOT 1-inductive alone (from phase=0, x=1 it could go to x=2!),
        // wait: if phase=0, x=1 -> phase=1, x=2! Why? Because `x == 0` when `phase == 0` isn't stated!
        // With 2-step induction: any predecessor of (phase=0, x=1) must come from phase=2 which SETS x to 0!
        // So (phase=0, x=1) has NO valid predecessor satisfying `x <= 1`!
        // Therefore `x <= 1` is NOT 1-inductive, IS 2-inductive (k = 2)!!
        let src = r#"
model Two Step Cycle
  states Phase are ready, busy, done
  phase starts as ready of Phase
  x starts at 0

  action begin
    when phase == ready
    set phase to busy
    increase x by 1

  action work
    when phase == busy
    set phase to done

  action reset
    when phase == done
    set phase to ready
    set x to 0

  always x >= 0 and x <= 1
"#;
        let model = parse(src).unwrap();
        // Fails at max_k=1 (not 1-inductive), succeeds at max_k=4 with k=2!
        assert!(prove(&model, 1, 1000).is_err());
        let summary = prove(&model, 4, 1000).expect("should prove by 2-induction!");
        assert_eq!(summary.k, 2);
    }
}
