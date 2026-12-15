//! Exact Quantifier-Free Linear Integer Arithmetic (QF_LIA) SMT solver in pure Rust.
//!
//! Architecture:
//! - Canonical integer linear inequalities with GCD tightening (`2x + 2y <= 3` -> `x + y <= 1`)
//! - Dutertre-de Moura (CAV 2006) incremental sparse Simplex over `BigRat` with Bland's rule
//! - Backtracking DPLL case splitting over boolean disjunctions with eager LP pruning
//! - Exact Branch-and-Bound for integer feasibility
//! - Independent model verification on every SAT result

use std::collections::HashMap;

use super::rat::{BigInt, BigRat};

/// A linear inequality `sum_i (coeff_i * x_{var_i}) <= rhs` over integers.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LinLe {
    /// Sorted by variable index, all coefficients non-zero.
    pub terms: Vec<(usize, BigInt)>,
    pub rhs: BigInt,
}

impl LinLe {
    pub fn from_terms(mut terms: Vec<(usize, BigInt)>, rhs: BigInt) -> Self {
        terms.sort_by_key(|(v, _)| *v);
        let mut merged: Vec<(usize, BigInt)> = Vec::new();
        for (v, c) in terms {
            if let Some(last) = merged.last_mut() {
                if last.0 == v {
                    last.1 = &last.1 + &c;
                    continue;
                }
            }
            merged.push((v, c));
        }
        merged.retain(|(_, c)| !c.is_zero());
        if merged.is_empty() {
            return Self { terms: merged, rhs };
        }
        // Integer GCD cut: if `g = gcd(|c_i|) > 1`, divide coefficients by `g` and
        // replace `rhs` with `floor(rhs / g)`.
        let mut g = merged[0].1.abs();
        for (_, c) in &merged[1..] {
            g = BigInt::gcd(&g, c);
            if g == BigInt::one() {
                break;
            }
        }
        if g > BigInt::one() {
            for (_, c) in &mut merged {
                let (q, _) = c.div_rem(&g);
                *c = q;
            }
            let rhs_floor = BigRat::new(rhs, g).floor();
            return Self {
                terms: merged,
                rhs: rhs_floor,
            };
        }
        Self { terms: merged, rhs }
    }

    /// Negation over integers: `not (sum <= rhs)` <=> `sum >= rhs + 1` <=> `-sum <= -(rhs + 1)`.
    pub fn negate(&self) -> Self {
        let terms = self.terms.iter().map(|(v, c)| (*v, -c)).collect();
        let rhs = -(&self.rhs + &BigInt::one());
        Self::from_terms(terms, rhs)
    }

    pub fn eval(&self, model: &[BigInt]) -> bool {
        let mut sum = BigInt::zero();
        for (v, c) in &self.terms {
            sum = &sum + &(c * &model[*v]);
        }
        sum <= self.rhs
    }
}

/// Negation-normal-form boolean formula over linear integer inequalities.
#[derive(Debug, Clone)]
pub enum Formula {
    True,
    False,
    Atom(LinLe),
    And(Vec<Formula>),
    Or(Vec<Formula>),
}

impl Formula {
    pub fn and(items: Vec<Formula>) -> Self {
        let mut flat = Vec::new();
        for item in items {
            match item {
                Formula::False => return Formula::False,
                Formula::True => {}
                Formula::And(sub) => flat.extend(sub),
                other => flat.push(other),
            }
        }
        match flat.len() {
            0 => Formula::True,
            1 => flat.pop().unwrap(),
            _ => Formula::And(flat),
        }
    }

    pub fn or(items: Vec<Formula>) -> Self {
        let mut flat = Vec::new();
        for item in items {
            match item {
                Formula::True => return Formula::True,
                Formula::False => {}
                Formula::Or(sub) => flat.extend(sub),
                other => flat.push(other),
            }
        }
        match flat.len() {
            0 => Formula::False,
            1 => flat.pop().unwrap(),
            _ => Formula::Or(flat),
        }
    }

    pub fn not(f: Formula) -> Self {
        match f {
            Formula::True => Formula::False,
            Formula::False => Formula::True,
            Formula::Atom(le) => Formula::Atom(le.negate()),
            Formula::And(items) => Formula::or(items.into_iter().map(Formula::not).collect()),
            Formula::Or(items) => Formula::and(items.into_iter().map(Formula::not).collect()),
        }
    }

    pub fn atom(le: LinLe) -> Self {
        if le.terms.is_empty() {
            if !le.rhs.is_neg() {
                Formula::True
            } else {
                Formula::False
            }
        } else {
            Formula::Atom(le)
        }
    }

    pub fn eval(&self, model: &[BigInt]) -> bool {
        match self {
            Formula::True => true,
            Formula::False => false,
            Formula::Atom(le) => le.eval(model),
            Formula::And(items) => items.iter().all(|f| f.eval(model)),
            Formula::Or(items) => items.iter().any(|f| f.eval(model)),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SolveResult {
    Sat(Vec<BigInt>),
    Unsat,
    Unknown,
}

#[derive(Clone)]
struct Row {
    basic: usize,
    /// Sparse sorted `(non_basic_var, coeff)` with non-zero coefficients.
    coeffs: Vec<(usize, BigRat)>,
}

enum TrailEntry {
    Lower(usize, Option<BigRat>),
    Upper(usize, Option<BigRat>),
}

/// Dutertre-de Moura incremental sparse Simplex over `BigRat`.
struct Simplex {
    num_int_vars: usize,
    num_vars: usize,
    is_basic: Vec<bool>,
    row_of: Vec<Option<usize>>,
    rows: Vec<Row>,
    lower: Vec<Option<BigRat>>,
    upper: Vec<Option<BigRat>>,
    val: Vec<BigRat>,
    trail: Vec<TrailEntry>,
    /// Canonical linear sum key -> slack variable index
    slack_map: HashMap<Vec<(usize, BigInt)>, usize>,
}

impl Simplex {
    fn new(num_int_vars: usize) -> Self {
        Self {
            num_int_vars,
            num_vars: num_int_vars,
            is_basic: vec![false; num_int_vars],
            row_of: vec![None; num_int_vars],
            rows: Vec::new(),
            lower: vec![None; num_int_vars],
            upper: vec![None; num_int_vars],
            val: vec![BigRat::zero(); num_int_vars],
            trail: Vec::new(),
            slack_map: HashMap::new(),
        }
    }

    fn checkpoint(&self) -> usize {
        self.trail.len()
    }

    fn backtrack(&mut self, mark: usize) {
        while self.trail.len() > mark {
            match self.trail.pop().unwrap() {
                TrailEntry::Lower(v, old) => self.lower[v] = old,
                TrailEntry::Upper(v, old) => self.upper[v] = old,
            }
        }
    }

    /// Gets or creates a slack variable `s = sum_i (c_i * x_i)`.
    fn get_or_add_slack(&mut self, terms: &[(usize, BigInt)]) -> usize {
        if let Some(&s) = self.slack_map.get(terms) {
            return s;
        }
        let s = self.num_vars;
        self.num_vars += 1;
        self.is_basic.push(true);
        let row_idx = self.rows.len();
        self.row_of.push(Some(row_idx));
        self.lower.push(None);
        self.upper.push(None);

        // Compute current value of `s` from original variables, and express `s` in terms
        // of current non-basic variables by substituting any currently basic `x_i`.
        let mut s_val = BigRat::zero();
        let mut expr: HashMap<usize, BigRat> = HashMap::new();
        for (v, c) in terms {
            let coeff = BigRat::from_int(c.clone());
            s_val = &s_val + &(&coeff * &self.val[*v]);
            if self.is_basic[*v] {
                let r = &self.rows[self.row_of[*v].unwrap()];
                for (nb, rc) in &r.coeffs {
                    let add = &coeff * rc;
                    let entry = expr.entry(*nb).or_insert_with(BigRat::zero);
                    *entry = &*entry + &add;
                }
            } else {
                let entry = expr.entry(*v).or_insert_with(BigRat::zero);
                *entry = &*entry + &coeff;
            }
        }
        self.val.push(s_val);
        let mut coeffs: Vec<(usize, BigRat)> = expr
            .into_iter()
            .filter(|(_, c)| !c.is_zero())
            .collect();
        coeffs.sort_by_key(|(v, _)| *v);
        self.rows.push(Row { basic: s, coeffs });
        self.slack_map.insert(terms.to_vec(), s);
        s
    }

    /// Asserts a linear integer inequality `sum <= rhs`. Returns `false` on immediate conflict.
    fn assert_le(&mut self, le: &LinLe) -> bool {
        if le.terms.is_empty() {
            return !le.rhs.is_neg();
        }
        if le.terms.len() == 1 {
            let (v, ref c) = le.terms[0];
            // Already GCD-normalized, so c is +1 or -1!
            if c.is_pos() {
                let bound = BigRat::new(le.rhs.clone(), c.clone()).floor();
                return self.assert_upper(v, BigRat::from_int(bound));
            } else {
                // -|c| * v <= rhs  =>  |c| * v >= -rhs  =>  v >= ceil(-rhs / |c|)
                let pos_c = c.abs();
                let neg_rhs = -&le.rhs;
                let ceil_val = -BigRat::new(-neg_rhs, pos_c).floor();
                return self.assert_lower(v, BigRat::from_int(ceil_val));
            }
        }
        // Normalize sign by first term so `x - y <= 5` and `-x + y <= -5` share one slack variable.
        if le.terms[0].1.is_pos() {
            let s = self.get_or_add_slack(&le.terms);
            self.assert_upper(s, BigRat::from_int(le.rhs.clone()))
        } else {
            let flipped: Vec<(usize, BigInt)> =
                le.terms.iter().map(|(v, c)| (*v, -c)).collect();
            let s = self.get_or_add_slack(&flipped);
            self.assert_lower(s, BigRat::from_int(-&le.rhs))
        }
    }

    fn assert_lower(&mut self, v: usize, bound: BigRat) -> bool {
        if let Some(ref l) = self.lower[v] {
            if &bound <= l {
                return true;
            }
        }
        if let Some(ref u) = self.upper[v] {
            if &bound > u {
                return false;
            }
        }
        let old = self.lower[v].replace(bound.clone());
        self.trail.push(TrailEntry::Lower(v, old));
        if !self.is_basic[v] && self.val[v] < bound {
            self.update_non_basic(v, bound);
        }
        true
    }

    fn assert_upper(&mut self, v: usize, bound: BigRat) -> bool {
        if let Some(ref u) = self.upper[v] {
            if &bound >= u {
                return true;
            }
        }
        if let Some(ref l) = self.lower[v] {
            if &bound < l {
                return false;
            }
        }
        let old = self.upper[v].replace(bound.clone());
        self.trail.push(TrailEntry::Upper(v, old));
        if !self.is_basic[v] && self.val[v] > bound {
            self.update_non_basic(v, bound);
        }
        true
    }

    fn update_non_basic(&mut self, v: usize, new_val: BigRat) {
        let delta = &new_val - &self.val[v];
        self.val[v] = new_val;
        for row in &self.rows {
            if let Ok(pos) = row.coeffs.binary_search_by_key(&v, |(nb, _)| *nb) {
                let coeff = &row.coeffs[pos].1;
                self.val[row.basic] = &self.val[row.basic] + &(coeff * &delta);
            }
        }
    }

    /// Runs Simplex with Bland's rule to check rational feasibility.
    fn check(&mut self) -> bool {
        loop {
            // Bland's rule: pick the lowest-index basic variable violating its bounds.
            let mut violating: Option<(usize, usize, bool)> = None; // (basic_var, row_idx, is_low)
            for (r_idx, row) in self.rows.iter().enumerate() {
                let b = row.basic;
                let low_viol = self.lower[b].as_ref().is_some_and(|l| &self.val[b] < l);
                let high_viol = self.upper[b].as_ref().is_some_and(|u| &self.val[b] > u);
                if low_viol || high_viol {
                    if violating.is_none_or(|(best_b, _, _)| b < best_b) {
                        violating = Some((b, r_idx, low_viol));
                    }
                }
            }

            let Some((basic_var, row_idx, is_low)) = violating else {
                return true;
            };

            // Bland's rule: pick lowest-index suitable non-basic variable in `rows[row_idx]`.
            // Note: `rows[row_idx].coeffs` is already sorted by variable index!
            let entering = self.rows[row_idx].coeffs.iter().find_map(|(nb, coeff)| {
                let can_inc = self.upper[*nb].as_ref().is_none_or(|u| &self.val[*nb] < u);
                let can_dec = self.lower[*nb].as_ref().is_none_or(|l| &self.val[*nb] > l);
                let ok = if is_low {
                    (coeff.is_pos() && can_inc) || (coeff.is_neg() && can_dec)
                } else {
                    (coeff.is_neg() && can_inc) || (coeff.is_pos() && can_dec)
                };
                ok.then_some(*nb)
            });

            let Some(entering_var) = entering else {
                return false;
            };

            let target = if is_low {
                self.lower[basic_var].clone().unwrap()
            } else {
                self.upper[basic_var].clone().unwrap()
            };
            self.pivot_and_update(row_idx, entering_var, target);
        }
    }

    fn pivot_and_update(&mut self, row_idx: usize, entering: usize, target_leaving: BigRat) {
        let leaving = self.rows[row_idx].basic;
        let pos = self.rows[row_idx]
            .coeffs
            .binary_search_by_key(&entering, |(nb, _)| *nb)
            .expect("entering variable must exist in pivot row");
        let a_ij = self.rows[row_idx].coeffs[pos].1.clone();
        let theta = &(&target_leaving - &self.val[leaving]) / &a_ij;

        // 1. Update values
        self.val[leaving] = target_leaving;
        self.val[entering] = &self.val[entering] + &theta;
        for (k, row) in self.rows.iter().enumerate() {
            if k == row_idx {
                continue;
            }
            if let Ok(p) = row.coeffs.binary_search_by_key(&entering, |(nb, _)| *nb) {
                let a_kj = &row.coeffs[p].1;
                self.val[row.basic] = &self.val[row.basic] + &(a_kj * &theta);
            }
        }

        // 2. Rewrite pivot row: entering = (1/a_ij) * leaving + sum_{k != entering} (-a_ik / a_ij) * k
        let inv_a_ij = &BigRat::one() / &a_ij;
        let mut new_row_coeffs: Vec<(usize, BigRat)> = Vec::with_capacity(self.rows[row_idx].coeffs.len());
        for (nb, coeff) in &self.rows[row_idx].coeffs {
            if *nb == entering {
                continue;
            }
            new_row_coeffs.push((*nb, &(-coeff) * &inv_a_ij));
        }
        new_row_coeffs.push((leaving, inv_a_ij));
        new_row_coeffs.sort_by_key(|(v, _)| *v);
        self.rows[row_idx] = Row {
            basic: entering,
            coeffs: new_row_coeffs.clone(),
        };

        self.is_basic[leaving] = false;
        self.row_of[leaving] = None;
        self.is_basic[entering] = true;
        self.row_of[entering] = Some(row_idx);

        // 3. Substitute new `entering` expression into every other row containing `entering`
        for (k, row) in self.rows.iter_mut().enumerate() {
            if k == row_idx {
                continue;
            }
            let Ok(p) = row.coeffs.binary_search_by_key(&entering, |(nb, _)| *nb) else {
                continue;
            };
            let a_kj = row.coeffs.remove(p).1;
            row.coeffs = merge_scaled_coeffs(&row.coeffs, &new_row_coeffs, &a_kj);
        }
    }
}

fn merge_scaled_coeffs(
    base: &[(usize, BigRat)],
    add: &[(usize, BigRat)],
    scale: &BigRat,
) -> Vec<(usize, BigRat)> {
    let mut out = Vec::with_capacity(base.len() + add.len());
    let (mut i, mut j) = (0, 0);
    while i < base.len() && j < add.len() {
        match base[i].0.cmp(&add[j].0) {
            std::cmp::Ordering::Less => {
                out.push(base[i].clone());
                i += 1;
            }
            std::cmp::Ordering::Greater => {
                let c = &add[j].1 * scale;
                if !c.is_zero() {
                    out.push((add[j].0, c));
                }
                j += 1;
            }
            std::cmp::Ordering::Equal => {
                let c = &base[i].1 + &(&add[j].1 * scale);
                if !c.is_zero() {
                    out.push((base[i].0, c));
                }
                i += 1;
                j += 1;
            }
        }
    }
    while i < base.len() {
        out.push(base[i].clone());
        i += 1;
    }
    while j < add.len() {
        let c = &add[j].1 * scale;
        if !c.is_zero() {
            out.push((add[j].0, c));
        }
        j += 1;
    }
    out
}

impl Simplex {
    /// Exact integer-divisibility (Diophantine / Gomory) conflict check:
    /// Every original and slack variable must be an integer. For any basic row
    /// `x_B = sum_j a_j * x_j`, if every non-pinned nonbasic variable `x_j` has an
    /// integer coefficient `a_j`, then `sum_{j pinned} a_j * c_j` MUST be an integer;
    /// otherwise no integer solution exists.
    fn has_diophantine_conflict(&self) -> bool {
        for row in &self.rows {
            let mut all_free_int = true;
            let mut pinned_sum = BigRat::zero();
            for (nb, coeff) in &row.coeffs {
                let is_pinned = match (&self.lower[*nb], &self.upper[*nb]) {
                    (Some(l), Some(u)) => l == u,
                    _ => false,
                };
                if is_pinned {
                    let fixed_val = self.lower[*nb].as_ref().unwrap();
                    let term = coeff * fixed_val;
                    pinned_sum = &pinned_sum + &term;
                } else if !coeff.is_integer() {
                    all_free_int = false;
                    break;
                }
            }
            if all_free_int && !pinned_sum.is_integer() {
                return true;
            }
        }
        false
    }
}

struct SolverBudget {
    boolean_branches: usize,
    integer_nodes: usize,
    hit_limit: bool,
}

/// Solves a QF_LIA formula over `num_int_vars` integer variables.
/// Boolean alternatives and integer search each get the full node limit.
pub fn solve(num_int_vars: usize, formula: &Formula, limit: usize) -> SolveResult {
    let mut simplex = Simplex::new(num_int_vars);
    let mut budget = SolverBudget {
        boolean_branches: limit,
        integer_nodes: limit,
        hit_limit: false,
    };
    let result = dpll_solve(&mut simplex, &[formula.clone()], &mut budget);
    match result {
        Some(model) => {
            assert!(
                formula.eval(&model),
                "internal SMT soundness error: returned model does not satisfy formula"
            );
            SolveResult::Sat(model)
        }
        None if budget.hit_limit => SolveResult::Unknown,
        None => SolveResult::Unsat,
    }
}

fn dpll_solve(
    simplex: &mut Simplex,
    conjuncts: &[Formula],
    budget: &mut SolverBudget,
) -> Option<Vec<BigInt>> {
    let mark = simplex.checkpoint();
    let mut disjuncts: Vec<Vec<Formula>> = Vec::new();
    let mut stack: Vec<Formula> = conjuncts.to_vec();

    while let Some(f) = stack.pop() {
        match f {
            Formula::True => {}
            Formula::False => {
                simplex.backtrack(mark);
                return None;
            }
            Formula::Atom(le) => {
                if !simplex.assert_le(&le) {
                    simplex.backtrack(mark);
                    return None;
                }
            }
            Formula::And(items) => {
                stack.extend(items);
            }
            Formula::Or(items) => {
                if items.is_empty() {
                    simplex.backtrack(mark);
                    return None;
                }
                if items.len() == 1 {
                    stack.push(items.into_iter().next().unwrap());
                } else {
                    disjuncts.push(items);
                }
            }
        }
    }

    // Eager LP feasibility check before branching on disjunctions!
    if !simplex.check() {
        simplex.backtrack(mark);
        return None;
    }

    if disjuncts.is_empty() {
        // No more boolean disjunctions -> find an exact integer solution via Branch-and-Bound!
        let ans = branch_and_bound(simplex, budget);
        simplex.backtrack(mark);
        return ans;
    }

    // Pick the smallest disjunction to branch on (minimum remaining values heuristic).
    let (best_idx, _) = disjuncts
        .iter()
        .enumerate()
        .min_by_key(|(_, d)| d.len())
        .unwrap();
    let chosen = disjuncts.swap_remove(best_idx);

    let remaining: Vec<Formula> = disjuncts.into_iter().map(Formula::Or).collect();
    for branch in chosen {
        if budget.boolean_branches == 0 {
            budget.hit_limit = true;
            break;
        }
        budget.boolean_branches -= 1;
        let mut next_conjuncts = Vec::with_capacity(remaining.len() + 1);
        next_conjuncts.extend(remaining.iter().cloned());
        next_conjuncts.push(branch);
        if let Some(model) = dpll_solve(simplex, &next_conjuncts, budget) {
            simplex.backtrack(mark);
            return Some(model);
        }
        if budget.hit_limit {
            simplex.backtrack(mark);
            return None;
        }
    }

    simplex.backtrack(mark);
    None
}

fn branch_and_bound(simplex: &mut Simplex, budget: &mut SolverBudget) -> Option<Vec<BigInt>> {
    if budget.integer_nodes == 0 {
        budget.hit_limit = true;
        return None;
    }
    budget.integer_nodes -= 1;

    if !simplex.check() || simplex.has_diophantine_conflict() {
        return None;
    }

    // Find a fractional integer variable
    let frac_var = (0..simplex.num_int_vars).find(|&v| !simplex.val[v].is_integer());
    let Some(v) = frac_var else {
        let model: Vec<BigInt> = (0..simplex.num_int_vars)
            .map(|i| simplex.val[i].num.clone())
            .collect();
        return Some(model);
    };

    let floor_val = simplex.val[v].floor();
    let ceil_val = &floor_val + &BigInt::one();

    // Branch 1: v <= floor(val[v])
    let mark = simplex.checkpoint();
    if simplex.assert_upper(v, BigRat::from_int(floor_val)) {
        if let Some(model) = branch_and_bound(simplex, budget) {
            simplex.backtrack(mark);
            return Some(model);
        }
    }
    simplex.backtrack(mark);
    if budget.hit_limit {
        return None;
    }

    // Branch 2: v >= floor(val[v]) + 1
    let mark = simplex.checkpoint();
    if simplex.assert_lower(v, BigRat::from_int(ceil_val)) {
        if let Some(model) = branch_and_bound(simplex, budget) {
            simplex.backtrack(mark);
            return Some(model);
        }
    }
    simplex.backtrack(mark);
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    fn le(terms: &[(usize, i64)], rhs: i64) -> Formula {
        Formula::atom(LinLe::from_terms(
            terms
                .iter()
                .map(|&(v, c)| (v, BigInt::from_i64(c)))
                .collect(),
            BigInt::from_i64(rhs),
        ))
    }

    #[test]
    fn disjunctions_cannot_exhaust_search_and_report_unsat() {
        // Fix x = 1. The first alternative fails before integer branching.
        for minimum in [1, 2] {
            let query = Formula::and(vec![
                le(&[(0, 1)], 1),
                le(&[(0, -1)], -1),
                Formula::or(vec![le(&[(0, 1)], 0), le(&[(0, -1)], -minimum)]),
            ]);
            assert_eq!(solve(1, &query, 1), SolveResult::Unknown);
            let expected = if minimum == 1 {
                SolveResult::Sat(vec![BigInt::one()])
            } else {
                SolveResult::Unsat
            };
            assert_eq!(solve(1, &query, 10), expected);
        }
    }

    #[test]
    fn solves_integer_infeasibility_that_is_rationally_feasible() {
        // 2x == 1 -> rationally x = 1/2, over integers UNSAT!
        let f = Formula::and(vec![le(&[(0, 2)], 1), le(&[(0, -2)], -1)]);
        assert_eq!(solve(1, &f, 1000), SolveResult::Unsat);

        // 2x + 2y == 3 -> over integers UNSAT!
        let f2 = Formula::and(vec![le(&[(0, 2), (1, 2)], 3), le(&[(0, -2), (1, -2)], -3)]);
        assert_eq!(solve(2, &f2, 1000), SolveResult::Unsat);

        // Classic branch-and-bound triangle with no interior integer points:
        // x + y >= 1, x - y <= 0, -x - y >= -1 -> wait:
        // 2x + 3y <= 4, 2x + 3y >= 3, x >= 0, y >= 0 -> x=0, y=1 gives 3 (SAT!)
        let f3 = Formula::and(vec![
            le(&[(0, 2), (1, 3)], 4),
            le(&[(0, -2), (1, -3)], -3),
            le(&[(0, -1)], 0),
            le(&[(1, -1)], 0),
        ]);
        match solve(2, &f3, 1000) {
            SolveResult::Sat(m) => assert!(f3.eval(&m)),
            other => panic!("expected Sat, got {other:?}"),
        }
    }

    #[test]
    fn solves_disjunctive_lia_and_finds_counterexamples() {
        // x >= 0, x <= c, (x' = x + 1 and x <= c) and x' > c -> SAT with x = c!
        // vars: 0=c, 1=x, 2=x'
        let f = Formula::and(vec![
            le(&[(0, -1)], 0),          // c >= 0
            le(&[(1, -1)], 0),          // x >= 0
            le(&[(1, 1), (0, -1)], 0),  // x <= c
            le(&[(2, 1), (1, -1)], 1),  // x' - x <= 1
            le(&[(2, -1), (1, 1)], -1), // -x' + x <= -1 (so x' == x + 1)
            le(&[(0, 1), (2, -1)], -1), // c - x' <= -1 (so x' > c)
        ]);
        match solve(3, &f, 1000) {
            SolveResult::Sat(m) => {
                assert!(f.eval(&m));
                assert_eq!(m[1], m[0]);
                assert_eq!(m[2], &m[0] + &BigInt::one());
            }
            other => panic!("expected Sat, got {other:?}"),
        }

        // Now tighten guard to x < c (x - c <= -1): UNSAT!
        let f_safe = Formula::and(vec![
            le(&[(0, -1)], 0),
            le(&[(1, -1)], 0),
            le(&[(1, 1), (0, -1)], -1), // x < c
            le(&[(2, 1), (1, -1)], 1),
            le(&[(2, -1), (1, 1)], -1),
            le(&[(0, 1), (2, -1)], -1), // x' > c
        ]);
        assert_eq!(solve(3, &f_safe, 1000), SolveResult::Unsat);
    }
}
