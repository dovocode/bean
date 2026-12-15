//! An equality over natural sums and products must hold modulo every
//! positive integer. One modulus with no matching residues rules it out.
use super::*;

#[cfg(test)]
fn obstruction(names: &[&str], left: &Term, right: &Term) -> Option<u64> {
    conflict(names, &[&op('=', left.clone(), right.clone())])
}

// Keep necessary conditions only. An unsupported alternative may be true,
// so an "or" needs both branches. An "and" can use either one on its own.
fn constraint(t: &Term, m: u64) -> Option<Term> {
    match t {
        Op('∧', a, b) => match (constraint(a, m), constraint(b, m)) {
            (Some(a), Some(b)) => Some(op('∧', a, b)),
            (a, b) => a.or(b),
        },
        Op('∨', a, b) => Some(op('∨', constraint(a, m)?, constraint(b, m)?)),
        Op('=', a, b) => {
            for (side, other) in [(a, b), (b, a)] {
                if let Op('-', x, y) = &**side {
                    // Saturation may give zero even when x != y modulo m.
                    let other = reduce(other, m)?;
                    let restored = op('+', reduce(y, m)?, other.clone());
                    return Some(op(
                        '∨',
                        op('=', other, Num(0)),
                        op('=', reduce(x, m)?, restored),
                    ));
                }
            }
            Some(op('=', reduce(a, m)?, reduce(b, m)?))
        }
        _ => None,
    }
}

// Removing a multiple of m also removes its inputs from the case split.
fn reduce(t: &Term, m: u64) -> Option<Term> {
    match t {
        Num(n) => Some(Num(n % m)),
        Name(_) => Some(t.clone()),
        Op(k @ ('+' | '*'), a, b) => {
            let a = reduce(a, m)?;
            let b = reduce(b, m)?;
            if *k == '*' && (a == Num(0) || b == Num(0)) {
                return Some(Num(0));
            }
            Some(op(*k, a, b))
        }
        _ => None,
    }
}

fn compatible(t: &Term, names: &[&str], values: &[u64], m: u64) -> bool {
    match t {
        Op('∧', a, b) => compatible(a, names, values, m) && compatible(b, names, values, m),
        Op('∨', a, b) => compatible(a, names, values, m) || compatible(b, names, values, m),
        Op('=', a, b) => match (residue(a, names, values, m), residue(b, names, values, m)) {
            (Some(a), Some(b)) => a == b,
            _ => true,
        },
        _ => true,
    }
}

pub(super) fn conflict(names: &[&str], conditions: &[&Term]) -> Option<u64> {
    for m in 2u64..=64 {
        let checks: Vec<_> = conditions.iter().filter_map(|t| constraint(t, m)).collect();
        if checks.is_empty() {
            return None;
        }
        let mut required = vec![];
        let mut pending: Vec<_> = checks.iter().collect();
        while let Some(t) = pending.pop() {
            if let Op('∧', a, b) = t {
                pending.extend([a.as_ref(), b.as_ref()]);
            } else {
                required.push(t);
            }
        }
        // A single equation can already be impossible even when the full
        // system has too many variables to enumerate.
        let mut remaining = 4096;
        match impossible(names, &required, m, &mut remaining) {
            Some(true) => return Some(m),
            Some(false) => continue,
            None => {}
        }
        if (required.len() > 1
            && required
                .iter()
                .any(|t| impossible(names, &[*t], m, &mut remaining) == Some(true)))
            || required
                .iter()
                .any(|t| disjoint(t, names, m, &mut remaining))
        {
            return Some(m);
        }
    }
    None
}

fn impossible(names: &[&str], checks: &[&Term], m: u64, remaining: &mut u64) -> Option<bool> {
    let active: Vec<_> = names
        .iter()
        .copied()
        .filter(|x| checks.iter().any(|t| t.contains(x)))
        .collect();
    let cases = m
        .checked_pow(active.len() as u32)
        .filter(|n| n <= remaining)?;
    let mut values = vec![0; active.len()];
    for mut index in 0..cases {
        *remaining -= 1;
        for value in &mut values {
            *value = index % m;
            index /= m;
        }
        if checks.iter().all(|t| compatible(t, &active, &values, m)) {
            return Some(false);
        }
    }
    Some(true)
}

fn disjoint(t: &Term, names: &[&str], m: u64, remaining: &mut u64) -> bool {
    match t {
        Op('∧', a, b) => disjoint(a, names, m, remaining) || disjoint(b, names, m, remaining),
        Op('∨', a, b) => disjoint(a, names, m, remaining) && disjoint(b, names, m, remaining),
        Op('=', a, b) => match (residues(a, names, m, remaining), residues(b, names, m, remaining)) {
            (Some(a), Some(b)) => (a & b) == 0,
            _ => false,
        },
        _ => false,
    }
}

// Sound superset of possible residues modulo m (bit r means remainder r is possible).
// Evaluate subtrees with at most one variable exactly, then combine + and * independently.
fn residues(t: &Term, names: &[&str], m: u64, remaining: &mut u64) -> Option<u64> {
    let full = u64::MAX >> (64 - m);
    if let Name(x) = t {
        return names.contains(&x.as_str()).then_some(full);
    }
    let mut vars = names.iter().copied().filter(|x| t.contains(x));
    match (vars.next(), vars.next()) {
        (None, _) => return Some(1u64 << residue(t, &[], &[], m)?),
        (Some(x), None) => {
            if *remaining < m {
                return None;
            }
            let mut mask = 0;
            for v in 0..m {
                *remaining -= 1;
                mask |= 1u64 << residue(t, &[x], &[v], m)?;
                if mask == full {
                    break;
                }
            }
            return Some(mask);
        }
        _ => {}
    }
    let Op(k @ ('+' | '*'), a, b) = t else {
        return None;
    };
    let a = residues(a, names, m, remaining)?;
    let b = residues(b, names, m, remaining)?;
    let mut out = 0;
    for i in 0..m {
        if (a >> i) & 1 == 0 {
            continue;
        }
        for j in 0..m {
            if (b >> j) & 1 != 0 {
                out |= 1u64 << (if *k == '+' { i + j } else { i * j } % m);
            }
        }
        if out == full {
            break;
        }
    }
    Some(out)
}

pub(super) fn residue(t: &Term, names: &[&str], values: &[u64], m: u64) -> Option<u64> {
    match t {
        Num(n) => Some(n % m),
        Name(x) => Some(values[names.iter().position(|&id| id == x)?]),
        Op(k @ ('+' | '*'), a, b) => {
            let a = residue(a, names, values, m)?;
            let b = residue(b, names, values, m)?;
            Some(if *k == '+' { a + b } else { a * b } % m)
        }
        // Natural subtraction stops at zero, so it need not preserve residues.
        _ => None,
    }
}

// Export the same finite case split. Rewrite each sum or product from
// outside in so the proof assistant exposes every input's remainder.
struct Split<'a> {
    modulus: u64,
    inputs: Vec<&'a str>,
    equations: Vec<Equation>,
}

struct Equation {
    premise: Option<String>,
    left: String,
    right: String,
    operations: Vec<(&'static str, String, String)>,
}

pub(super) fn expression(
    term: &Term,
    rename: fn(&str) -> Option<String>,
    ops: &mut Vec<(&'static str, String, String)>,
    modulus: u64,
) -> Option<String> {
    match term {
        Name(x) => rename(x),
        Num(n) => Some(n.to_string()),
        Op(k @ ('+' | '*'), a, b) => {
            let multiple = **a == Num(modulus) && matches!(**b, Name(_));
            let a = expression(a, rename, ops, modulus)?;
            let b = expression(b, rename, ops, modulus)?;
            let text = format!("({a} {k} {b})");
            let rule = if *k == '+' {
                "add_mod"
            } else if multiple {
                "mul_mod_right"
            } else {
                "mul_mod"
            };
            let rule = (rule, a, b);
            if !ops.contains(&rule) {
                ops.push(rule);
            }
            Some(text)
        }
        _ => None,
    }
}

impl Checker {
    fn remainder_split(
        &self,
        law: &str,
        steps: &[Line<'_>],
        rename: fn(&str) -> Option<String>,
    ) -> Option<Split<'_>> {
        let mut term = self.arithmetic_law(law, steps)?;
        let mut inputs = vec![];
        let mut claims = vec![];
        while let Bind(All, x, ty, body) = term {
            if **ty == name("Nat") {
                inputs.push(x.as_str());
            } else if let Op('=', a, b) = self.normal(ty).ok()? {
                if reduce(&a, 2).is_some() && reduce(&b, 2).is_some() {
                    claims.push((Some(rename(x)?), Op('=', a, b)));
                }
            }
            term = body;
        }
        // Refuting A != B or C != D requires both equalities at once.
        let mut conclusion = self.normal(term).ok()?;
        while let Op('∨', first, rest) = conclusion {
            let Op('≠', a, b) = *first else { return None };
            claims.push((None, Op('=', a, b)));
            conclusion = *rest;
        }
        if let Op('≠', a, b) = conclusion {
            claims.push((None, Op('=', a, b)));
        } else if claims.iter().any(|(id, _)| id.is_none()) {
            return None;
        }
        let conditions: Vec<_> = claims.iter().map(|(_, t)| t).collect();
        let modulus = conflict(&inputs, &conditions)?;
        let mut equations = vec![];
        for (premise, claim) in &claims {
            let Op('=', a, b) = claim else { return None };
            let mut operations = vec![];
            let left = expression(a, rename, &mut operations, modulus)?;
            let right = expression(b, rename, &mut operations, modulus)?;
            operations.reverse();
            equations.push(Equation {
                premise: premise.clone(),
                left,
                right,
                operations,
            });
        }
        // Only omit variables whose products we explicitly rewrite to zero.
        fn needed(t: &Term, x: &str, m: u64) -> bool {
            match t {
                Op('*', a, b) if **a == Num(m) && matches!(**b, Name(_)) => false,
                Op(_, a, b) => needed(a, x, m) || needed(b, x, m),
                _ => t.contains(x),
            }
        }
        inputs.retain(|x| conditions.iter().any(|t| needed(t, x, modulus)));
        if inputs.is_empty() || modulus.checked_pow(inputs.len() as u32)? > 128 {
            return None;
        }
        Some(Split {
            modulus,
            inputs,
            equations,
        })
    }

    pub(in crate::certify) fn lean_remainders(
        &self,
        law: &str,
        steps: &[Line<'_>],
    ) -> Option<String> {
        let Split {
            modulus: m,
            inputs,
            equations,
        } = self.remainder_split(law, steps, |x| Some(x.into()))?;
        let mut proof = String::new();
        // Preserve the public binder names even for unrelated assumptions.
        let mut term = self.arithmetic_law(law, steps)?;
        while let Bind(All, x, ty, body) = term {
            if **ty != name("Nat")
                && x != "_"
                && !equations.iter().any(|e| e.premise.as_ref() == Some(x))
            {
                proof.push_str(&format!("\n  have _ := {x}"));
            }
            term = body;
        }
        let mut mods = vec![];
        for (i, eq) in equations.iter().enumerate() {
            let Equation { left, right, .. } = eq;
            let source = if let Some(id) = &eq.premise {
                id.clone()
            } else {
                if i + 1 == equations.len() {
                    proof.push_str(&format!("\n  intro beanEq{i}"));
                } else {
                    proof.push_str(&format!("\n  by_cases beanEq{i} : {left} = {right}\n  case neg => exact Or.inl beanEq{i}\n  right"));
                }
                format!("beanEq{i}")
            };
            let fact = format!("beanMod{i}");
            proof.push_str(&format!("\n  have {fact} : {left} % {m} = {right} % {m} := congrArg (fun n : Nat => n % {m}) {source}"));
            for (rule, a, b) in &eq.operations {
                proof.push_str(&format!("\n  rw [Nat.{rule} {a} {b}] at {fact}"));
            }
            mods.push(fact);
        }
        let mut cases = vec![];
        for (i, x) in inputs.iter().enumerate() {
            let fact = format!("beanRem{i}");
            let values = (0..m)
                .map(|n| format!("{x} % {m} = {n}"))
                .collect::<Vec<_>>()
                .join(" ∨ ");
            proof.push_str(&format!("\n  have {fact} : {values} := by omega"));
            let choices = vec![fact.as_str(); m as usize].join("|");
            cases.push(format!("rcases {fact} with {choices}"));
        }
        let facts = (0..inputs.len())
            .map(|i| format!("beanRem{i}"))
            .collect::<Vec<_>>();
        cases.push(format!(
            "simp only [{}] at {}",
            facts.join(", "),
            mods.join(" ")
        ));
        cases.push("contradiction".into());
        proof.push_str(&format!("\n  {}", cases.join(" <;> ")));
        Some(proof)
    }

    pub(super) fn rocq_remainders(&self, law: &str, steps: &[Line<'_>]) -> Option<String> {
        let Split {
            modulus: m,
            inputs,
            equations,
        } = self.remainder_split(law, steps, |x| rocq::ident(x).ok())?;
        let mut proof = String::from("  repeat rewrite beanAdd_eq in *.\n");
        for (i, eq) in equations.iter().enumerate() {
            let Equation { left, right, .. } = eq;
            if let Some(id) = &eq.premise {
                proof.push_str(&format!("  pose proof {id} as eq{i}.\n"));
            } else if i + 1 == equations.len() {
                proof.push_str(&format!("  intro eq{i}.\n"));
            } else {
                proof.push_str(&format!("  destruct (Nat.eq_dec {left} {right}) as [eq{i}|ne]; [right|left; exact ne].\n"));
            }
            proof.push_str(&format!("  change ({left} = {right}) in eq{i}. apply (f_equal (fun n => n mod {m})) in eq{i}.\n"));
            for (rule, a, b) in &eq.operations {
                if *rule == "mul_mod_right" {
                    proof.push_str(&format!(
                        "  rewrite (Nat.mul_comm {m} {b}), (Nat.Div0.mod_mul {b} {m}) in eq{i}.\n"
                    ));
                } else {
                    proof.push_str(&format!(
                        "  rewrite (Nat.Div0.{rule} {a} {b} {m}) in eq{i}.\n"
                    ));
                }
            }
        }
        let mut cases = "discriminate".to_string();
        for (i, x) in inputs.iter().enumerate() {
            let x = rocq::ident(x).ok()?;
            proof.push_str(&format!("  pose proof (Nat.mod_upper_bound {x} {m} ltac:(lia)) as bound{i}.\n  remember ({x} mod {m}) as r{i}.\n"));
            cases = format!("do {m} (destruct r{i} as [|r{i}]; [{cases}|]); lia");
        }
        proof.push_str(&format!("  {cases}.\n"));
        Some(proof)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn small_moduli_agree_with_enumeration() {
        let x = name("x");
        let y = name("y");
        let squares = op('+', op('*', x.clone(), x), op('*', y.clone(), y));
        for m in 2u64..=16 {
            for r in 0..m {
                let target = op('+', op('*', Num(m), name("z")), Num(r));
                let possible = (0..m).any(|a| (0..m).any(|b| (a * a + b * b) % m == r));
                assert_eq!(
                    obstruction(&["x", "y", "z"], &squares, &target).is_none(),
                    possible,
                    "remainder {r} modulo {m}"
                );
            }
        }
    }

    #[test]
    fn unsupported_terms_and_incomplete_enumeration_do_not_rule_out_solutions() {
        // (0 - 1) = 0 for naturals. Integer subtraction would give a false conflict.
        assert_eq!(
            obstruction(&["x"], &op('-', name("x"), Num(1)), &Num(0)),
            None
        );
        let too_many = (0..13).map(|i| format!("n{i}")).collect::<Vec<_>>();
        let names = too_many.iter().map(String::as_str).collect::<Vec<_>>();
        let sum = names
            .iter()
            .map(|x| name(x))
            .reduce(|a, b| op('+', a, b))
            .unwrap();
        assert_eq!(
            obstruction(&names, &sum, &op('+', sum.clone(), Num(1))),
            None
        );
        assert_eq!(obstruction(&names, &Num(0), &Num(1)), Some(2));
    }

    #[test]
    fn high_variable_even_quadratics_and_false_neighbors() {
        let vars: Vec<String> = (0..16).map(|i| format!("a{i}")).collect();
        let mut names: Vec<&str> = vars.iter().map(String::as_str).collect();
        names.push("total");

        // Sum of 16 terms a_i * (a_i + 1) is always even, so != 2 * total + 1.
        let even_sum = vars
            .iter()
            .map(|x| op('*', name(x), op('+', name(x), Num(1))))
            .reduce(|a, b| op('+', a, b))
            .unwrap();
        let odd_rhs = op('+', op('*', Num(2), name("total")), Num(1));
        let even_rhs = op('*', Num(2), name("total"));
        assert_eq!(obstruction(&names, &even_sum, &odd_rhs), Some(2));
        // False neighbor: even RHS is satisfiable (a_i = 0, total = 0).
        assert_eq!(obstruction(&names, &even_sum, &even_rhs), None);

        // False neighbor: changing one factor from (a15 + 1) to (a15 + 2) admits a15 = 1, total = 1.
        let mut neighbor_terms: Vec<Term> = vars[..15]
            .iter()
            .map(|x| op('*', name(x), op('+', name(x), Num(1))))
            .collect();
        neighbor_terms.push(op('*', name("a15"), op('+', name("a15"), Num(2))));
        let neighbor_sum = neighbor_terms
            .into_iter()
            .reduce(|a, b| op('+', a, b))
            .unwrap();
        assert_eq!(obstruction(&names, &neighbor_sum, &odd_rhs), None);
    }

    #[test]
    fn high_variable_odd_squares_and_false_neighbor() {
        let vars: Vec<String> = (0..16).map(|i| format!("a{i}")).collect();
        let mut names: Vec<&str> = vars.iter().map(String::as_str).collect();
        names.push("total");

        // Each (2*a_i + 1)^2 = 1 (mod 8), so 16 of them sum to 0 (mod 8).
        // 8 * total + 4 passes mod 2 and mod 4, so the first obstruction is mod 8.
        let odd_squares = vars
            .iter()
            .map(|x| {
                let odd = op('+', op('*', Num(2), name(x)), Num(1));
                op('*', odd.clone(), odd)
            })
            .reduce(|a, b| op('+', a, b))
            .unwrap();
        let four_mod_eight = op('+', op('*', Num(8), name("total")), Num(4));
        let zero_mod_eight = op('*', Num(8), name("total"));
        assert_eq!(obstruction(&names, &odd_squares, &four_mod_eight), Some(8));
        // False neighbor: 16 * 1^2 = 16 = 8 * 2.
        assert_eq!(obstruction(&names, &odd_squares, &zero_mod_eight), None);
    }

    #[test]
    fn high_variable_natural_subtraction() {
        let vars: Vec<String> = (0..16).map(|i| format!("a{i}")).collect();
        let mut names: Vec<&str> = vars.iter().map(String::as_str).collect();
        names.extend(["b", "total"]);

        let even_sum = vars
            .iter()
            .map(|x| op('*', name(x), op('+', name(x), Num(1))))
            .reduce(|a, b| op('+', a, b))
            .unwrap();
        let odd_rhs = op('+', op('*', Num(2), name("total")), Num(1));
        let even_rhs = op('*', Num(2), name("total"));

        // Saturation gives 0 != 2*total + 1 and non-saturating gives even = even + odd.
        let sub_even = op('-', even_sum.clone(), op('*', name("b"), op('+', name("b"), Num(1))));
        assert_eq!(obstruction(&names, &sub_even, &odd_rhs), Some(2));
        // Natural subtraction saturates: 0 - 1 = 0 = 2 * 0 is a real solution.
        let sub_one = op('-', even_sum, Num(1));
        assert_eq!(obstruction(&names, &sub_one, &even_rhs), None);
    }
}
