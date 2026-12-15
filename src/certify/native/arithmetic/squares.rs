//! Prove a polynomial inequality by splitting its difference into a
//! positive semidefinite quadratic form and nonnegative natural monomials.
//! A failed decomposition says nothing about the sign of the polynomial.
use super::*;
use crate::prove::rat::BigRat;

type Monomial = Vec<usize>;

pub(super) struct Decomposition {
    basis: Vec<Monomial>,
    rows: Vec<Vec<BigRat>>,
}

impl Expansion {
    pub(super) fn proves(&mut self, goal: &Term) -> bool {
        let Some(terms) = self.comparison(goal) else {
            return false;
        };
        certify(&terms).is_some() || (self.atoms.len() <= 3 && split_quadratic(&terms, &mut 32))
    }

    fn comparison(&mut self, goal: &Term) -> Option<BTreeMap<Monomial, BigInt>> {
        let (left, right, strict) = match goal {
            Op('≤', a, b) | Op('≥', b, a) => (a, b, false),
            Op('<', a, b) | Op('>', b, a) => (a, b, true),
            _ => return None,
        };
        // Products are sorted lists of atom IDs. An opaque Nat atom is
        // still nonnegative, even when it represents truncated subtraction.
        let mut terms = self.difference(right, left);
        if strict {
            let constant = terms.entry(vec![]).or_insert_with(BigInt::zero);
            *constant = &*constant - &BigInt::one();
        }
        Some(terms)
    }
}

// Two naturals are ordered, and each is either zero or a successor.
// Rewriting the larger as the smaller plus a gap exposes positive terms
// in odd-degree inequalities. No sampling or induction bound is involved.
pub(super) fn split_pair(goal: &Term) -> bool {
    if !matches!(goal, Op('≤' | '≥' | '<' | '>', ..)) {
        return false;
    }
    let mut names = vec![];
    let mut pending = vec![goal];
    while let Some(t) = pending.pop() {
        match t {
            Name(x) if !names.contains(&x) => names.push(x),
            Name(_) | Num(_) => {}
            Op(_, a, b) => pending.extend([a.as_ref(), b.as_ref()]),
            _ => return false,
        }
    }
    let [a, b] = names.as_slice() else {
        return false;
    };
    let prove = |t: Term| Expansion::default().proves(&t);
    let ordered = |large: &str, small: &str| {
        let gap = name("#gap");
        let case = goal
            .replace(&op('-', name(large), name(small)), &gap)
            .replace(&op('-', name(small), name(large)), &Num(0))
            .sub(large, &op('+', name(small), gap));
        prove(case)
    };
    (ordered(a, b) && ordered(b, a))
        || (prove(goal.sub(a, &Num(0)))
            && prove(goal.sub(b, &Num(0)))
            && prove(
                goal.sub(a, &op('+', name(a), Num(1)))
                    .sub(b, &op('+', name(b), Num(1))),
            ))
}

// In each ordering write the three inputs as x, x + y, x + y + z.
// The new y and z are independent natural gaps, including zero for ties.
pub(super) fn ordered_triples(goal: &Term) -> Option<[[&str; 3]; 6]> {
    let Op('≤' | '≥' | '<' | '>', a, b) = goal else {
        return None;
    };
    let mut inputs = vec![];
    let mut pending = vec![a.as_ref(), b.as_ref()];
    while let Some(t) = pending.pop() {
        match t {
            Name(x) if !inputs.contains(&x.as_str()) => inputs.push(x.as_str()),
            Name(_) | Num(_) => {}
            Op('+' | '*', a, b) => pending.extend([a.as_ref(), b.as_ref()]),
            _ => return None,
        }
    }
    let [a, b, c] = inputs.try_into().ok()?;
    let orders = [
        [a, b, c],
        [a, c, b],
        [b, a, c],
        [b, c, a],
        [c, a, b],
        [c, b, a],
    ];
    for [x, y, z] in orders {
        let case = goal
            .sub(z, &op('+', name(y), name(z)))
            .sub(y, &op('+', name(x), name(y)));
        let terms = Expansion::default().comparison(&case)?;
        if terms.values().any(BigInt::is_neg) {
            return None;
        }
    }
    Some(orders)
}

impl Checker {
    pub(in crate::certify) fn ordered_law(
        &self,
        law: &str,
        steps: &[Line<'_>],
    ) -> Option<[[&str; 3]; 6]> {
        let mut goal = self.arithmetic_law(law, steps)?;
        while let Bind(All, _, _, body) = goal {
            goal = body;
        }
        if Expansion::default().proves(goal) {
            return None;
        }
        ordered_triples(goal)
    }
}

// A real-valued relaxation can miss integer facts like n² >= n. Split on
// the variables of a negative term, then check both regions independently.
// This is a proof rule only. A failed branch never refutes the original law.
fn split_quadratic(terms: &BTreeMap<Monomial, BigInt>, remaining: &mut usize) -> bool {
    if *remaining == 0 || terms.keys().any(|m| m.len() > 2) {
        return false;
    }
    *remaining -= 1;
    let mut cross = None;
    let mut linear = None;
    for (m, c) in terms.iter().filter(|(_, c)| c.is_neg()) {
        match m.as_slice() {
            [x] => linear = Some(*x),
            [x, y] if x != y => {
                if cross.is_none_or(|(_, _, min)| c < min) {
                    cross = Some((*x, *y, c));
                }
            }
            // Negative constant at the origin or negative leading square.
            _ => return false,
        }
    }

    // Substitute x = 0, x = 1 + gap, or x = y + gap. Reuse x's slot
    // for the new independent gap. Distribute over at most two factors.
    let mut check = |x, replacements: &[Option<usize>]| {
        let mut branch = BTreeMap::new();
        for (m, c) in terms {
            let mut products = vec![vec![]];
            for &factor in m {
                if factor == x {
                    let mut next = vec![];
                    for prefix in products {
                        for value in replacements {
                            let mut product = prefix.clone();
                            product.extend(*value);
                            next.push(product);
                        }
                    }
                    products = next;
                } else {
                    for product in &mut products {
                        product.push(factor);
                    }
                }
            }
            for mut product in products {
                product.sort_unstable();
                let sum = branch.entry(product).or_insert_with(BigInt::zero);
                *sum = &*sum + c;
            }
        }
        certify(&branch).is_some() || split_quadratic(&branch, remaining)
    };
    if let Some((x, y, _)) = cross {
        check(x, &[Some(x), Some(y)]) && check(y, &[Some(x), Some(y)])
    } else if let Some(x) = linear {
        check(x, &[]) && check(x, &[Some(x), None])
    } else {
        true
    }
}

fn root(term: &[usize]) -> Option<Monomial> {
    let pairs = term.chunks_exact(2);
    if !pairs.remainder().is_empty() {
        return None;
    }
    pairs.map(|p| (p[0] == p[1]).then_some(p[0])).collect()
}

fn certify(terms: &BTreeMap<Monomial, BigInt>) -> Option<Decomposition> {
    if terms.values().all(|c| !c.is_neg()) {
        return Some(Decomposition {
            basis: vec![],
            rows: vec![],
        });
    }
    let basis: Vec<_> = terms
        .iter()
        .filter(|(_, c)| c.is_pos())
        .filter_map(|(term, c)| Some((root(term)?, c)))
        .collect();
    if basis.is_empty() || basis.len() > 16 {
        return None;
    }
    let n = basis.len();
    let mut gram = vec![vec![BigRat::zero(); n]; n];
    let mut products = BTreeMap::new();
    for (i, (a, coefficient)) in basis.iter().enumerate() {
        gram[i][i] = BigRat::from_int((*coefficient).clone());
        for (j, (b, _)) in basis[..i].iter().enumerate() {
            let mut product = a.clone();
            product.extend(b);
            product.sort_unstable();
            products
                .entry(product)
                .or_insert_with(Vec::new)
                .push((i, j));
        }
    }

    // Each pair contributes twice. Split a shared monomial equally
    // between all pairs, e.g. a²bc = (a²)(bc) = (ab)(ac).
    // We may leave any surplus positive coefficient outside the matrix.
    for pass in 0..3 {
        for (term, c) in terms {
            if c.is_zero() || (c.is_pos() && (pass == 0 || root(term).is_some())) {
                continue;
            }
            let Some(pairs) = products.get(term) else {
                if c.is_neg() {
                    return None;
                }
                continue;
            };
            let share = BigRat::new(c.clone(), BigInt::from_i64(2 * pairs.len() as i64));
            for &(i, j) in pairs {
                let weight = if pass == 2 && c.is_pos() {
                    share
                        .clone()
                        .min(gram[i][i].clone())
                        .min(gram[j][j].clone())
                } else {
                    share.clone()
                };
                gram[i][j] = weight.clone();
                gram[j][i] = weight;
            }
        }
        let mut rows = gram.clone();
        if positive_semidefinite(&mut rows) {
            return Some(Decomposition {
                basis: basis.into_iter().map(|(m, _)| m).collect(),
                rows,
            });
        }
    }
    None
}

// Complete one square per pivot. A zero diagonal is safe only when the
// remaining row vanishes. No tolerances or floating-point approximations.
fn positive_semidefinite(matrix: &mut [Vec<BigRat>]) -> bool {
    for k in 0..matrix.len() {
        let pivot = &matrix[k][k];
        if pivot.is_neg() {
            return false;
        }
        if pivot.is_zero() {
            if matrix[k][k + 1..].iter().any(|c| !c.is_zero()) {
                return false;
            }
            continue;
        }
        let (done, rest) = matrix.split_at_mut(k + 1);
        let row = &done[k];
        for next in rest {
            if next[k].is_zero() {
                continue;
            }
            let scale = &next[k] / &row[k];
            for j in k + 1..row.len() {
                next[j] = &next[j] - &(&scale * &row[j]);
            }
        }
    }
    true
}

// Every pivot row gives one nonnegative square. Clear denominators before
// asking an external checker to reconstruct the inequality over integers.
impl Checker {
    pub(in crate::certify) fn square_hints(
        &self,
        law: &str,
        steps: &[Line<'_>],
        cast: fn(&str) -> Option<String>,
    ) -> Option<Vec<String>> {
        let mut target = self.arithmetic_law(law, steps)?;
        while let Bind(All, _, _, body) = target {
            target = body;
        }
        let mut linear = Expansion::default();
        let Decomposition { basis, rows } = certify(&linear.comparison(target)?)?;
        let mut hints = vec![];
        for (k, row) in rows.iter().enumerate() {
            if row[k].is_zero() {
                continue;
            }
            let scale = row[k..].iter().fold(BigInt::one(), |n, c| {
                &n * &c.den.div_rem(&BigInt::gcd(&n, &c.den)).0
            });
            let weights: Vec<_> = row[k..]
                .iter()
                .map(|c| &c.num * &scale.div_rem(&c.den).0)
                .collect();
            let gcd = weights
                .iter()
                .fold(BigInt::zero(), |g, n| BigInt::gcd(&g, n));
            let mut sum = String::new();
            for (weight, product) in weights.iter().zip(&basis[k..]) {
                if weight.is_zero() {
                    continue;
                }
                if !sum.is_empty() {
                    sum.push_str(if weight.is_neg() { " - " } else { " + " });
                }
                let magnitude = weight.abs().div_rem(&gcd).0;
                let mut factors = vec![];
                if magnitude != BigInt::one() || product.is_empty() {
                    factors.push(magnitude.to_string());
                }
                for &id in product {
                    let Name(x) = &linear.atoms[id] else {
                        return None;
                    };
                    factors.push(cast(x)?);
                }
                sum.push_str(&factors.join(" * "));
            }
            hints.push(sum);
        }
        (!hints.is_empty()).then_some(hints)
    }
}
