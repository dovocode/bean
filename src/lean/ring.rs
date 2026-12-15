//! Exact Multivariate Polynomial Ring Normalizer over Canonical E-Graph Class IDs.
//!
//! Normalizes integer arithmetic expressions built from `+`, `-`, unary `-`, `*`, and integer
//! constants into canonical sorted sums of monomials (`BTreeMap<Vec<Id>, BigInt>`).
//! Proves nonlinear polynomial identities such as:
//!   - `(a + b) * (a + b) == a * a + 2 * a * b + b * b`
//!   - `(a - b) * (a + b) == a * a - b * b`
//!   - `2 * sum_to(n) == n * (n + 1)` (combined with structural induction)

use std::collections::{BTreeMap, HashSet};

use super::ast::{BinOp, UnOp};
use super::egraph::{EGraph, ENode, Id};
use crate::prove::rat::BigInt;

/// Canonical polynomial: sorted monomial (sorted list of canonical E-class IDs) -> non-zero BigInt coeff.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Poly {
    terms: BTreeMap<Vec<Id>, BigInt>,
}

impl Poly {
    fn zero() -> Self {
        Self {
            terms: BTreeMap::new(),
        }
    }

    fn constant(c: BigInt) -> Self {
        let mut terms = BTreeMap::new();
        if !c.is_zero() {
            terms.insert(Vec::new(), c);
        }
        Self { terms }
    }

    fn var(id: Id) -> Self {
        let mut terms = BTreeMap::new();
        terms.insert(vec![id], BigInt::one());
        Self { terms }
    }

    fn add(&self, other: &Self) -> Self {
        let mut terms = self.terms.clone();
        for (mon, coeff) in &other.terms {
            let next = match terms.get(mon) {
                Some(prev) => prev + coeff,
                None => coeff.clone(),
            };
            if next.is_zero() {
                terms.remove(mon);
            } else {
                terms.insert(mon.clone(), next);
            }
        }
        Self { terms }
    }

    fn neg(&self) -> Self {
        let terms = self
            .terms
            .iter()
            .map(|(m, c)| (m.clone(), -c))
            .collect();
        Self { terms }
    }

    fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }

    fn mul(&self, other: &Self) -> Self {
        if self.terms.is_empty() || other.terms.is_empty() {
            return Self::zero();
        }
        // Cap monomial explosion on pathological deep products
        if self.terms.len() * other.terms.len() > 256 {
            return Self::zero();
        }
        let mut terms: BTreeMap<Vec<Id>, BigInt> = BTreeMap::new();
        for (m1, c1) in &self.terms {
            for (m2, c2) in &other.terms {
                let mut m = Vec::with_capacity(m1.len() + m2.len());
                m.extend_from_slice(m1);
                m.extend_from_slice(m2);
                m.sort_unstable();
                let prod = c1 * c2;
                let next = match terms.get(&m) {
                    Some(prev) => prev + &prod,
                    None => prod,
                };
                if next.is_zero() {
                    terms.remove(&m);
                } else {
                    terms.insert(m, next);
                }
            }
        }
        Self { terms }
    }

    fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }
}

/// Checks whether `a` and `b` are provably equal as multivariate polynomials over the E-Graph.
/// Extracts candidate polynomial expansions from each e-class (respecting cycles via `visiting`)
/// and checks if any pair normalizes to the exact same canonical polynomial.
pub fn ring_proves_equal(eg: &EGraph, a: Id, b: Id) -> bool {
    let ra = eg.find_immut(a);
    let rb = eg.find_immut(b);
    if ra == rb {
        return true;
    }
    let mut vis_a = HashSet::new();
    let polys_a = extract_polys(eg, ra, &mut vis_a, 12);
    let mut vis_b = HashSet::new();
    let polys_b = extract_polys(eg, rb, &mut vis_b, 12);
    for pa in &polys_a {
        for pb in &polys_b {
            if pa.sub(pb).is_zero() {
                return true;
            }
        }
    }
    false
}

/// Extracts up to a small bounded set of equivalent polynomial normal forms for e-class `cid`.
/// Always prefers expanded arithmetic representations (`Int`, `Add`, `Sub`, `Mul`, `Neg`)
/// and falls back to treating `cid` itself as an opaque ring atom `var(cid)`.
fn extract_polys(eg: &EGraph, cid: Id, visiting: &mut HashSet<Id>, depth: usize) -> Vec<Poly> {
    let root = eg.find_immut(cid);
    if depth == 0 || !visiting.insert(root) {
        return vec![Poly::var(root)];
    }

    // If the e-class contains a concrete integer constant, its exact polynomial is just that constant!
    for node in eg.class_nodes(root) {
        if let ENode::Int(k) = node {
            visiting.remove(&root);
            return vec![Poly::constant(BigInt::from_i64(*k))];
        }
    }

    let mut out: Vec<Poly> = Vec::new();
    let mut has_opaque = false;
    for node in eg.class_nodes(root) {
        if out.len() >= 32 {
            break;
        }
        let mut per_node = 0usize;
        match node {
            ENode::Int(k) => {
                push_unique(&mut out, Poly::constant(BigInt::from_i64(*k)));
            }
            ENode::UnOp(UnOp::Neg, x) => {
                for px in extract_polys(eg, *x, visiting, depth - 1) {
                    push_unique(&mut out, px.neg());
                    per_node += 1;
                    if per_node >= 8 || out.len() >= 32 {
                        break;
                    }
                }
            }
            ENode::BinOp(op @ (BinOp::Add | BinOp::Sub | BinOp::Mul), x, y) => {
                let pxs = extract_polys(eg, *x, visiting, depth - 1);
                let pys = extract_polys(eg, *y, visiting, depth - 1);
                for px in &pxs {
                    for py in &pys {
                        let combined = match op {
                            BinOp::Add => px.add(py),
                            BinOp::Sub => px.sub(py),
                            BinOp::Mul => {
                                if px.terms.len() * py.terms.len() > 256 {
                                    continue;
                                }
                                px.mul(py)
                            }
                            _ => unreachable!(),
                        };
                        push_unique(&mut out, combined);
                        per_node += 1;
                        if per_node >= 8 || out.len() >= 32 {
                            break;
                        }
                    }
                    if per_node >= 8 || out.len() >= 32 {
                        break;
                    }
                }
            }
            _ => {
                has_opaque = true;
            }
        }
    }

    if out.is_empty() || has_opaque {
        push_unique(&mut out, Poly::var(root));
    }
    visiting.remove(&root);
    out
}

fn push_unique(vec: &mut Vec<Poly>, p: Poly) {
    if !vec.contains(&p) {
        vec.push(p);
    }
}
