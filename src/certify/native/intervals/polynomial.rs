//! Exact signs of a polynomial on the natural numbers. Differences split
//! the domain into monotone runs. Subtraction in Nat adds a split at zero.
use super::{Intervals, INFINITY};
use crate::certify::native::{Term, Term::*};
use crate::prove::rat::BigInt;
use std::cmp::Ordering::{self, Equal, Greater, Less};
use std::ops::Range;

// These limits only disable this optimization. They never truncate a domain.
const MAX_DEGREE: usize = 16;
const MAX_PIECES: usize = 128;

// Coefficients in ascending powers of x. The zero polynomial is empty.
#[derive(Clone)]
struct Polynomial(Vec<BigInt>);

impl Polynomial {
    fn new(mut coefficients: Vec<BigInt>) -> Self {
        while coefficients.last().is_some_and(BigInt::is_zero) {
            coefficients.pop();
        }
        Self(coefficients)
    }

    fn combine(&self, op: char, rhs: &Self) -> Option<Self> {
        let (a, b) = (&self.0, &rhs.0);
        if op == '*' {
            if a.is_empty() || b.is_empty() {
                return Some(Self(vec![]));
            }
            let size = a.len() + b.len() - 1;
            if size > MAX_DEGREE + 1 {
                return None;
            }
            let mut product = vec![BigInt::zero(); size];
            for (i, c) in a.iter().enumerate() {
                for (j, d) in b.iter().enumerate() {
                    product[i + j] = &product[i + j] + &(c * d);
                }
            }
            return Some(Self::new(product));
        }
        let mut sum = a.clone();
        sum.resize(a.len().max(b.len()), BigInt::zero());
        for (c, d) in sum.iter_mut().zip(b) {
            *c = match op {
                '+' => &*c + d,
                '-' => &*c - d,
                _ => return None,
            };
        }
        Some(Self::new(sum))
    }

    fn sign(&self, x: u128) -> Ordering {
        let x = BigInt::from_i128(x as i128);
        let mut value = BigInt::zero();
        for c in self.0.iter().rev() {
            value = &(&value * &x) + c;
        }
        value.cmp(&BigInt::zero())
    }

    // Horner's rule with x + 1 in place of x gives p(x + 1).
    fn difference(&self) -> Option<Self> {
        let mut shifted = Self(vec![]);
        for c in self.0.iter().rev() {
            shifted = shifted
                .combine('*', &Self(vec![BigInt::one(), BigInt::one()]))?
                .combine('+', &Self::new(vec![c.clone()]))?;
        }
        shifted.combine('-', self)
    }

    // Return cuts including both endpoints. On each [a,b), the sign is
    // constant. The extra endpoint b is needed to check the last step a -> b.
    fn cuts(&self, lo: u128, hi: u128) -> Option<Vec<u128>> {
        if self.0.len() <= 1 || hi <= lo + 1 {
            return Some(vec![lo, hi]);
        }
        let runs = self.difference()?.cuts(lo, hi)?;
        let mut cuts = vec![lo, hi];
        for pair in runs.windows(2) {
            let (a, b) = (pair[0], pair[1]);
            let (left, right) = (self.sign(a), self.sign(b));
            if left == right {
                continue;
            }
            // A monotone run can enter zero and leave it, or jump over it.
            for start in [true, false] {
                let (mut low, mut high) = (a, b);
                while low + 1 < high {
                    let mid = (low + high) / 2;
                    let sign = self.sign(mid);
                    let before = if start { sign == left } else { sign != right };
                    if before {
                        low = mid;
                    } else {
                        high = mid;
                    }
                }
                cuts.push(high);
            }
        }
        cuts.sort_unstable();
        cuts.dedup();
        Some(cuts)
    }

    fn signs(&self, range: Range<u128>) -> Option<Vec<(Range<u128>, Ordering)>> {
        let Some((leading, rest)) = self.0.split_last() else {
            return Some(vec![(range, Equal)]);
        };
        // For x greater than the sum of all lower coefficient magnitudes,
        // the leading term dominates their sum, since |leading| >= 1.
        let bound = match rest
            .iter()
            .try_fold(1i128, |n, c| n.checked_add(c.abs().to_i128()?))
        {
            Some(bound) => bound as u128,
            None => {
                // A coefficient can exceed the range of a cut even when all
                // roots fit. Prove dominance at the last representable cut.
                // Each lower term then grows more slowly than the leading one.
                let last = BigInt::from_i128(i128::MAX);
                let margin = rest
                    .iter()
                    .rev()
                    .fold(leading.abs(), |v, c| &(&v * &last) - &c.abs());
                if !margin.is_pos() {
                    return None;
                }
                i128::MAX as u128
            }
        };
        if range.start >= bound {
            return Some(vec![(range, leading.cmp(&BigInt::zero()))]);
        }
        let mut cuts = self.cuts(range.start, range.end.min(bound))?;
        cuts.push(range.end);
        cuts.dedup();
        Some(
            cuts.windows(2)
                .map(|p| (p[0]..p[1], self.sign(p[0])))
                .collect(),
        )
    }
}

type Pieces = Vec<(Range<u128>, Polynomial)>;

fn pieces(t: &Term, x: &str) -> Option<Pieces> {
    let (op, a, b) = match t {
        Num(n) => {
            return Some(vec![(
                0..INFINITY,
                Polynomial::new(vec![BigInt::from_i128(*n as i128)]),
            )])
        }
        Name(id) if id == x => {
            return Some(vec![(
                0..INFINITY,
                Polynomial(vec![BigInt::zero(), BigInt::one()]),
            )])
        }
        Op(k @ ('+' | '-' | '*'), a, b) => (*k, a, b),
        _ => return None,
    };
    let mut result = vec![];
    for (range, p) in combine(op, pieces(a, x)?, pieces(b, x)?)? {
        if op == '-' {
            for (part, sign) in p.signs(range)? {
                result.push((
                    part,
                    if sign == Greater {
                        p.clone()
                    } else {
                        Polynomial(vec![])
                    },
                ));
            }
        } else {
            result.push((range, p));
        }
        if result.len() > MAX_PIECES {
            return None;
        }
    }
    Some(result)
}

fn combine(op: char, left: Pieces, right: Pieces) -> Option<Pieces> {
    let mut result = vec![];
    for (a, p) in left {
        for (b, q) in &right {
            let overlap = a.start.max(b.start)..a.end.min(b.end);
            if !overlap.is_empty() {
                result.push((overlap, p.combine(op, q)?));
            }
        }
    }
    Some(result)
}

pub(super) fn compare(k: char, a: &Term, b: &Term, x: &str) -> Option<Intervals> {
    let mut result = vec![];
    // Only the final comparison uses signed subtraction.
    for (range, p) in combine('-', pieces(a, x)?, pieces(b, x)?)? {
        for (part, sign) in p.signs(range)? {
            if match k {
                '=' => sign == Equal,
                '≠' => sign != Equal,
                '<' => sign == Less,
                '≤' => sign != Greater,
                '>' => sign == Greater,
                '≥' => sign != Less,
                _ => return None,
            } {
                result.push(part);
            }
        }
    }
    Some(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::certify::native::{name, op};

    #[test]
    fn signs_match_direct_evaluation_at_and_between_roots() {
        // Include repeated roots, zero coefficients and changes of direction.
        for a in -3..=5 {
            for b in -4..=4 {
                for c in -3..=3 {
                    let p = Polynomial::new([a, b, c, -2, 1].map(BigInt::from_i128).into());
                    let parts = p.signs(0..INFINITY).unwrap();
                    assert_eq!(parts[0].0.start, 0);
                    assert_eq!(parts.last().unwrap().0.end, INFINITY);
                    assert!(parts
                        .windows(2)
                        .all(|pair| pair[0].0.end == pair[1].0.start));
                    for n in 0i128..=40 {
                        let value = a + b * n + c * n * n - 2 * n * n * n + n * n * n * n;
                        let actual = parts
                            .iter()
                            .find(|(r, _)| r.contains(&(n as u128)))
                            .unwrap()
                            .1;
                        assert_eq!(actual, value.cmp(&0), "{a} {b} {c} at {n}");
                    }
                }
            }
        }
    }

    #[test]
    fn nested_natural_differences_are_clamped_before_multiplication() {
        for a in 0..=7 {
            for b in 0..=7 {
                let left = op('*', op('-', name("x"), Num(a)), op('-', Num(b), name("x")));
                let right = op('-', Num(5), name("x"));
                for k in ['=', '≠', '<', '≤', '>', '≥'] {
                    let ranges = compare(k, &left, &right, "x").unwrap();
                    for n in 0u64..=12 {
                        let x = n.saturating_sub(a) * b.saturating_sub(n);
                        let y = 5u64.saturating_sub(n);
                        let expected = match k {
                            '=' => x == y,
                            '≠' => x != y,
                            '<' => x < y,
                            '≤' => x <= y,
                            '>' => x > y,
                            _ => x >= y,
                        };
                        assert_eq!(
                            ranges.iter().any(|r| r.contains(&(n as u128))),
                            expected,
                            "{a} {b} {k} at {n}"
                        );
                    }
                }
            }
        }
    }
}
