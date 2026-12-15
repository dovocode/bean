//! Ranges of natural witnesses for comparisons in one variable.
//! None means unsupported. An empty set proves that no witness exists.
mod polynomial;
use super::*;
use std::ops::Range;

type Intervals = Vec<Range<u128>>;
// Finite cuts fit in i128. This sentinel includes the unbounded tail.
const INFINITY: u128 = u128::MAX;

pub(super) fn solutions(claim: &Term) -> Option<Intervals> {
    let Bind(Exists, x, domain, body) = claim else {
        return None;
    };
    if **domain != name("Nat") {
        return None;
    }
    ranges(body, x)
}

// Values satisfying every premise but failing the conclusion. An empty
// result proves the implication only after every premise has been handled.
pub(super) fn exceptions<'a>(c: &'a Context, target: &Term) -> Option<(&'a str, Intervals)> {
    let (x, _) = c.0.iter().find(|(_, ty)| *ty == name("Nat"))?;
    let mut invalid = Vec::new();
    let mut first = 0;
    for valid in ranges(target, x)? {
        if first < valid.start {
            invalid.push(first..valid.start);
        }
        first = valid.end;
    }
    if first < INFINITY {
        invalid.push(first..INFINITY);
    }
    for (id, ty) in &c.0 {
        if id != x {
            invalid = intersection(&invalid, &ranges(ty, x)?);
        }
    }
    Some((x, invalid))
}

impl Checker {
    // When the two sides of a disequality change order, the exported
    // provers can use that boundary to bound x*x in each branch.
    pub(in crate::certify) fn arithmetic_split(
        &self,
        law: &str,
        steps: &[Line<'_>],
    ) -> Option<(&str, u64)> {
        let Bind(All, x, domain, body) = self.arithmetic_law(law, steps)? else {
            return None;
        };
        if **domain != name("Nat") {
            return None;
        }
        let Op('≠', a, b) = &**body else {
            return None;
        };
        let less = ranges(&Op('<', a.clone(), b.clone()), x)?;
        let boundary = if less.first()?.start == 0 {
            less.last()?.end
        } else {
            less.first()?.start
        };
        Some((x, u64::try_from(boundary).ok()?.checked_sub(1)?))
    }
}

pub(super) fn candidates(claim: &Term, limit: usize) -> (impl Iterator<Item = u128>, bool) {
    let ranges = solutions(claim).unwrap_or_else(|| vec![0..INFINITY]);
    let count = ranges.iter().map(|r| r.end - r.start).sum::<u128>();
    (
        ranges.into_iter().flatten().take(limit),
        count > limit as u128,
    )
}

fn ranges(t: &Term, x: &str) -> Option<Intervals> {
    let Op(k, a, b) = t else { return None };
    if matches!(k, '∧' | '∨') {
        let left = ranges(a, x)?;
        let right = ranges(b, x)?;
        return Some(if *k == '∧' {
            intersection(&left, &right)
        } else {
            union(left, right)
        });
    }
    monotone(*k, a, b, x).or_else(|| polynomial::compare(*k, a, b, x))
}

fn monotone(k: char, a: &Term, b: &Term, x: &str) -> Option<Intervals> {
    let (p, n, reversed) = match (a, b) {
        (p, Num(n)) => (p, *n as u128, false),
        (Num(n), p) => (p, *n as u128, true),
        _ => return None,
    };
    let start = first_at_least(p, x, n)?;
    let end = first_at_least(p, x, n + 1)?;
    let mut result = match (k, reversed) {
        ('=', _) => vec![start..end],
        ('≠', _) => vec![0..start, end..INFINITY],
        ('<', false) | ('>', true) => vec![0..start],
        ('≤', false) | ('≥', true) => vec![0..end],
        ('>', false) | ('<', true) => vec![end..INFINITY],
        ('≥', false) | ('≤', true) => vec![start..INFINITY],
        _ => return None,
    };
    result.retain(|r| !r.is_empty());
    Some(result)
}

fn first_at_least(p: &Term, x: &str, target: u128) -> Option<u128> {
    // With nonnegative coefficients, a nonconstant p(n) is at least n.
    // If even p(target) falls short, p is constant (including zero products).
    let (mut low, mut high) = (0, target);
    if value(p, x, high)? < target {
        return Some(INFINITY);
    }
    while low < high {
        let mid = (low + high) / 2;
        if value(p, x, mid)? < target {
            low = mid + 1;
        } else {
            high = mid;
        }
    }
    Some(low)
}

fn value(p: &Term, x: &str, n: u128) -> Option<u128> {
    // Saturation preserves comparisons with every target, even after
    // multiplying by zero. Subtraction would invalidate this property.
    match p {
        Name(id) if id == x => Some(n),
        Num(k) => Some(*k as u128),
        Op('+', a, b) => Some(value(a, x, n)?.saturating_add(value(b, x, n)?)),
        Op('*', a, b) => Some(value(a, x, n)?.saturating_mul(value(b, x, n)?)),
        _ => None,
    }
}

fn intersection(mut left: &[Range<u128>], mut right: &[Range<u128>]) -> Intervals {
    let mut out = vec![];
    while let ([a, rest_a @ ..], [b, rest_b @ ..]) = (left, right) {
        let overlap = a.start.max(b.start)..a.end.min(b.end);
        if !overlap.is_empty() {
            out.push(overlap);
        }
        if a.end <= b.end {
            left = rest_a;
        } else {
            right = rest_b;
        }
    }
    out
}

fn union(mut left: Intervals, right: Intervals) -> Intervals {
    left.extend(right);
    left.sort_unstable_by_key(|r| r.start);
    let mut out = Intervals::new();
    for r in left {
        if let Some(last) = out.last_mut().filter(|last| last.end >= r.start) {
            last.end = last.end.max(r.end);
        } else {
            out.push(r);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn intervals_agree_with_direct_evaluation() {
        for a in 0..=3 {
            for b in 0..=4 {
                let p = op('*', name("x"), op('+', op('*', Num(a), name("x")), Num(b)));
                for bound in 0..=20 {
                    for k in ['=', '≠', '<', '≤', '>', '≥'] {
                        let f = op(k, p.clone(), Num(bound));
                        let g = op(k, Num(bound), p.clone());
                        let either = ranges(&op('∨', f.clone(), g.clone()), "x").unwrap();
                        let both = ranges(&op('∧', f.clone(), g.clone()), "x").unwrap();
                        let forward = ranges(&f, "x").unwrap();
                        for x in 0..=22 {
                            let y = x * (a * x + b);
                            let compare = |u, v| match k {
                                '=' => u == v,
                                '≠' => u != v,
                                '<' => u < v,
                                '≤' => u <= v,
                                '>' => u > v,
                                _ => u >= v,
                            };
                            let holds =
                                |set: &Intervals| set.iter().any(|r| r.contains(&(x as u128)));
                            let l = compare(y, bound);
                            let r = compare(bound, y);
                            assert_eq!(holds(&forward), l);
                            assert_eq!(holds(&either), l || r);
                            assert_eq!(holds(&both), l && r);
                        }
                    }
                }
            }
        }
    }
}
