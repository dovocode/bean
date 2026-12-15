//! Search a finite set of natural witnesses. Only bounds forced by the
//! claim may limit a refutation. A work limit can only stop the search.
use super::*;

pub(super) enum Outcome {
    Found(Vec<u64>),
    Impossible,
}

pub(super) fn witnesses(mut claim: &Term) -> Option<(Vec<&str>, &Term)> {
    let mut names = Vec::new();
    while let Bind(Exists, x, ty, body) = claim {
        if **ty != name("Nat") || names.contains(&x.as_str()) {
            return None;
        }
        names.push(x.as_str());
        claim = body;
    }
    (!names.is_empty()).then_some((names, claim))
}

pub(super) fn search(claim: &Term) -> Option<Outcome> {
    let (names, condition) = witnesses(claim)?;
    search_region(&names, &[condition]).or_else(|| unbounded(&names, &[condition]))
}

// An exception satisfies every premise and the negation of the conclusion.
pub(super) fn exceptions<'a>(ctx: &'a Context, target: &Term) -> Option<(Vec<&'a str>, Outcome)> {
    let mut names = Vec::new();
    let mut conditions = Vec::new();
    for (id, ty) in &ctx.0 {
        if *ty == name("Nat") {
            if names.contains(&id.as_str()) {
                return None;
            }
            names.push(id.as_str());
        } else {
            conditions.push(ty);
        }
    }
    if names.is_empty() {
        return None;
    }
    let Some(failure) = negate(target) else {
        // Contradictory premises prove any conclusion, including False.
        modular::conflict(&names, &conditions)?;
        return Some((names, Outcome::Impossible));
    };
    conditions.push(&failure);
    let result = search_region(&names, &conditions).or_else(|| unbounded(&names, &conditions))?;
    Some((names, result))
}

// A modular conflict in any required equation rules out the entire system.
// A matching residue is only a guess. Check small inputs as actual naturals.
fn unbounded(names: &[&str], conditions: &[&Term]) -> Option<Outcome> {
    if modular::conflict(names, conditions).is_some() {
        return Some(Outcome::Impossible);
    }
    // Share one work budget across increasingly large trials. Even the
    // largest literal range is only a subset of the natural numbers.
    let mut budget = 0..10_000;
    for bits in [3, 6, 12, 24, 48, 64] {
        let hi = (1u128 << bits) - 1;
        let initial = vec![Span { lo: 0, hi }; names.len()];
        if let found @ Outcome::Found(_) = search_box(names, conditions, initial, &mut budget)? {
            return Some(found);
        }
    }
    None
}

fn negate(t: &Term) -> Option<Term> {
    if let Bind(All, x, premise, conclusion) = t {
        if x == "_" && **conclusion == name("False") {
            return Some(*premise.clone());
        }
    }
    let Op(k, a, b) = t else { return None };
    let opposite = match k {
        '∧' => return Some(op('∨', negate(a)?, negate(b)?)),
        '∨' => return Some(op('∧', negate(a)?, negate(b)?)),
        '=' => '≠',
        '≠' => '=',
        '<' => '≥',
        '≤' => '>',
        '>' => '≤',
        '≥' => '<',
        _ => return None,
    };
    Some(Op(opposite, a.clone(), b.clone()))
}

fn search_region(names: &[&str], conditions: &[&Term]) -> Option<Outcome> {
    let mut bounds = vec![None; names.len()];
    for condition in conditions {
        collect_bounds(condition, names, &mut bounds);
    }
    let (known, initial): (Vec<_>, Vec<_>) = names
        .iter()
        .copied()
        .zip(bounds)
        .filter_map(|(id, hi)| {
            Some((
                id,
                Span {
                    lo: 0,
                    hi: hi? as u128,
                },
            ))
        })
        .unzip();
    if known.len() != names.len() {
        // A contradiction among bounded inputs holds for every value of
        // the others. Never report a witness from a partial assignment.
        return conditions
            .iter()
            .any(|t| possible(t, &known, &initial) == Some(false))
            .then_some(Outcome::Impossible);
    }
    search_box(names, conditions, initial, &mut (0..10_000))
}

fn search_box(
    names: &[&str],
    conditions: &[&Term],
    initial: Vec<Span>,
    budget: &mut std::ops::Range<usize>,
) -> Option<Outcome> {
    let mut pending = vec![initial];
    'search: for _ in budget {
        let Some(mut region) = pending.pop() else {
            return Some(Outcome::Impossible);
        };
        let mut exact = true;
        for condition in conditions {
            if !narrow(condition, names, &mut region) {
                continue 'search;
            }
        }
        // Check every premise on the final region. A later constraint can
        // narrow an earlier interval to a point that violates that premise.
        for condition in conditions {
            match possible(condition, names, &region) {
                Some(false) => continue 'search,
                Some(true) => {}
                // A product may overflow here but fit in a smaller region.
                None => exact = false,
            }
        }
        let i = (0..region.len()).max_by_key(|&i| region[i].hi - region[i].lo)?;
        let Span { lo, hi } = region[i];
        if lo == hi {
            if !exact {
                return None;
            }
            return Some(Outcome::Found(region.iter().map(|r| r.lo as u64).collect()));
        }
        let mid = (lo + hi) / 2;
        let mut upper = region.clone();
        upper[i].lo = mid + 1;
        region[i].hi = mid;
        pending.push(upper);
        pending.push(region);
    }
    None
}

fn collect_bounds(t: &Term, names: &[&str], bounds: &mut [Option<u64>]) {
    let Op(k, a, b) = t else { return };
    if *k == '∧' {
        collect_bounds(a, names, bounds);
        collect_bounds(b, names, bounds);
        return;
    }
    // A bound on a sum of naturals also bounds every summand. Neither
    // disjunctions nor products with possibly zero factors give this rule.
    if matches!(k, '=' | '≤' | '<') {
        if let Num(n) = **b {
            limit(a, n, *k == '=' && n > 0, names, bounds);
        }
    }
    if matches!(k, '=' | '≥' | '>') {
        if let Num(n) = **a {
            limit(b, n, *k == '=' && n > 0, names, bounds);
        }
    }
}

fn limit(t: &Term, n: u64, positive: bool, names: &[&str], bounds: &mut [Option<u64>]) {
    match t {
        Name(x) => {
            if let Some(i) = names.iter().position(|&id| id == x) {
                bounds[i] = Some(bounds[i].unwrap_or(n).min(n));
            }
        }
        Op('+', a, b) => {
            // Either summand can be zero, even when the sum is positive.
            limit(a, n, false, names, bounds);
            limit(b, n, false, names, bounds);
        }
        Op('*', a, b) => match (&**a, &**b) {
            (Num(c), p) | (p, Num(c)) if *c > 0 => limit(p, n / c, positive, names, bounds),
            (p, q) if p == q => limit(p, n.isqrt(), positive, names, bounds),
            // Both factors of a positive natural product lie in 1..=n.
            (p, q) if positive => {
                limit(p, n, true, names, bounds);
                limit(q, n, true, names, bounds);
            }
            _ => {}
        },
        _ => {}
    }
}

#[derive(Clone, Copy)]
struct Span {
    lo: u128,
    hi: u128,
}

fn span(t: &Term, names: &[&str], region: &[Span]) -> Option<Span> {
    match t {
        Name(x) => Some(region[names.iter().position(|&id| id == x)?]),
        Num(n) => Some(Span {
            lo: *n as u128,
            hi: *n as u128,
        }),
        Op(k, a, b) => {
            let a = span(a, names, region)?;
            let b = span(b, names, region)?;
            let (lo, hi) = match k {
                '+' => (a.lo.checked_add(b.lo)?, a.hi.checked_add(b.hi)?),
                '*' => (a.lo.checked_mul(b.lo)?, a.hi.checked_mul(b.hi)?),
                '-' => (a.lo.saturating_sub(b.hi), a.hi.saturating_sub(b.lo)),
                _ => return None,
            };
            Some(Span { lo, hi })
        }
        _ => None,
    }
}

// If k * x equals a value in [lo, hi], x must be in
// [ceil(lo / k), floor(hi / k)]. This can skip millions of empty boxes.
fn narrow(t: &Term, names: &[&str], region: &mut [Span]) -> bool {
    if let Op('∧', a, b) = t {
        return narrow(a, names, region) && narrow(b, names, region);
    }
    let Op(cmp @ ('=' | '≤' | '<' | '≥' | '>'), a, b) = t else {
        return true;
    };
    for (side, value, reversed) in [(a, b, false), (b, a, true)] {
        let (x, k) = match &**side {
            Name(x) => (x, 1),
            Op('*', c, v) => match (&**c, &**v) {
                (Num(k), Name(x)) | (Name(x), Num(k)) if *k > 0 => (x, *k as u128),
                _ => continue,
            },
            _ => continue,
        };
        let Some(i) = names.iter().position(|&id| id == x) else {
            continue;
        };
        let Some(value) = span(value, names, region) else {
            continue;
        };
        let r = &mut region[i];
        let strict = matches!(cmp, '<' | '>') as u128;
        if *cmp == '=' || matches!(cmp, '>' | '≥') != reversed {
            r.lo = r.lo.max(value.lo.saturating_add(strict).div_ceil(k));
        }
        if *cmp == '=' || matches!(cmp, '<' | '≤') != reversed {
            let Some(upper) = value.hi.checked_sub(strict) else {
                return false;
            };
            r.hi = r.hi.min(upper / k);
        }
        if r.lo > r.hi {
            return false;
        }
    }
    true
}

fn possible(t: &Term, names: &[&str], region: &[Span]) -> Option<bool> {
    let Op(k, a, b) = t else { return None };
    match k {
        '∧' => return Some(possible(a, names, region)? && possible(b, names, region)?),
        '∨' => return Some(possible(a, names, region)? || possible(b, names, region)?),
        _ => {}
    }
    let a = span(a, names, region)?;
    let b = span(b, names, region)?;
    Some(match k {
        '=' => a.lo <= b.hi && b.lo <= a.hi,
        '≠' => a.lo != b.hi || a.hi != b.lo,
        '≤' => a.lo <= b.hi,
        '<' => a.lo < b.hi,
        '≥' => a.hi >= b.lo,
        '>' => a.hi > b.lo,
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn inferred_bounds_agree_with_enumeration() {
        let x = name("x");
        let y = name("y");
        let product = op('*', x.clone(), y.clone());
        let squares = op(
            '+',
            op('*', x.clone(), x.clone()),
            op('*', y.clone(), y.clone()),
        );
        let larger = op('>', x.clone(), Num(1));
        let ordered = op('<', x, y);
        for total in 1..=100 {
            for expr in [&product, &squares] {
                let equation = op('=', Num(total), expr.clone());
                let works = |a: u64, b: u64| {
                    a > 1
                        && a < b
                        && (if expr == &product {
                            a * b
                        } else {
                            a * a + b * b
                        }) == total
                };
                match search_region(&["x", "y"], &[&equation, &larger, &ordered]).unwrap() {
                    Outcome::Found(values) => assert!(works(values[0], values[1])),
                    Outcome::Impossible => {
                        assert!(!(0..=total).any(|a| (0..=total).any(|b| works(a, b))))
                    }
                }
            }
        }
    }

    #[test]
    fn a_zero_factor_can_leave_an_input_unbounded() {
        let product = op('*', name("x"), name("y"));
        let zero = op('=', product.clone(), Num(0));
        let sum = op('=', op('+', product.clone(), Num(1)), Num(1));
        let alternative = op('∨', op('=', product, Num(1)), zero.clone());
        for condition in [zero, sum, alternative] {
            assert!(search_region(&["x", "y"], &[&condition]).is_none());
            let large = op('=', name("x"), Num(9999));
            let small = op('=', name("y"), Num(0));
            assert!(matches!(
                search_region(&["x", "y"], &[&condition, &large, &small]),
                Some(Outcome::Found(values)) if values == [9999, 0]
            ));
        }
    }

    #[test]
    fn bounded_products_and_natural_subtraction_agree_with_enumeration() {
        for total in 0..=12 {
            for target in 0..=40 {
                let x = name("x");
                let y = name("y");
                let score = op('-', op('*', x.clone(), y.clone()), x.clone());
                let condition = op(
                    '∧',
                    op('=', Num(total), op('+', x, y)),
                    op('=', score, Num(target)),
                );
                let claim = bind(
                    Exists,
                    "x",
                    name("Nat"),
                    bind(Exists, "y", name("Nat"), condition),
                );
                let works = |x: u64| x <= total && (x * (total - x)).saturating_sub(x) == target;
                match search(&claim).unwrap() {
                    Outcome::Found(values) => {
                        assert!(works(values[0]) && values[0] + values[1] == total)
                    }
                    Outcome::Impossible => assert!(!(0..=total).any(works)),
                }
            }
        }
    }

    #[test]
    fn exhaustion_and_overflow_cannot_refute_a_claim() {
        let x = name("x");
        let square = op('*', x.clone(), x.clone());
        let upper = op('≤', x.clone(), Num(u64::MAX));
        let cube = op('*', x.clone(), square);
        let one = op('=', cube.clone(), Num(1));
        assert!(matches!(
            search_region(&["x"], &[&upper, &one]),
            Some(Outcome::Found(values)) if values == [1]
        ));
        let zero = op('=', cube, Num(0));
        let successor = op('=', x.clone(), op('+', x, Num(1)));
        assert!(matches!(
            search_region(&["x"], &[&upper, &zero]),
            Some(Outcome::Found(values)) if values == [0]
        ));
        assert!(!matches!(
            search_region(&["x"], &[&upper, &successor]),
            Some(Outcome::Found(_))
        ));
        // The fallback finds zero directly and proves x = x + 1 impossible modulo two.
        assert!(
            matches!(unbounded(&["x"], &[&upper, &zero]), Some(Outcome::Found(values)) if values == [0])
        );
        assert!(matches!(
            unbounded(&["x"], &[&upper, &successor]),
            Some(Outcome::Impossible)
        ));
    }
}
