//! Equations such as x*x = 2*y*y that only the zero pair solves.
//!
//! Let P be a polynomial with integer coefficients in two natural inputs
//! where every term has the same degree d. Suppose P(x, y) = 0 for naturals
//! that are not both zero, and let g be their greatest common divisor. Then
//! P(x/g, y/g) = P(x, y) / g^d = 0, and x/g and y/g share no factor. So for
//! every prime p they are not both multiples of p, and their remainders are
//! a pair other than (0, 0) where P is a multiple of p. When one prime has
//! no such pair among its nonzero pairs, only x = y = 0 solves P = 0.
//! A premise that makes one input positive then rules the equation out.
use super::*;

mod export;

// The prime whose remainders rule out one equation of the claim.
pub(super) fn modulus(c: &Context, target: &Term) -> Option<u64> {
    // False premises prove any target, so each premise is a candidate too.
    let denied = match target {
        Op('≠', a, b) => Some((c.0.len(), &**a, &**b)),
        Bind(All, h, premise, end) if h == "_" && **end == name("False") => match &**premise {
            Op('=', a, b) => Some((c.0.len(), &**a, &**b)),
            _ => None,
        },
        _ => None,
    };
    let premises = c.0.iter().enumerate().filter_map(|(at, (_, ty))| match ty {
        Op('=', a, b) => Some((at, &**a, &**b)),
        _ => None,
    });
    premises
        .chain(denied)
        .find_map(|(at, a, b)| obstruction(c, at, a, b))
}

fn obstruction(c: &Context, at: usize, left: &Term, right: &Term) -> Option<u64> {
    let mut expansion = arithmetic::Expansion::default();
    let form = expansion.difference(left, right);
    // Reject opaque atoms (including truncated subtraction) and extra inputs.
    let [Name(x), Name(y)] = expansion.atoms.as_slice() else {
        return None;
    };
    let degree = form.keys().next()?.len();
    if degree == 0 || form.keys().any(|term| term.len() != degree) {
        return None;
    }
    let mut guarded = false;
    for input in [x, y] {
        let mut binders = c.0.iter().enumerate().filter(|(_, (id, _))| id == input);
        let (bound, (_, ty)) = binders.next()?;
        if bound >= at || *ty != name("Nat") || binders.next().is_some() {
            return None;
        }
        guarded |= c.0[bound + 1..].iter().any(|(_, ty)| positive(ty, input));
    }
    if !guarded {
        return None;
    }
    // Over a prime field a nonzero pair rescales to (1, 0) or (a, 1).
    // Homogeneity preserves zero under this rescaling. Test the original
    // equation so the same prime works in both external proof checkers.
    let names = [x.as_str(), y.as_str()];
    let mut primes = (2u64..100).filter(|p| (2..*p).all(|q| p % q != 0));
    primes.find(|&p| {
        let unequal = |pair: [u64; 2]| {
            let at = |t| modular::residue(t, &names, &pair, p);
            matches!((at(left), at(right)), (Some(a), Some(b)) if a != b)
        };
        unequal([1, 0]) && (0..p).all(|a| unequal([a, 1]))
    })
}

fn positive(t: &Term, x: &str) -> bool {
    match t {
        Op('∧', a, b) => positive(a, x) || positive(b, x),
        Bind(All, h, premise, end) if h == "_" && **end == name("False") => {
            matches!(&**premise, Op('=', a, b) if positive(&op('≠', *a.clone(), *b.clone()), x))
        }
        Op(k, a, b) => match (k, &**a, &**b) {
            ('<', Num(_), v) | ('>', v, Num(_)) => *v == name(x),
            ('≤' | '=', Num(n), v) | ('≥' | '=', v, Num(n)) => *n > 0 && *v == name(x),
            ('≠', Num(0), v) | ('≠', v, Num(0)) => *v == name(x),
            _ => false,
        },
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn found(context: &[(&str, &str)], target: &str) -> Option<u64> {
        let params = context
            .iter()
            .map(|(x, ty)| (x.to_string(), parse(ty).unwrap()));
        modulus(&Context(params.collect()), &parse(target).unwrap())
    }

    fn proved(context: &[(&str, &str)], target: &str) -> bool {
        found(context, target).is_some()
    }

    const POSITIVE_Y: [(&str, &str); 3] = [("x", "Nat"), ("y", "Nat"), ("h", "0 < y")];

    #[test]
    fn forms_without_rational_zeros_are_ruled_out() {
        for target in [
            "x * x != 2 * y * y",
            "3 * x * x != 5 * y * y",
            "2 * (y * y) != x * x",
            "6 * x * x != 12 * y * y",
            "x * x * x != 2 * y * y * y",
            "x * x != x * y + y * y",
            "(x + y) * (x + y) != 3 * y * y + 2 * x * y",
            "(x * x = 2 * y * y) -> False",
        ] {
            assert!(proved(&POSITIVE_Y, target), "{target}");
        }
        for guard in [
            "x > 0",
            "y is at least 1",
            "x != 0",
            "(0 = y) -> False",
            "y = 7",
            "x < 9 and 2 is at most x",
        ] {
            let context = [("x", "Nat"), ("y", "Nat"), ("h", guard)];
            assert!(proved(&context, "x * x != 2 * y * y"), "{guard}");
        }
        // 2 is not a square modulo 3 or 5, and 5/3 = 6 is not one modulo 13.
        // Modulo 3 every pair solves 6*x*x = 12*y*y, so 5 decides it.
        assert_eq!(found(&POSITIVE_Y, "x * x != 2 * y * y"), Some(3));
        assert_eq!(found(&POSITIVE_Y, "3 * x * x != 5 * y * y"), Some(13));
        assert_eq!(found(&POSITIVE_Y, "6 * x * x != 12 * y * y"), Some(5));
        assert_eq!(found(&POSITIVE_Y, "x * x != x * y + y * y"), Some(2));
        let premise = [
            ("x", "Nat"),
            ("y", "Nat"),
            ("h", "0 < y"),
            ("e", "x * x = 2 * y * y"),
        ];
        assert!(proved(&premise, "False"));
        assert!(proved(&premise, "x = 5"));
    }

    #[test]
    fn solvable_neighbors_stay_unproved() {
        for target in [
            "x * x != 4 * y * y",         // x = 2, y = 1
            "x * x != 2 * y * y + 1",     // x = 3, y = 2
            "x * x != 2 * y",             // x = 2, y = 2
            "x * x - 2 * y * y != 0",     // x = 1, y = 1 after truncation
            "x * x != 2 * y * y - 1",     // x = 1, y = 1
            "x * x + y * y != 2 * x * y", // x = 1, y = 1
            "x * x * y != 2 * y * y * y", // no x*x*x term, yet x = 0 needs y = 0
            "x * x = 2 * y * y",
            "x * x is at most 2 * y * y",
            "False",
        ] {
            assert!(!proved(&POSITIVE_Y, target), "{target}");
        }
        // x = y = 0 solves the equation unless a premise excludes it.
        for guard in [
            "0 is at most y",
            "y is at least 0",
            "0 < z",
            "y != 1",
            "0 < y or 0 < z",
            "x = 0",
        ] {
            let context = [("x", "Nat"), ("y", "Nat"), ("z", "Nat"), ("h", guard)];
            assert!(!proved(&context, "x * x != 2 * y * y"), "{guard}");
        }
        assert!(!proved(&[("x", "Nat"), ("y", "Nat")], "x * x != 2 * y * y"));
    }

    #[test]
    fn only_natural_inputs_with_one_binder_count() {
        let target = "x * x != 2 * y * y";
        assert!(!proved(
            &[("x", "Int"), ("y", "Nat"), ("h", "0 < y")],
            target
        ));
        assert!(!proved(&[("y", "Nat"), ("h", "0 < y")], target));
        // The premise describes the first y, the target the second one.
        let shadowed = [("x", "Nat"), ("y", "Nat"), ("h", "0 < y"), ("y", "Nat")];
        assert!(!proved(&shadowed, target));
        // The premise comes before its y is bound.
        assert!(!proved(
            &[("h", "0 < y"), ("x", "Nat"), ("y", "Nat")],
            target
        ));
        let three = [("x", "Nat"), ("y", "Nat"), ("z", "Nat"), ("h", "0 < z")];
        assert!(!proved(&three, "x * x + y * y != 3 * z * z"));
    }

    #[test]
    fn proofs_agree_with_enumeration() {
        for a in 0..6 {
            for b in 0..6 {
                for c in 0..6 {
                    let target = format!("{a} * x * x + {b} * x * y != {c} * y * y");
                    let solvable =
                        (0..40).any(|x| (1..40).any(|y| a * x * x + b * x * y == c * y * y));
                    let Some(p) = found(&POSITIVE_Y, &target) else {
                        continue;
                    };
                    assert!(!solvable, "{target}");
                    let zero = |x, y| (a * x * x + b * x * y) % p == c * y * y % p;
                    let zeros = (0..p).flat_map(|x| (0..p).map(move |y| (x, y)));
                    assert_eq!(zeros.filter(|&(x, y)| zero(x, y)).count(), 1, "{target}");
                }
            }
        }
        for n in 1u64..200 {
            let square = (1..15).any(|r| r * r == n);
            let target = format!("x * x != {n} * y * y");
            assert_eq!(proved(&POSITIVE_Y, &target), !square, "{target}");
        }
    }
}
