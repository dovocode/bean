//! A native infinite-descent rule for three nonzero integer cubes.
//!
//! The trusted number theory here is Euclidean factorization: if pairwise
//! coprime factors multiply to a cube, each is a cube up to a unit (compare
//! prime exponents). We use it in Z and Z[ω], ω² = -1-ω. The latter is
//! Euclidean: round both coordinates of the quotient to nearest integers.
//! The error has norm a²-ab+b² <= 3/4, so the remainder norm decreases.
//! See docs/cubic-descent.md for the inference and its side conditions.

type Form = [i8; 2];

/// Evidence for each root after moving all three terms to the same side.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Root<T> {
    Nonzero(T),
    Positive(T),
    Negative(T),
    Unknown(T),
}

#[derive(Clone, Copy, Debug)]
pub struct Descent<T> {
    roots: [Root<T>; 3],
    // Change of variables (x,y) = (X(r,s),Y(r,s)).
    coordinates: [Form; 2],
    // Factors of the ω coefficient of (p + qω)³, divided by 3.
    factors: [Form; 3],
}

pub const STEPS: [&str; 6] = [
    "Choose a primitive solution with the smallest absolute product.",
    "Modulo 27, exactly one input z is divisible by 3 and 9 divides x + y.",
    "Set s = (x + y) / 3 and r = x - s. The two factors of (s / 3)(r² - rs + s²) = (-z / 3)³ are coprime.",
    "Eisenstein factorization gives r + sω = (p + qω)³, where ω² + ω + 1 = 0.",
    "The factors p, -q and q - p multiply to s / 3. They are coprime cubes and sum to zero.",
    "The three new nonzero cubes have root product at most |z| / 3. This contradicts minimality.",
];

pub const NO_EXPORT: &str =
    "Cubic descent is a native Bean proof. Lean and Rocq export for this rule is unavailable.";

fn det([a, b]: Form, [c, d]: Form) -> i64 {
    i64::from(a) * i64::from(d) - i64::from(b) * i64::from(c)
}

fn eval([a, b]: Form, p: i64, q: i64) -> i64 {
    i64::from(a) * p + i64::from(b) * q
}

fn norm(a: i64, b: i64) -> i64 {
    a * a - a * b + b * b
}

fn multiply((a, b): (i64, i64), (c, d): (i64, i64)) -> (i64, i64) {
    (a * c - b * d, a * d + b * c - b * d)
}

fn cube(z: (i64, i64)) -> (i64, i64) {
    multiply(z, multiply(z, z))
}

impl<T: Eq> Descent<T> {
    pub fn derive(roots: [Root<T>; 3]) -> Option<Self> {
        let proof = Self {
            roots,
            coordinates: [[1, 1], [-1, 2]],
            factors: [[1, 0], [0, -1], [-1, 1]],
        };
        proof.check(&proof.roots).then_some(proof)
    }

    pub fn check(&self, roots: &[Root<T>; 3]) -> bool {
        if &self.roots != roots {
            return false;
        }
        // A missing premise is safe only when setting that root to zero
        // would leave two strictly same-sign cubes, which cannot cancel.
        if roots.iter().any(|r| matches!(r, Root::Unknown(_))) {
            let positive = roots
                .iter()
                .filter(|r| matches!(r, Root::Positive(_)))
                .count();
            let negative = roots
                .iter()
                .filter(|r| matches!(r, Root::Negative(_)))
                .count();
            if positive != 2 && negative != 2 {
                return false;
            }
        }
        // Absorb signs into the three roots, divide out their gcd, and
        // permute so 3 | z. A common prime of any two would divide all three.
        if !primitive_residues() || !euclidean_norm() {
            return false;
        }
        let [x, y] = self.coordinates;
        // The determinant and x+y=3s give an integral inverse whenever
        // 3 | x+y. In fact 9 | x+y, hence 3 | s and 3 does not divide r.
        if det(x, y).abs() != 3 {
            return false;
        }
        let [a, b, c] = self.factors;
        // A common prime of any two linear factors would divide both p,q.
        if [det(a, b), det(a, c), det(b, c)]
            .iter()
            .any(|d| d.abs() != 1)
        {
            return false;
        }

        // All identities below are homogeneous of degree at most three.
        // Equality at four distinct slopes is a polynomial identity, since
        // a nonzero polynomial of degree <= 3 has at most three roots.
        // Inputs to eval are i8 coefficients, so even the cubes fit i64.
        for t in -1..=2 {
            let (r, s) = (1, t);
            let (left, right) = (eval(x, r, s), eval(y, r, s));
            if left + right != 3 * s || left.pow(3) + right.pow(3) != 9 * s * norm(r, s) {
                return false;
            }
            // (s/3) N(r,s) = (-z/3)³ != 0. The factors are coprime:
            // gcd(r,s)=1 and N(r,s) = r² mod s. Thus both are cubes
            // and 3 cannot divide N since 3 divides s.
            // Likewise α=r+sω and its conjugate are coprime: a common
            // prime would have norm dividing both N(α) and N(α-ᾱ)=3s².
            let conjugate = (r - s, -s);
            if multiply((r, s), conjugate) != (norm(r, s), 0)
                || norm(r - conjugate.0, s - conjugate.1) != 3 * s * s
            {
                return false;
            }

            // After absorbing a possible minus sign, α=(p+qω)³.
            // gcd(p,q)=1 since a common prime would divide r,s.
            let (u, v, w) = (eval(a, 1, t), eval(b, 1, t), eval(c, 1, t));
            if cube((1, t)).1 != 3 * u * v * w || u + v + w != 0 {
                return false;
            }
        }
        // u*v*w=s/3 is a nonzero cube. The three coprime factors are
        // signed cubes summing to zero. Their roots have absolute product
        // |s/3|^(1/3) <= |z/3| < |xyz| since N(r,s) is a positive integer.
        only_real_units()
    }
}

// Check the identities used for Euclidean division. Norm multiplicativity
// is homogeneous of degree two in each pair, so three slopes per pair
// suffice. Positivity and the rounding bound follow from sums of squares.
fn euclidean_norm() -> bool {
    for b in -1..=1 {
        if 4 * norm(1, b) != (2 - b).pow(2) + 3 * b * b {
            return false;
        }
        for d in -1..=1 {
            let (r, s) = multiply((1, b), (1, d));
            if norm(r, s) != norm(1, b) * norm(1, d) {
                return false;
            }
        }
        // If both coordinate errors are at most 1/2 in magnitude then
        // N <= 3/4. The constant terms cancel, leaving a binary quadratic.
        if 2 * (3 - 4 * norm(1, b)) != 3 * (1 - 4) + 3 * (1 - 4 * b * b) + 4 * (1 + b).pow(2) {
            return false;
        }
    }
    true
}

fn primitive_residues() -> bool {
    for x in 0i64..27 {
        for y in 0i64..27 {
            for z in 0i64..27 {
                if (x.pow(3) + y.pow(3) + z.pow(3)) % 27 != 0 {
                    continue;
                }
                let multiples = [x, y, z].iter().filter(|n| *n % 3 == 0).count();
                if multiples == 3 {
                    continue;
                }
                if multiples != 1 || (z % 3 == 0 && (x + y) % 9 != 0) {
                    return false;
                }
            }
        }
    }
    true
}

fn only_real_units() -> bool {
    // 4N(a,b) = (2a-b)² + 3b² and the symmetric identity bound
    // both coordinates of every unit by 1. Test all cube residues mod 3.
    for a in -1..=1 {
        for b in -1..=1 {
            if norm(a, b) != 1 || b == 0 {
                continue;
            }
            for p in 0..3 {
                for q in 0..3 {
                    let (r, s) = multiply((a, b), cube((p, q)));
                    if s % 3 == 0 && r % 3 != 0 {
                        return false;
                    }
                }
            }
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_broken_change_of_variables_or_descent() {
        let roots = [Root::Nonzero(1), Root::Nonzero(2), Root::Nonzero(3)];
        let proof = Descent::derive(roots).unwrap();
        let mut bad = proof;
        bad.coordinates = [[1, 0], [-1, 3]];
        assert!(!bad.check(&roots));
        bad = proof;
        bad.factors.swap(0, 1);
        assert!(bad.check(&roots));
        bad.factors[0][0] = -1;
        assert!(!bad.check(&roots));
        bad.factors = [[2, 0], [0, -2], [-2, 2]];
        assert!(!bad.check(&roots));
    }

    #[test]
    fn only_same_sign_cubes_can_exclude_a_zero_third_root() {
        use Root::*;
        let proof = Descent::derive([Positive("x"), Positive("y"), Unknown("z")]).unwrap();
        assert!(!proof.check(&[Positive("x"), Positive("y"), Nonzero("z")]));
        assert!(Descent::derive([Negative("x"), Unknown("y"), Negative("z")]).is_some());
        assert!(Descent::derive([Negative("x"), Positive("y"), Unknown("z")]).is_none());
        assert!(Descent::derive([Unknown("x"), Positive("y"), Unknown("z")]).is_none());
    }
}
