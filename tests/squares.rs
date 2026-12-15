//! Compare the Gram proof rule with criteria that use no Gram elimination:
//! discriminants, principal minors and evaluation on natural numbers.
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

const NAMES: [&str; 3] = ["a", "b", "c"];
static NEXT_FILE: AtomicUsize = AtomicUsize::new(0);

type Term = (i64, Vec<usize>);

#[derive(Debug, PartialEq)]
enum Verdict {
    Proved,
    Disproved([i128; 3]),
}

struct Claim {
    terms: Vec<Term>,
    strict: bool,
    text: String,
}

fn side(terms: &[Term], positive: bool) -> String {
    let parts: Vec<String> = terms
        .iter()
        .filter(|(c, _)| *c != 0 && (*c > 0) == positive)
        .map(|(c, vars)| {
            let mut factors: Vec<String> = vars.iter().map(|&v| NAMES[v].to_string()).collect();
            if c.abs() != 1 || factors.is_empty() {
                factors.insert(0, c.abs().to_string());
            }
            factors.join(" * ")
        })
        .collect();
    if parts.is_empty() {
        "0".into()
    } else {
        parts.join(" + ")
    }
}

/// Claims that the polynomial is nonnegative, or positive when `strict`.
/// Negative terms move to the smaller side because `Nat` has no negation.
fn claim(terms: Vec<Term>, strict: bool) -> Claim {
    let (small, large) = (side(&terms, false), side(&terms, true));
    let flipped = terms.iter().map(|(c, _)| c).sum::<i64>() % 2 != 0;
    let text = match (strict, flipped) {
        (false, false) => format!("{small} is at most {large}"),
        (false, true) => format!("{large} is at least {small}"),
        (true, false) => format!("{small} is less than {large}"),
        (true, true) => format!("{large} is greater than {small}"),
    };
    Claim {
        terms,
        strict,
        text,
    }
}

fn value(terms: &[Term], point: [i128; 3]) -> i128 {
    terms
        .iter()
        .map(|(c, vars)| {
            vars.iter()
                .fold(*c as i128, |product, &v| product * point[v])
        })
        .sum()
}

fn holds_at(claim: &Claim, point: [i128; 3]) -> bool {
    value(&claim.terms, point) >= claim.strict as i128
}

fn checked_verdict(claim: &Claim) -> Verdict {
    let folder = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("target/square-tests");
    fs::create_dir_all(&folder).unwrap();
    let path = folder.join(format!(
        "squares-{}-{}.bean",
        std::process::id(),
        NEXT_FILE.fetch_add(1, Ordering::Relaxed)
    ));
    let source = format!(
        "theory Squares\n  law claim\n    for any a: Nat\n    for any b: Nat\n    for any c: Nat\n    then {}\n    solve\n",
        claim.text
    );
    fs::write(&path, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_bean"))
        .env("PATH", "")
        .arg("verdict")
        .arg(&path)
        .output()
        .unwrap();
    fs::remove_file(path).unwrap();
    let report = String::from_utf8_lossy(&output.stdout) + String::from_utf8_lossy(&output.stderr);
    if output.status.success() {
        assert!(
            report.contains("ALL PROOFS CHECK"),
            "{}: {report}",
            claim.text
        );
        return Verdict::Proved;
    }
    // Every generated case must now have a proof or a checked counterexample.
    assert!(report.contains("law disproved"), "{}: {report}", claim.text);
    let line = report
        .lines()
        .find_map(|line| line.trim().strip_prefix("counterexample: "))
        .unwrap_or_else(|| panic!("{}: {report}", claim.text));
    let mut point = [0; 3];
    for binding in line.split(", ") {
        let (name, number) = binding.split_once(" = ").unwrap();
        let index = NAMES.iter().position(|n| *n == name).unwrap();
        point[index] = number.parse().unwrap();
    }
    assert!(
        !holds_at(claim, point),
        "{} holds at the reported counterexample {point:?}",
        claim.text
    );
    Verdict::Disproved(point)
}

fn assert_matches_truth(claim: &Claim, valid: bool) {
    let result = checked_verdict(claim);
    let proved = result == Verdict::Proved;
    assert_eq!(proved, valid, "{} should be {valid}", claim.text);
}

struct Random(u64);

impl Random {
    fn below(&mut self, bound: i64) -> i64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        ((self.0 >> 33) % bound as u64) as i64
    }
}

/// `x² coefficient`, `xy coefficient`, `y² coefficient` on nonnegative x, y.
fn binary_form_is_nonnegative(square_x: i64, cross: i64, square_y: i64) -> bool {
    square_x >= 0 && square_y >= 0 && (cross >= 0 || cross * cross <= 4 * square_x * square_y)
}

#[test]
fn binary_forms_are_proved_exactly_when_the_discriminant_allows() {
    for square_a in 0..=3 {
        for square_b in 0..=3 {
            for cross in -7..=7 {
                for constant in -1..=1 {
                    for strict in [false, true] {
                        let valid = binary_form_is_nonnegative(square_a, cross, square_b)
                            && constant >= strict as i64;
                        let terms = vec![
                            (square_a, vec![0, 0]),
                            (cross, vec![0, 1]),
                            (square_b, vec![1, 1]),
                            (constant, vec![]),
                        ];
                        assert_matches_truth(&claim(terms, strict), valid);
                    }
                }
            }
        }
    }
}

#[test]
fn quartic_forms_in_squares_follow_the_same_discriminant() {
    for fourth_a in 0..=3 {
        for fourth_b in 0..=3 {
            for cross in 1..=7 {
                let valid = binary_form_is_nonnegative(fourth_a, -cross, fourth_b);
                let terms = vec![
                    (fourth_a, vec![0, 0, 0, 0]),
                    (-cross, vec![0, 0, 1, 1]),
                    (fourth_b, vec![1, 1, 1, 1]),
                ];
                assert_matches_truth(&claim(terms, false), valid);
            }
        }
    }
}

fn ternary_form(squares: [i64; 3], crosses: [i64; 3]) -> Vec<Term> {
    vec![
        (squares[0], vec![0, 0]),
        (squares[1], vec![1, 1]),
        (squares[2], vec![2, 2]),
        (crosses[0], vec![0, 1]),
        (crosses[1], vec![0, 2]),
        (crosses[2], vec![1, 2]),
    ]
}

/// With no positive cross term, replacing each variable by its absolute
/// value never raises the form. Nonnegative on naturals then equals positive
/// semidefinite, which holds when every principal minor is nonnegative.
fn every_principal_minor_is_nonnegative(squares: [i64; 3], crosses: [i64; 3]) -> bool {
    let [p, q, r] = squares.map(|d| 2 * d);
    let [pq, pr, qr] = crosses;
    let determinant = p * (q * r - qr * qr) - pq * (pq * r - qr * pr) + pr * (pq * qr - q * pr);
    [
        p,
        q,
        r,
        p * q - pq * pq,
        p * r - pr * pr,
        q * r - qr * qr,
        determinant,
    ]
    .iter()
    .all(|minor| *minor >= 0)
}

#[test]
fn ternary_forms_without_positive_cross_terms_follow_the_principal_minors() {
    let mut random = Random(1);
    let mut valid_count = 0;
    for _ in 0..400 {
        let squares = [0; 3].map(|_| random.below(5));
        let crosses = [0; 3].map(|_| -random.below(5));
        let valid = every_principal_minor_is_nonnegative(squares, crosses);
        valid_count += valid as usize;
        assert_matches_truth(&claim(ternary_form(squares, crosses), false), valid);
    }
    assert!(
        (40..360).contains(&valid_count),
        "{valid_count} valid forms"
    );
}

#[test]
fn sums_of_squared_differences_are_proved() {
    let mut random = Random(2);
    for _ in 0..150 {
        let [x, y, z, w, u, v] = [0; 6].map(|_| random.below(5));
        // (x·a - y·b)² + (z·b - w·c)² + (u·a - v·c)²
        let squares = [x * x + u * u, y * y + z * z, w * w + v * v];
        let crosses = [-2 * x * y, -2 * u * v, -2 * z * w];
        assert!(every_principal_minor_is_nonnegative(squares, crosses));
        for strict in [false, true] {
            let mut terms = ternary_form(squares, crosses);
            terms.push((strict as i64, vec![]));
            assert_matches_truth(&claim(terms, strict), true);
        }
    }
}

#[test]
fn a_square_with_a_positive_cross_term_is_proved_with_extra_nonnegative_terms() {
    for x in 1..=3 {
        for y in 1..=3 {
            for z in 1..=3 {
                for extra in 0..=2 {
                    // (x·a + y·b - z·c)² + extra·(a + b·c·c)
                    let mut terms =
                        ternary_form([x * x, y * y, z * z], [2 * x * y, -2 * x * z, -2 * y * z]);
                    terms.push((extra, vec![0]));
                    terms.push((extra, vec![1, 2, 2]));
                    assert_matches_truth(&claim(terms, false), true);
                }
            }
        }
    }
}

#[test]
fn no_proved_ternary_claim_fails_on_small_naturals() {
    let mut random = Random(3);
    let mut proved = 0;
    for _ in 0..500 {
        let squares = [0; 3].map(|_| random.below(6));
        let crosses = [0; 3].map(|_| random.below(13) - 8);
        let mut terms = ternary_form(squares, crosses);
        terms.push((random.below(5) - 2, vec![0]));
        terms.push((random.below(4) - 1, vec![]));
        let claim = claim(terms, random.below(2) == 1);
        if checked_verdict(&claim) != Verdict::Proved {
            continue;
        }
        proved += 1;
        for a in 0..=12 {
            for b in 0..=12 {
                for c in 0..=12 {
                    assert!(
                        holds_at(&claim, [a, b, c]),
                        "{} at {a}, {b}, {c}",
                        claim.text
                    );
                }
            }
        }
    }
    assert!(proved >= 20, "only {proved} claims were proved");
}

#[test]
fn splitting_a_pair_proves_cubic_and_motzkin_inequalities() {
    let schur_like = vec![
        (1, vec![0, 0, 0]),
        (1, vec![1, 1, 1]),
        (-1, vec![0, 0, 1]),
        (-1, vec![0, 1, 1]),
    ];
    let motzkin = vec![
        (1, vec![0, 0, 0, 0, 1, 1]),
        (1, vec![0, 0, 1, 1, 1, 1]),
        (1, vec![]),
        (-3, vec![0, 0, 1, 1]),
    ];
    for terms in [schur_like, motzkin] {
        assert_eq!(checked_verdict(&claim(terms, false)), Verdict::Proved);
    }
}

#[test]
fn shared_products_and_surplus_cross_terms_are_checked() {
    let mut surplus = ternary_form([1, 1, 1], [102, -2, -2]);
    assert_matches_truth(&claim(surplus.clone(), false), true);
    surplus[3].0 = 1;
    assert_matches_truth(&claim(surplus, false), false);
    for coefficient in [4, 5] {
        let terms = vec![
            (1, vec![0, 0, 0, 0]),
            (1, vec![1, 1, 2, 2]),
            (1, vec![0, 0, 1, 1]),
            (1, vec![0, 0, 2, 2]),
            (-coefficient, vec![0, 0, 1, 2]),
        ];
        assert_matches_truth(&claim(terms, false), coefficient == 4);
    }
}
