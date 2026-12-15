//! Suggest concrete witnesses for "there is". The regular choose step
//! checks the type, and search still has to prove the entire statement.
use super::*;

impl Goal {
    pub(super) fn choices(&self, checker: &Checker) -> Vec<String> {
        let Bind(Exists, x, domain, body) = &self.target else {
            return Vec::new();
        };
        let mut steps = Vec::new();
        let mut seen = std::collections::BTreeSet::new();
        let mut suggest = |text: String| {
            if seen.insert(text.clone()) {
                steps.push(format!("choose {text}"));
            }
        };
        let mut propose = |pattern: &Term, target: &Term| {
            if let Some(text) = argument_for(x, domain, pattern, target)
                .and_then(|value| self.witness_text(checker, value))
            {
                suggest(text);
            }
        };
        let mut pending = vec![body.as_ref()];
        while let Some(claim) = pending.pop() {
            if !claim.contains(x) {
                continue;
            }
            match claim {
                Op('∧' | '∨', a, b) => {
                    pending.push(b);
                    pending.push(a);
                }
                Bind(All, _, _, result) => pending.push(result),
                Op('>' | '≥', value, lower) | Op('<' | '≤', lower, value)
                    if **value == name(x) && !lower.contains(x) =>
                {
                    let mut candidate = *lower.clone();
                    if matches!(claim, Op('>' | '<', ..)) {
                        candidate = op('+', candidate, Num(1));
                    }
                    propose(value, &candidate);
                }
                Op('=', a, b) => {
                    // In "for every n, issue n is n + 1", abstract n
                    // to get the function itself as the witness.
                    for (lhs, rhs) in [(a, b), (b, a)] {
                        if matches!(lhs.args().0, Name(id) if id == x) && !rhs.contains(x) {
                            propose(lhs, rhs);
                        }
                    }
                }
                _ => {}
            }
            // A receipt for "ready (locker order)" suggests "locker order"
            // for the claim "ready box". A partial match is only a guess.
            for (_, fact) in &self.ctx.0 {
                propose(claim, fact);
            }
        }
        if **domain == name("Nat") {
            isolated_witnesses(x, body)
                .into_iter()
                .for_each(&mut suggest);
        }
        if let Some(value) = checker.natural_witness(&self.ctx, &self.target) {
            suggest(value);
        }
        for (local, _) in &self.ctx.0 {
            if identifier(local).is_ok() {
                suggest(local.clone());
            }
        }
        steps
    }

    fn witness_text(&self, checker: &Checker, mut value: Term) -> Option<String> {
        // The matcher uses private slot names. Give them legal, distinct
        // source names so the proof can be replayed without the matcher.
        let mut names = self.fresh_names(checker, "input");
        let mut prefix = String::new();
        while let Bind(Lambda, x, _, body) = value {
            let input = names.next()?;
            prefix.push_str(&format!("fun {input} => "));
            value = body.sub(&x, &name(&input));
        }
        Some(format!("{prefix}{}", expression(&value)?))
    }
}

// Preserve grouping when turning a computed value back into Bean syntax.
fn expression(value: &Term) -> Option<String> {
    let argument = |t: &Term| {
        let text = expression(t)?;
        Some(match t {
            Name(_) | Num(_) | Field(..) => text,
            _ => format!("({text})"),
        })
    };
    Some(match value {
        Name(id) if !id.starts_with('#') => id.clone(),
        Num(n) => n.to_string(),
        App(f, x) => format!("{} {}", expression(f)?, argument(x)?),
        Field(pair, i) => format!("{}.{i}", argument(pair)?),
        Op(op @ ('+' | '-' | '*'), a, b) => format!("{} {op} {}", argument(a)?, argument(b)?),
        _ => return None,
    })
}

// Solve an equation for a witness that occurs only as "k * x". In
// "a + x is a + b + b" the other terms cancel and leave "2 * b". The result
// is a guess: choose and the rest of the proof still check it.
fn isolated_witnesses(x: &str, body: &Term) -> Vec<String> {
    let mut found = Vec::new();
    let mut pending = vec![(body, Vec::<&str>::new())];
    while let Some((claim, bound)) = pending.pop() {
        match claim {
            Op('∧' | '∨', a, b) => {
                pending.push((b, bound.clone()));
                pending.push((a, bound));
            }
            Bind(All, y, _, result) if y != x => {
                let mut bound = bound;
                bound.push(y);
                pending.push((result, bound));
            }
            // A witness cannot mention a value introduced after it.
            Op('=', a, b) if !bound.iter().any(|y| y != &"_" && claim.contains(y)) => {
                found.extend(isolate(x, a, b));
            }
            _ => {}
        }
    }
    found
}

fn isolate(x: &str, a: &Term, b: &Term) -> Option<String> {
    let mut poly = arithmetic::Expansion::default();
    let mut difference = poly.difference(b, a);
    let id = poly.atoms.iter().position(|t| t == &name(x))?;
    let coefficient = -difference.remove(&vec![id])?;
    let mut gained = Vec::new();
    let mut owed = Vec::new();
    for (factors, n) in difference {
        let (weight, remainder) = n.div_rem(&coefficient);
        if !remainder.is_zero() {
            return None;
        }
        let mut parts = Vec::new();
        for i in factors {
            let factor = &poly.atoms[i];
            if factor.contains(x) {
                return None;
            }
            let text = expression(factor)?;
            parts.push(match factor {
                Name(_) => text,
                _ => format!("({text})"),
            });
        }
        let magnitude = weight.abs().to_string();
        if magnitude != "1" || parts.is_empty() {
            parts.insert(0, magnitude);
        }
        if weight.is_pos() {
            &mut gained
        } else {
            &mut owed
        }
        .push(parts.join(" * "));
    }
    Some(match (gained.is_empty(), owed.as_slice()) {
        (true, []) => "0".into(),
        (true, _) => return None,
        (false, []) => gained.join(" + "),
        (false, [single]) => format!("{} - {single}", gained.join(" + ")),
        (false, _) => format!("{} - ({})", gained.join(" + "), owed.join(" + ")),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn n(id: &str) -> Term {
        name(id)
    }
    fn sum(a: Term, b: Term) -> Term {
        op('+', a, b)
    }
    fn product(a: Term, b: Term) -> Term {
        op('*', a, b)
    }

    #[test]
    fn cancels_shared_terms() {
        let left = sum(n("a"), n("extra"));
        let right = sum(sum(n("a"), n("b")), n("b"));
        assert_eq!(isolate("extra", &left, &right).as_deref(), Some("2 * b"));
        assert_eq!(isolate("extra", &right, &left).as_deref(), Some("2 * b"));
    }

    #[test]
    fn expands_products_and_divides_by_the_coefficient() {
        // 2 * extra + f a = 3 * f a + 4 * a * a + 6
        let call = n("f").app(n("a"));
        let left = sum(product(Num(2), n("extra")), call.clone());
        let right = sum(
            sum(
                product(Num(3), call),
                product(product(Num(4), n("a")), n("a")),
            ),
            Num(6),
        );
        assert_eq!(
            isolate("extra", &left, &right).as_deref(),
            Some("3 + (f a) + 2 * a * a")
        );
        // a * b + extra = (a + 1) * (b + 1)
        let left = sum(product(n("a"), n("b")), n("extra"));
        let right = product(sum(n("a"), Num(1)), sum(n("b"), Num(1)));
        assert_eq!(
            isolate("extra", &left, &right).as_deref(),
            Some("1 + a + b")
        );
    }

    #[test]
    fn subtracts_what_the_other_side_lacks() {
        let left = sum(n("a"), n("extra"));
        assert_eq!(isolate("extra", &left, &n("b")).as_deref(), Some("b - a"));
        assert_eq!(isolate("extra", &left, &n("a")).as_deref(), Some("0"));
    }

    #[test]
    fn refuses_equations_it_cannot_solve_exactly() {
        let doubled = product(Num(2), n("extra"));
        // 2 * extra = a has no natural solution for odd a.
        assert_eq!(isolate("extra", &doubled, &n("a")), None);
        // extra + a + 1 = a needs a negative number.
        let more = sum(sum(n("extra"), n("a")), Num(1));
        assert_eq!(isolate("extra", &more, &n("a")), None);
        // The witness cancels, appears in a product or hides in a call.
        assert_eq!(
            isolate("extra", &n("extra"), &sum(n("extra"), n("a"))),
            None
        );
        assert_eq!(
            isolate("extra", &product(n("extra"), n("a")), &n("b")),
            None
        );
        assert_eq!(isolate("extra", &n("f").app(n("extra")), &n("b")), None);
    }

    #[test]
    fn skips_values_bound_after_the_witness() {
        let body = bind(All, "later", n("Nat"), op('=', n("extra"), n("later")));
        assert!(isolated_witnesses("extra", &body).is_empty());
        let body = op(
            '∧',
            op('=', sum(n("a"), n("extra")), sum(n("a"), n("b"))),
            n("ready"),
        );
        assert_eq!(isolated_witnesses("extra", &body), ["b"]);
    }
}
