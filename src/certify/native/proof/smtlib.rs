//! Only concrete natural numbers cross back from the solver. Bean replays
//! ordinary choose steps and proves the substituted condition itself.
use super::*;
use crate::certify::Solver;
use std::fmt::Write;

impl Solver {
    pub(super) fn args(self) -> &'static [&'static str] {
        match self {
            Self::Z3 => &["-in", "-smt2"],
            Self::Cvc5 => &["--lang=smt2"],
            Self::SmtLib => &[],
        }
    }
}

pub(super) fn query(target: &Term) -> Result<(String, usize)> {
    let (names, condition) = bounded::witnesses(target)
        .ok_or("SMT-LIB needs a goal starting with 'there is ...: Nat'")?;
    let mut text = String::from("(set-logic QF_NIA)\n(set-option :produce-models true)\n");
    for i in 0..names.len() {
        writeln!(text, "(declare-const w{i} Int)\n(assert (>= w{i} 0))").unwrap();
    }
    text.push_str("(assert ");
    write_term(&mut text, condition, &names)
        .ok_or("SMT-LIB needs a closed arithmetic condition on the requested numbers")?;
    text.push_str(")\n(check-sat)\n(get-value (");
    for i in 0..names.len() {
        write!(text, " w{i}").unwrap();
    }
    text.push_str("))\n(exit)");
    Ok((text, names.len()))
}

// Only generated variable names, numeric literals and fixed operators can
// enter a query. Nat subtraction saturates at zero, unlike SMT-LIB integers.
fn write_term(out: &mut String, t: &Term, names: &[&str]) -> Option<()> {
    match t {
        Num(n) => write!(out, "{n}").unwrap(),
        Name(x) => write!(out, "w{}", names.iter().position(|&n| n == x)?).unwrap(),
        Op(k, a, b) => {
            out.push_str(match k {
                '+' => "(+ ",
                '*' => "(* ",
                '-' => "(let ((d (- ",
                '=' => "(= ",
                '≠' => "(distinct ",
                '≤' => "(<= ",
                '<' => "(< ",
                '≥' => "(>= ",
                '>' => "(> ",
                '∧' => "(and ",
                '∨' => "(or ",
                _ => return None,
            });
            write_term(out, a, names)?;
            out.push(' ');
            write_term(out, b, names)?;
            if *k == '-' {
                out.push_str("))) (ite (< d 0) 0 d)");
            }
            out.push(')');
        }
        _ => return None,
    }
    Some(())
}

// Read exactly "sat ((w0 N) ...)" in any order. Never interpret solver
// output as Bean source, even if it looks like a valid proof.
pub(super) fn steps(reply: &str, count: usize) -> Option<Vec<String>> {
    let spaced = reply.replace('(', " ( ").replace(')', " ) ");
    let mut tokens = spaced.split_ascii_whitespace();
    if tokens.next()? != "sat" || tokens.next()? != "(" {
        return None;
    }
    let mut values = vec![None; count];
    for _ in 0..count {
        if tokens.next()? != "(" {
            return None;
        }
        let symbol = tokens.next()?;
        let i: usize = symbol.strip_prefix('w')?.parse().ok()?;
        let slot = values.get_mut(i)?;
        let number = tokens.next()?;
        let n: u64 = number.parse().ok()?;
        if symbol != format!("w{i}")
            || number != n.to_string()
            || slot.is_some()
            || tokens.next()? != ")"
        {
            return None;
        }
        *slot = Some(format!("choose {n}"));
    }
    if tokens.next()? != ")" || tokens.next().is_some() {
        return None;
    }
    let mut proof = values.into_iter().collect::<Option<Vec<_>>>()?;
    proof.push("solve".into());
    Some(proof)
}
