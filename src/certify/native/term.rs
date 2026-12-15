//! The shared expression front end expands English operators and temporal
//! formulas. Parse the resulting mathematical notation without executing it.
use super::super::theory::expression;
use std::fmt;
use Term::*;

pub(super) const MAX_DEPTH: usize = 180;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Binder {
    All,
    Exists,
    Lambda,
    Sigma,
}
use Binder::*;

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Term {
    Name(String),
    Num(u64),
    Bind(Binder, String, Box<Term>, Box<Term>),
    App(Box<Term>, Box<Term>),
    Op(char, Box<Term>, Box<Term>),
    Pair(Box<Term>, Box<Term>),
    Field(Box<Term>, u8),
}

pub fn name(x: &str) -> Term {
    Name(x.into())
}
pub fn op(c: char, a: Term, b: Term) -> Term {
    Op(c, Box::new(a), Box::new(b))
}
pub fn bind(k: Binder, x: &str, a: Term, b: Term) -> Term {
    Bind(k, x.into(), Box::new(a), Box::new(b))
}

impl Term {
    pub fn app(self, x: Term) -> Self {
        App(Box::new(self), Box::new(x))
    }
    pub fn args(&self) -> (&Term, Vec<&Term>) {
        let mut f = self;
        let mut args = vec![];
        while let App(head, arg) = f {
            args.push(arg.as_ref());
            f = head;
        }
        args.reverse();
        (f, args)
    }
    pub fn contains(&self, x: &str) -> bool {
        match self {
            Name(y) => y == x,
            Num(_) => false,
            Field(a, _) => a.contains(x),
            Bind(_, y, a, b) => a.contains(x) || (x != y && b.contains(x)),
            App(a, b) | Pair(a, b) | Op(_, a, b) => a.contains(x) || b.contains(x),
        }
    }
    pub fn sub(&self, x: &str, value: &Term) -> Term {
        self.replace(&name(x), value)
    }
    pub fn replace(&self, old: &Term, value: &Term) -> Term {
        if self == old {
            return value.clone();
        }
        let go = |t: &Term| Box::new(t.replace(old, value));
        match self {
            Bind(k, x, a, b) if old.contains(x) => Bind(*k, x.clone(), go(a), b.clone()),
            Bind(k, x, a, b) if value.contains(x) => {
                let mut fresh = format!("{x}'");
                while b.contains(&fresh) || value.contains(&fresh) || old.contains(&fresh) {
                    fresh.push('\'');
                }
                Bind(*k, fresh.clone(), go(a), go(&b.sub(x, &name(&fresh))))
            }
            Bind(k, x, a, b) => Bind(*k, x.clone(), go(a), go(b)),
            Field(a, i) => Field(go(a), *i),
            App(a, b) => App(go(a), go(b)),
            Op(c, a, b) => Op(*c, go(a), go(b)),
            Pair(a, b) => Pair(go(a), go(b)),
            _ => self.clone(),
        }
    }

    pub fn same(&self, other: &Term) -> bool {
        match (self, other) {
            (Bind(k, x, a, b), Bind(l, y, c, d)) => {
                k == l
                    && a.same(c)
                    && (if x == y {
                        b.same(d)
                    } else {
                        !d.contains(x) && b.same(&d.sub(y, &name(x)))
                    })
            }
            (App(a, b), App(c, d)) | (Pair(a, b), Pair(c, d)) => a.same(c) && b.same(d),
            (Op(k, a, b), Op(l, c, d)) => k == l && a.same(c) && b.same(d),
            (Field(a, i), Field(b, j)) => i == j && a.same(b),
            _ => self == other,
        }
    }
}

fn precedence(c: char) -> u8 {
    match c {
        '→' => 1,
        '∨' => 2,
        '∧' => 3,
        '=' | '≠' | '≥' | '≤' | '>' | '<' => 4,
        '+' | '-' => 5,
        '*' => 6,
        '(' | '⟨' | '∀' | '∃' => 7,
        _ if c.is_ascii_alphanumeric() || c == '_' => 7,
        _ => 0,
    }
}

fn right_associative(c: char) -> bool {
    matches!(c, '→' | '∧' | '∨')
}

impl fmt::Display for Term {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Name(x) => write!(f, "{x}"),
            Num(n) => write!(f, "{n}"),
            Bind(All, x, a, b) if x == "_" => write!(f, "{a} → {b}"),
            Bind(All, x, a, b) => write!(f, "({x} : {a}) → {b}"),
            Bind(Sigma, x, a, b) => write!(f, "({x} : {a}) × {b}"),
            Bind(Exists, x, a, b) => write!(f, "∃ {x} : {a}, {b}"),
            Bind(Lambda, x, a, b) => write!(f, "fun {x} : {a} => {b}"),
            App(a, b) if matches!(**b, Name(_) | Num(_) | Field(..)) => write!(f, "{a} {b}"),
            App(a, b) => write!(f, "{a} ({b})"),
            Field(a, i) => write!(f, "({a}).{i}"),
            Pair(a, b) => write!(f, "⟨{a}, {b}⟩"),
            Op(c, a, b) => {
                let operand = |f: &mut fmt::Formatter<'_>, t: &Term, right: bool| {
                    let group = match t {
                        Bind(..) => true,
                        Op(child, ..) => {
                            precedence(*child) < precedence(*c)
                                || (precedence(*child) == precedence(*c)
                                    && right != right_associative(*c))
                        }
                        _ => false,
                    };
                    if group {
                        write!(f, "({t})")
                    } else {
                        write!(f, "{t}")
                    }
                };
                operand(f, a, false)?;
                write!(f, " {c} ")?;
                operand(f, b, true)
            }
        }
    }
}

// Keep small literals compact. Larger decimals use the same arithmetic
// terms as source expressions, so they also survive proof serialization.
pub(super) fn natural(digits: &str) -> Result<Term, String> {
    if let Ok(n) = digits.parse() {
        return Ok(Num(n));
    }
    let digits = digits.trim_start_matches('0');
    if digits.is_empty() || digits.len() > 1620 || !digits.bytes().all(|c| c.is_ascii_digit()) {
        return Err("expected a natural number of at most 1620 digits".into());
    }
    let first = (digits.len() - 1) % 18 + 1;
    let mut value = Num(digits[..first].parse().unwrap());
    for start in (first..digits.len()).step_by(18) {
        let chunk = digits[start..start + 18].parse().unwrap();
        value = op(
            '+',
            op('*', value, Num(1_000_000_000_000_000_000)),
            Num(chunk),
        );
    }
    Ok(value)
}

pub fn parse(s: &str) -> Result<Term, String> {
    let source = expression(s)?;
    let mut p = Parser(source.trim());
    let term = p.term(0, 0)?;
    if !p.0.is_empty() {
        return Err(format!("unexpected '{}'", p.0));
    }
    Ok(term)
}

struct Parser<'a>(&'a str);
impl Parser<'_> {
    fn eat(&mut self, s: &str) -> bool {
        if let Some(t) = self.0.strip_prefix(s) {
            self.0 = t.trim_start();
            true
        } else {
            false
        }
    }
    fn need(&mut self, s: &str) -> Result<(), String> {
        if self.eat(s) {
            Ok(())
        } else {
            Err(format!("expected '{s}' at '{}'", self.0))
        }
    }
    fn word(&mut self) -> Result<String, String> {
        let n = self
            .0
            .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '.'))
            .unwrap_or(self.0.len());
        let n = self.0[..n]
            .find(".1")
            .into_iter()
            .chain(self.0[..n].find(".2"))
            .min()
            .unwrap_or(n);
        let w = &self.0[..n];
        if w.is_empty() || w == "_" || w.starts_with('.') {
            return Err(format!("expected a term at '{}'", self.0));
        }
        self.0 = self.0[n..].trim_start();
        Ok(w.into())
    }
    fn term(&mut self, min: u8, depth: usize) -> Result<Term, String> {
        if depth > MAX_DEPTH {
            return Err("term nested too deeply".into());
        }
        let mut t = if self.eat("(") {
            let t = self.term(0, depth + 1)?;
            self.need(")")?;
            t
        } else if self.eat("@") {
            name("#explicit").app(name(&self.word()?))
        } else if self.eat("⟨") {
            let a = self.term(0, depth + 1)?;
            self.need(",")?;
            let b = self.term(0, depth + 1)?;
            self.need("⟩")?;
            Pair(Box::new(a), Box::new(b))
        } else if self.eat("¬") {
            bind(All, "_", self.term(4, depth + 1)?, name("False"))
        } else if self.0.starts_with(['∀', '∃']) || self.0.starts_with("fun ") {
            let k = if self.eat("∀") {
                All
            } else if self.eat("∃") {
                Exists
            } else {
                self.need("fun")?;
                Lambda
            };
            let paren = self.eat("(");
            let x = self.word()?;
            self.need(":")?;
            let ty = if k == Lambda && self.0.starts_with("_)") {
                self.need("_")?;
                name("#domain")
            } else {
                self.term(0, depth + 1)?
            };
            if paren {
                self.need(")")?
            }
            self.need(if k == Lambda { "=>" } else { "," })?;
            bind(k, &x, ty, self.term(0, depth + 1)?)
        } else {
            let w = self.word()?;
            if w == "Sigma" && self.0.starts_with('(') {
                let Bind(Lambda, x, a, b) = self.term(8, depth + 1)? else {
                    return Err("expected dependent pair type".into());
                };
                Bind(Sigma, x, a, b)
            } else if w.chars().all(|c| c.is_ascii_digit()) {
                natural(&w)?
            } else {
                name(&w)
            }
        };
        let mut count = 0;
        while let Some(c) = self.0.chars().next() {
            count += 1;
            if count > 180 {
                return Err("term too long".into());
            }
            if self.eat(".1") {
                t = Field(Box::new(t), 1);
                continue;
            }
            if self.eat(".2") {
                t = Field(Box::new(t), 2);
                continue;
            }
            if self.0.starts_with("=>") {
                break;
            }
            let prec = precedence(c);
            if prec == 0 {
                break;
            }
            if prec < min {
                break;
            }
            if prec == 7 {
                t = t.app(self.term(8, depth + 1)?);
                continue;
            }
            self.0 = self.0[c.len_utf8()..].trim_start();
            let rhs = self.term(
                if right_associative(c) { prec } else { prec + 1 },
                depth + 1,
            )?;
            t = if c == '→' {
                bind(All, "_", t, rhs)
            } else {
                op(c, t, rhs)
            };
        }
        Ok(t)
    }
}
