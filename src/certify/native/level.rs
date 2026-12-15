//! A universe is a maximum of a constant and named levels plus offsets.
//! Keep the names rigid inside a declaration. Specialize them only at calls.
use super::*;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Level(BTreeMap<String, u64>);

impl Level {
    fn parse(checker: &Checker, t: &Term) -> Result<Self> {
        match t {
            Num(0) => Ok(Self::default()),
            Num(n) => Ok(Self(BTreeMap::from([(String::new(), *n)]))),
            Name(x) if checker.types.get(x) == Some(&name("#level")) => {
                Ok(Self(BTreeMap::from([(x.clone(), 0)])))
            }
            Op('+', a, b) if matches!(**b, Num(_)) => {
                let Num(n) = **b else { unreachable!() };
                Self::parse(checker, a)?.raise(n)
            }
            App(f, y) if matches!(&**f,App(h,_) if **h==name("max")) => {
                let App(_, x) = &**f else { unreachable!() };
                Ok(Self::parse(checker, x)?.join(Self::parse(checker, y)?))
            }
            _ => Err(format!("invalid or undeclared universe level '{t}'")),
        }
    }

    fn raise(mut self, by: u64) -> Result<Self> {
        if self.0.is_empty() && by > 0 {
            self.0.insert(String::new(), 0);
        }
        for n in self.0.values_mut() {
            *n = n.checked_add(by).ok_or("universe level overflow")?
        }
        Ok(self)
    }

    pub(super) fn join(mut self, other: Self) -> Self {
        for (x, n) in other.0 {
            let prev = self.0.entry(x).or_default();
            *prev = (*prev).max(n);
        }
        // Every variable is at least zero, so u+2 dominates a constant 2.
        if let Some(&c) = self.0.get("") {
            if self.0.iter().any(|(x, n)| !x.is_empty() && *n >= c) {
                self.0.remove("");
            }
        }
        self
    }

    fn expression(&self) -> Term {
        self.0
            .iter()
            .map(|(x, n)| match (x.as_str(), *n) {
                ("", n) => Num(n),
                (x, 0) => name(x),
                (x, n) => op('+', name(x), Num(n)),
            })
            .reduce(|x, y| name("max").app(x).app(y))
            .unwrap_or(Num(0))
    }

    pub(super) fn ty(&self) -> Term {
        if self.0.is_empty() {
            name("Type")
        } else {
            name("Type").app(self.expression())
        }
    }

    pub(super) fn next(self) -> Result<Term> {
        Ok(self.raise(1)?.ty())
    }
}

impl Checker {
    pub(super) fn level(&self, t: &Term) -> Result<Level> {
        match t {
            Name(x) if x == "Type" => Ok(Level::default()),
            App(f, arg) if **f == name("Type") => Level::parse(self, arg),
            _ => Err(format!("expected a universe, got '{t}'")),
        }
    }

    // Type parameters may themselves be functions returning a type.
    pub(super) fn infer_level(
        &self,
        c: &Context,
        domain: &Term,
        arg: &Term,
        levels: &mut Params,
    ) -> Result<()> {
        let mut pattern = domain;
        while let Bind(All, _, _, body) = pattern {
            pattern = body
        }
        let App(h, u) = pattern else { return Ok(()) };
        let (var, offset) = match &**u {
            Name(x) => (x, 0),
            Op('+', base, k) => match (&**base, &**k) {
                (Name(x), Num(n)) => (x, *n),
                _ => return Ok(()),
            },
            _ => return Ok(()),
        };
        if **h != name("Type")
            || self.types.get(var) != Some(&name("#level"))
            || levels.iter().any(|(n, _)| n == var)
        {
            return Ok(());
        }
        let actual = self.normal(&self.infer(c, arg)?)?;
        let mut result = &actual;
        let mut expected = domain;
        while let (Bind(All, _, _, a), Bind(All, _, _, b)) = (expected, result) {
            expected = a;
            result = b;
        }
        let mut level = self.level(result)?;
        if offset > 0 && level.0.is_empty() {
            return Err("universe level too small".into());
        }
        for n in level.0.values_mut() {
            *n = n.checked_sub(offset).ok_or("universe level too small")?;
        }
        if level.0.get("") == Some(&0) {
            level.0.remove("");
        }
        levels.push((var.clone(), level.expression()));
        Ok(())
    }

    // Infer levels across the whole call first. A later parameter can fix a
    // level used in an earlier maximum, so check every domain afterwards.
    pub(super) fn application(&self, c: &Context, t: &Term) -> Result<Term> {
        let (head, args) = t.args();
        let mut signature = self.infer(c, head)?;
        if matches!(head,Name(x) if self.types.contains_key(x)) {
            let mut levels = Params::new();
            let mut current = &signature;
            for arg in &args {
                let Bind(All, _, dom, body) = current else {
                    break;
                };
                self.infer_level(c, dom, arg, &mut levels)?;
                current = body;
            }
            signature = instantiate(&signature, &levels);
        }
        for arg in args {
            if !matches!(signature, Bind(All, ..)) {
                signature = self.normal(&signature)?
            }
            let Bind(All, x, dom, body) = signature else {
                return Err(format!("{head} does not accept this argument"));
            };
            self.check(c, arg, &dom)?;
            signature = body.sub(&x, arg);
        }
        Ok(signature)
    }
}
