//! Recover explicit arguments and arithmetic case splits for proof export.
use super::*;

impl Checker {
    pub(super) fn arithmetic_law(&self, law: &str, steps: &[Line<'_>]) -> Option<&Term> {
        if !matches!(
            steps,
            [Line {
                text: "solve" | "arithmetic" | "decide",
                ..
            }]
        ) {
            return None;
        }
        self.types.get(law)
    }

    // If x*y = n then at least one factor is at most floor(sqrt(n)).
    // Keep case analysis small enough for both external proof checkers.
    pub(in crate::certify) fn product_split(
        &self,
        law: &str,
        steps: &[Line<'_>],
    ) -> Option<(&str, &str, u64)> {
        let mut term = self.arithmetic_law(law, steps)?;
        let mut inputs = Vec::new();
        while let Bind(All, id, ty, body) = term {
            term = body;
            if **ty == name("Nat") {
                inputs.push(id);
            }
            let Op('=', a, b) = &**ty else { continue };
            let (x, y, n) = match (&**a, &**b) {
                (Op('*', x, y), Num(n)) | (Num(n), Op('*', x, y)) => (x, y, n),
                _ => continue,
            };
            let (Name(x), Name(y)) = (&**x, &**y) else {
                continue;
            };
            let upper = n.isqrt();
            if x != y && upper < 32 && inputs.contains(&x) && inputs.contains(&y) {
                return Some((x, y, upper));
            }
        }
        None
    }

    pub(in crate::certify) fn explicit_claim(&self, law: &str, params: usize) -> Option<String> {
        let mut claim = self.types.get(law)?;
        for _ in 0..params {
            let Bind(All, _, _, body) = claim else {
                return None;
            };
            claim = body;
        }
        self.explicit(claim)
    }

    pub(in crate::certify) fn explicit_value(
        &self,
        function: &str,
        tag: Option<&str>,
    ) -> Option<String> {
        let value = match &self.functions.get(function)?.body {
            Body::Return(t) => t,
            Body::Match(_, branches) => &branches.get(tag?)?.value,
        };
        self.explicit(value)
    }

    fn explicit(&self, term: &Term) -> Option<String> {
        fn synthesized(checker: &Checker, t: &Term) -> bool {
            match t {
                Bind(Lambda, x, _, _) if x.starts_with("#slot") => true,
                App(..) => {
                    let (head, args) = t.args();
                    if let Name(id) = head {
                        let count = checker.implicit.get(id).copied().unwrap_or(0);
                        if args
                            .iter()
                            .take(count)
                            .any(|arg| matches!(arg, Name(x) if checker.functions.contains_key(x)))
                        {
                            return true;
                        }
                    }
                    synthesized(checker, head) || args.iter().any(|arg| synthesized(checker, arg))
                }
                Op(_, a, b) | Bind(_, _, a, b) | Pair(a, b) => {
                    synthesized(checker, a) || synthesized(checker, b)
                }
                Field(a, _) => synthesized(checker, a),
                Name(_) | Num(_) => false,
            }
        }
        synthesized(self, term).then(|| self.lean_term(term))
    }

    fn lean_term(&self, term: &Term) -> String {
        let render = |t| self.lean_term(t);
        let ident = |x: &str| {
            if x.starts_with('#') {
                format!("«{x}»")
            } else {
                x.to_owned()
            }
        };
        match term {
            Name(x) if self.implicit.contains_key(x) => format!("@{x}"),
            Name(x) => ident(x),
            Num(n) => n.to_string(),
            App(..) => {
                let (head, args) = term.args();
                let args = args.into_iter().map(render).collect::<Vec<_>>().join(" ");
                format!("({} {args})", render(head))
            }
            Op(k, a, b) => format!("({} {k} {})", render(a), render(b)),
            Field(a, i) => format!("({}).{i}", render(a)),
            Pair(a, b) => format!("⟨{}, {}⟩", render(a), render(b)),
            Bind(kind, x, a, b) => {
                let binder = if x.starts_with('#') && !b.contains(x) {
                    "_".to_owned()
                } else {
                    ident(x)
                };
                let param = format!("({binder} : {})", render(a));
                let body = render(b);
                match kind {
                    All => format!("(∀ {param}, {body})"),
                    Exists => format!("(∃ {param}, {body})"),
                    Lambda => format!("(fun {param} => {body})"),
                    Sigma => format!("(Sigma (fun {param} => {body}))"),
                }
            }
        }
    }
}
