//! Suggest constructor terms. The ordinary use, choose and apply steps
//! check the fields and indices again when the proof is replayed.
use super::*;
use crate::certify::Budget;

// A path records which alternative to take at each field in traversal order.
// Only generate another witness if the previous one failed its predicate.
#[derive(Default)]
pub(super) struct Candidates {
    path: Vec<usize>,
    done: bool,
}

impl Candidates {
    pub(super) fn next(
        &mut self,
        checker: &Checker,
        goal: &Goal,
        budget: &mut Budget,
        depth: usize,
        cut_off: &mut bool,
    ) -> Result<Option<String>> {
        if self.done {
            return Ok(None);
        }
        let (action, target) = match &goal.target {
            App(head, _) if **head == name("Nonempty") => {
                self.done = true;
                return Ok(Some("construct".into()));
            }
            Bind(Exists, _, domain, _) => ("choose", domain.as_ref()),
            target => ("use", target),
        };
        let (Name(family), _) = target.args() else {
            return Ok(None);
        };
        if family != "Nat" && !checker.families.contains_key(family) {
            return Ok(None);
        }

        // A parenthesized argument costs two parser levels on replay.
        let limit = depth.min(term::MAX_DEPTH / 2);
        while !self.done {
            let mut builder = Builder {
                checker,
                ctx: &goal.ctx,
                budget,
                path: &mut self.path,
                next_branch: None,
                position: 0,
                limit,
                witness: match &goal.target {
                    Bind(Exists, x, _, body) => Some((x, body)),
                    _ => None,
                },
                pending: vec![],
                truncated: false,
                partial: None,
            };
            let value = builder.value(target)?;
            if builder.truncated
                && (builder.partial.is_none() || builder.witness.is_some())
                && limit < term::MAX_DEPTH / 2
            {
                *cut_off = true;
            }
            let partial = builder.partial;
            if let Some(i) = builder.next_branch {
                self.path.truncate(i + 1);
                self.path[i] += 1;
            } else {
                self.done = true;
            }
            if let Some(term) = value {
                return Ok(Some(format!("{action} {term}")));
            }
            if partial.is_some() {
                return Ok(partial);
            }
        }
        Ok(None)
    }
}

struct Builder<'a> {
    checker: &'a Checker,
    ctx: &'a Context,
    budget: &'a mut Budget,
    path: &'a mut Vec<usize>,
    next_branch: Option<usize>,
    position: usize,
    limit: usize,
    witness: Option<(&'a str, &'a Term)>,
    pending: Vec<Term>,
    truncated: bool,
    partial: Option<String>,
}

impl Builder<'_> {
    fn select(&mut self, count: usize) -> usize {
        let i = self.position;
        self.position += 1;
        if self.path.len() == i {
            self.path.push(0);
        }
        if self.path[i] + 1 < count {
            self.next_branch = Some(i);
        }
        self.path[i]
    }

    fn value(&mut self, ty: &Term) -> Result<Option<Term>> {
        let ty = self.checker.normal(ty)?;
        let locals: Vec<_> = self
            .ctx
            .0
            .iter()
            .filter(|(id, t)| identifier(id).is_ok() && self.checker.equal(t, &ty).is_ok())
            .collect();
        let (head, args) = ty.args();
        let family = match head {
            Name(id) => self.checker.families.get(id).filter(|f| !f.coinductive),
            _ => None,
        };
        let (params, indices) = match family {
            Some(data) => data.arguments(&args)?,
            None => (&[][..], &[][..]),
        };
        // Discard incompatible constant indices before branching. Otherwise
        // every recursive call would revisit the same impossible base case.
        let constructors = family
            .into_iter()
            .flat_map(|f| &f.constructors)
            .filter(|ctor| {
                ctor.indices.iter().zip(indices).all(
                    |(pattern, actual)| !matches!((pattern, *actual), (Num(a), Num(b)) if a != b),
                )
            })
            .collect::<Vec<_>>();
        let count = constructors.len();
        let index = self.select(locals.len() + count + usize::from(ty == name("Nat")));
        if let Some((id, _)) = locals.get(index) {
            return Ok(Some(name(id)));
        }
        if ty == name("Nat") {
            return Ok(Some(Num(0)));
        }
        let Some(constructor) = constructors.get(index - locals.len()) else {
            return Ok(None);
        };
        let Some(family) = family else {
            return Ok(None);
        };
        if self.witness.is_none() && self.pending.contains(&ty) {
            return Ok(None);
        }
        if self.pending.len() >= self.limit {
            self.truncated = true;
            return Ok(None);
        }
        self.budget.attempt("search")?;
        let mut fields = self.checker.family_params(self.ctx, family, params)?;
        let root = self.pending.is_empty();
        let mut term = name(&constructor.tag);
        self.pending.push(ty.clone());
        let mut prefix_branch = self.next_branch;
        for (i, (field, domain)) in constructor.fields.iter().enumerate() {
            let domain = instantiate(domain, &fields);
            let mut patterns = constructor
                .indices
                .iter()
                .zip(indices)
                .filter(|(pattern, _)| pattern.contains(field))
                .peekable();
            // Keep short terms inline. For a longer chain the outer search
            // can prove independent fields one by one on its heap stack.
            let split = root
                && constructor.independent_suffix(i).is_ok()
                && (self.witness.is_none() || i + 1 == constructor.fields.len());
            // Peel recursive wrappers immediately. For other fields try
            // compact values first, then let witness search derive a value.
            if let Some((x, body)) = self.witness.filter(|_| split) {
                let condition = body.sub(x, &term.clone().app(name("#tail")));
                if let Ok(reduced) = self.checker.normal(&condition) {
                    if reduced.contains("#tail")
                        && !reduced.contains(&constructor.tag)
                        && (domain.args().0 == head || self.select(2) == 1)
                    {
                        self.partial = Some(format!("choose through {term}"));
                        return Ok(None);
                    }
                }
            }
            let next = if patterns.peek().is_some() {
                patterns.find_map(|(pattern, index)| argument_for(field, &domain, pattern, index))
            } else {
                let limit = self.limit;
                if split && self.witness.is_none() {
                    const INLINE_DEPTH: usize = 4;
                    self.limit = INLINE_DEPTH;
                }
                let value = self.value(&domain)?;
                self.limit = limit;
                value
            };
            let Some(next) = next else {
                if split && self.truncated {
                    // When a tail has choices, prove the property for any
                    // tail before trying all combinations of its fields.
                    let branching = self.next_branch != prefix_branch;
                    if self.witness.is_none() || branching || self.limit == term::MAX_DEPTH / 2 {
                        self.next_branch = prefix_branch;
                        let step = if self.witness.is_some() {
                            "choose using"
                        } else {
                            "apply"
                        };
                        self.partial = Some(format!("{step} {term}"));
                    }
                }
                return Ok(None);
            };
            if !split {
                prefix_branch = self.next_branch;
            }
            fields.push((field.clone(), next.clone()));
            term = term.app(next);
        }
        self.pending.pop();
        Ok(self
            .checker
            .check(self.ctx, &term, &ty)
            .is_ok()
            .then_some(term))
    }
}
