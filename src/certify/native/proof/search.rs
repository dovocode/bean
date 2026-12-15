//! Search only suggests ordinary proof steps. Replay checks the complete
//! suggestion against the original goal before it can become a law.
use super::*;
use crate::certify::tactics::{self, search_rules, GoalKind, SearchRule};
use crate::certify::{Attempts, Budget};

// Use the same rule language, budgets and proof replay as imported helpers.
const AUTOMATIC: &str = "helper automatic
  for any goal
    assumption
    introduce
    take apart any fact
  for both
    both
  for either
    left
    right
  for a witness
    choose any value
  for an equality
    by definition
  for any goal
    apply any fact
    apply any law
    build a value
    solve
    compare functions
    use equal indices
    try induction
    rewrite any equality";

type Rule<'a> = (GoalKind, SearchRule<'a>);

impl GoalKind {
    fn matches(self, target: &Term) -> bool {
        match self {
            Self::Any => true,
            Self::Equality => matches!(target, Op('=', ..)),
            Self::Both => matches!(target, Op('∧', ..)),
            Self::Either => matches!(target, Op('∨', ..)),
            Self::Witness => matches!(target, Bind(Exists, ..)),
            Self::Implication => matches!(target, Bind(All, x, _, _) if x == "_"),
        }
    }
}

impl Goal {
    pub(super) fn fresh_names<'a>(
        &'a self,
        checker: &'a Checker,
        prefix: &'a str,
    ) -> impl Iterator<Item = String> + 'a {
        (1..)
            .map(move |i| format!("{prefix}{i}"))
            .filter(|x| !checker.types.contains_key(x) && self.ctx.get(x).is_none())
    }
}

// A pass tries a finite proof depth and a finite range of natural
// witnesses. Double both only if at least one branch was left unexplored.
struct Pass {
    depth: usize,
    cut_off: bool,
    enumerate: bool,
}

struct Frame<'a> {
    goal: Goal,
    rules: &'a [Rule<'a>],
    choices: std::vec::IntoIter<String>,
    constructors: Option<build::Candidates>,
    numbers: Box<dyn Iterator<Item = u128>>,
    children: Option<std::vec::IntoIter<Goal>>,
    checkpoint: usize,
}

impl<'a> Frame<'a> {
    fn new(goal: Goal, rules: &'a [Rule<'a>], checkpoint: usize) -> Self {
        Self {
            goal,
            rules,
            choices: Default::default(),
            constructors: None,
            numbers: Box::new(std::iter::empty()),
            children: None,
            checkpoint,
        }
    }

    fn next_step(
        &mut self,
        checker: &Checker,
        pass: &mut Pass,
        budget: &mut Budget,
        opened: impl Fn(&str) -> bool,
    ) -> Result<Option<String>> {
        loop {
            if let Some(step) = self.choices.next() {
                return Ok(Some(step));
            }
            if let Some(n) = self.numbers.next() {
                return Ok(Some(format!("choose {n}")));
            }
            if let Some(candidates) = &mut self.constructors {
                if let Some(step) =
                    candidates.next(checker, &self.goal, budget, pass.depth, &mut pass.cut_off)?
                {
                    return Ok(Some(step));
                }
                self.constructors = None;
            }
            let Some((&(kind, rule), rest)) = self.rules.split_first() else {
                return Ok(None);
            };
            self.rules = rest;
            if !kind.matches(&self.goal.target) {
                continue;
            }
            let facts = &self.goal.ctx.0;
            match rule {
                SearchRule::Step("assumption")
                    if !facts
                        .iter()
                        .any(|(_, ty)| checker.equal(ty, &self.goal.target).is_ok()) =>
                {
                    continue
                }
                SearchRule::Step(step) => return Ok(Some(step.into())),
                SearchRule::FunctionEquality => {
                    self.choices = checker.higher_order_steps(&self.goal).into_iter();
                    continue;
                }
                SearchRule::DependentEquality => {
                    self.choices = checker.dependent_equality_steps(&self.goal).into_iter();
                    continue;
                }
                SearchRule::Build => {
                    self.constructors = Some(build::Candidates::default());
                    continue;
                }
                SearchRule::Introduce => {
                    if !matches!(self.goal.target, Bind(All, ..)) {
                        continue;
                    }
                    return Ok(Some(format!(
                        "introduce {}",
                        self.goal.fresh_names(checker, "input").next().unwrap()
                    )));
                }
                SearchRule::TakeApart => {
                    for (x, ty) in facts {
                        let (first, separator, second) = match ty {
                            Bind(Exists, ..) => ("value", " ", "evidence"),
                            Op('∧', ..) => ("left", " ", "right"),
                            Op('∨', ..) => ("left", " or ", "right"),
                            _ => continue,
                        };
                        if identifier(x).is_ok() && !opened(x) {
                            let a = self.goal.fresh_names(checker, first).next().unwrap();
                            let b = self.goal.fresh_names(checker, second).next().unwrap();
                            return Ok(Some(format!("take apart {x} as {a}{separator}{b}")));
                        }
                    }
                    continue;
                }
                SearchRule::ApplyLaw => {
                    self.choices = checker
                        .laws
                        .iter()
                        .rev()
                        .map(|law| format!("apply {law}"))
                        .collect::<Vec<_>>()
                        .into_iter();
                    continue;
                }
                SearchRule::ChooseValue | SearchRule::TryNumbers => {
                    let hints = matches!(rule, SearchRule::ChooseValue);
                    if hints {
                        self.choices = self.goal.choices(checker).into_iter();
                    }
                    if (!hints || pass.enumerate)
                        && matches!(&self.goal.target, Bind(Exists, _, domain, _) if **domain == name("Nat"))
                    {
                        let target = checker.normal(&self.goal.target).ok();
                        let (numbers, more) = intervals::candidates(
                            target.as_ref().unwrap_or(&self.goal.target),
                            pass.depth,
                        );
                        self.numbers = Box::new(numbers);
                        pass.cut_off |= more;
                    }
                    continue;
                }
                _ => {}
            }
            let mut steps = Vec::new();
            for (x, ty) in facts {
                if identifier(x).is_err() {
                    continue;
                }
                match rule {
                    SearchRule::Induction if *ty == name("Nat") && self.goal.target.contains(x) => {
                        for (id, function) in &checker.functions {
                            if matches!(function.body, Body::Match(..))
                                && self.goal.target.contains(id)
                            {
                                steps.push(format!("prove by induction on {x} using {id}"));
                            }
                        }
                    }
                    SearchRule::ApplyFact if matches!(ty, Bind(All, ..)) => {
                        steps.push(format!("apply {x}"))
                    }
                    SearchRule::RewriteEquality if matches!(ty, Op('=', ..)) => {
                        steps.push(format!("rewrite {x}"));
                        steps.push(format!("rewrite backwards {x}"));
                    }
                    _ => {}
                }
            }
            self.choices = steps.into_iter();
        }
    }
}

impl Checker {
    pub(super) fn automatic(&mut self, goal: Goal, header: &Line<'_>) -> ProofResult<()> {
        let rules = tactics::helper(AUTOMATIC, "automatic")?;
        self.search_with(goal, header, &rules)
    }

    pub(super) fn search(
        &mut self,
        goal: Goal,
        header: &Line<'_>,
        body: &[Line<'_>],
    ) -> ProofResult<()> {
        let rules: Vec<_> = search_rules(body, header.indent + 2)?
            .into_iter()
            .map(|rule| (GoalKind::Any, rule))
            .collect();
        self.search_with(goal, header, &rules)
    }

    fn search_with(
        &mut self,
        goal: Goal,
        header: &Line<'_>,
        rules: &[Rule<'_>],
    ) -> ProofResult<()> {
        let proof = self.find_steps(&goal, rules).map_err(|e| {
            e.context(|why| format!("line {}: {why}\n{}", header.number, goal.describe()))
        })?;
        self.replay(goal, header, proof)
    }

    pub(super) fn replay(
        &mut self,
        goal: Goal,
        header: &Line<'_>,
        proof: Vec<String>,
    ) -> ProofResult<()> {
        let steps: Vec<_> = proof
            .iter()
            .map(|step| {
                let text = step.trim_start();
                Line {
                    text,
                    number: header.number,
                    index: header.index,
                    indent: header.indent + step.len() - text.len(),
                }
            })
            .collect();
        if self.show {
            self.trace
                .push(format!("  {} found: {}", header.text, proof.join(" → ")));
        }
        self.steps(goal, &steps, header.indent)?;
        self.searches.push((header.index, proof));
        Ok(())
    }

    pub(super) fn find_steps(&self, goal: &Goal, rules: &[Rule<'_>]) -> ProofResult<Vec<String>> {
        let mut budget = self.options.budget();
        // Iterative deepening keeps an endless rewrite from starving a
        // later rule. All passes share the same deadline.
        const INITIAL_DEPTH: usize = 8;
        let mut depth = INITIAL_DEPTH;
        loop {
            let mut pass = Pass {
                depth,
                cut_off: false,
                enumerate: matches!(budget.attempts, Attempts::Unlimited),
            };
            let proof = self.search_pass(goal, rules, &mut budget, &mut pass)?;
            budget.check_time("search")?;
            if let Some(proof) = proof {
                return Ok(proof);
            }
            // Refute only the original law, never a failed subgoal. Test it
            // once before spending more time on progressively larger guesses.
            if depth == INITIAL_DEPTH {
                let counterexample = self.counterexample(&goal.law);
                budget.check_time("search")?;
                if let Some(values) = counterexample {
                    return Err(ProofFailure::counterexample(values));
                }
            }
            if !pass.cut_off {
                return Err("inconclusive: no proof found with these rules".into());
            }
            depth = depth
                .checked_mul(2)
                .ok_or("inconclusive: search depth exceeds platform limits")?;
        }
    }

    fn search_pass(
        &self,
        goal: &Goal,
        rules: &[Rule<'_>],
        budget: &mut Budget,
        pass: &mut Pass,
    ) -> Result<Option<Vec<String>>> {
        let mut proof = Vec::<String>::new();
        let mut stack = vec![Frame::new(goal.clone(), rules, 0)];
        while let Some((frame, ancestors)) = stack.split_last_mut() {
            if let Some(children) = &mut frame.children {
                let Some(child) = children.next() else {
                    stack.pop();
                    continue;
                };
                if ancestors
                    .iter()
                    .chain(std::iter::once(&*frame))
                    .any(|f| f.goal.ctx.0 == child.ctx.0 && f.goal.target.same(&child.target))
                {
                    frame.children = None;
                } else if ancestors.len() + 1 >= pass.depth {
                    pass.cut_off = true;
                    frame.children = None;
                } else {
                    stack.push(Frame::new(child, rules, proof.len()));
                }
                continue;
            }

            // If one child failed, discard all siblings proved by this choice.
            proof.truncate(frame.checkpoint);
            // Opening a fact adds fresh names, so ordinary goal cycle detection
            // cannot spot a second opening. Only ancestors affect this branch.
            let opened = |x: &str| {
                let prefix = format!("take apart {x} as ");
                ancestors
                    .iter()
                    .any(|f| proof[f.checkpoint].starts_with(&prefix))
            };
            let Some(step) = frame.next_step(self, pass, budget, opened)? else {
                stack.pop();
                let Some(parent) = stack.last_mut() else {
                    return Ok(None);
                };
                parent.children = None;
                continue;
            };
            budget.attempt("search")?;
            if let Ok(children) = self.step(frame.goal.clone(), &step, &[], 0, &mut vec![]) {
                proof.push(step);
                frame.children = Some(children.into_iter());
            }
        }
        Ok(Some(proof))
    }
}
