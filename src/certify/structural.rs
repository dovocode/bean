//! Translate constructor cases and folds into native inductive definitions.
//! Lean and Rocq each run their own positivity and termination checks.
use super::{identifier, integer::Backend};
use crate::lean::ast::*;
use crate::lean::kernel::{BranchProof, ProofTerm, RewriteSource};
use std::fmt::Write;

impl Backend {
    pub(super) fn data_types(self, program: &Program, out: &mut String) -> Result<(), String> {
        for data in &program.types {
            identifier(&data.name)?;
            if data.is_unique {
                return Err(format!("cannot export single-use enum '{}'", data.name));
            }
            let mut name = format!("D_{}", data.name);
            let mut applied = name.clone();
            let mut implicit = String::new();
            for index in &data.type_params {
                let ty = self.value_type(program, Type::TypeVar(*index))?;
                write!(name, " ({ty} : Type)").unwrap();
                write!(applied, " {ty}").unwrap();
                write!(implicit, " {{{ty}}}").unwrap();
            }
            match self {
                Self::Lean => writeln!(out, "inductive {name} where"),
                Self::Rocq => writeln!(out, "Inductive {name} : Type :="),
            }
            .unwrap();
            for ctor in &data.constructors {
                identifier(&ctor.name)?;
                let tag = self.tag(data, ctor);
                write!(out, "  | {tag} : ").unwrap();
                for (_, ty) in &ctor.fields {
                    write!(out, "{} -> ", self.argument_type(program, *ty)?).unwrap();
                }
                writeln!(out, "{applied}").unwrap();
            }
            if self == Self::Rocq {
                out.pop();
                out.push_str(".\n");
                if !implicit.is_empty() {
                    for ctor in &data.constructors {
                        writeln!(
                            out,
                            "Arguments {}{implicit}{}.",
                            self.tag(data, ctor),
                            " _".repeat(ctor.fields.len())
                        )
                        .unwrap();
                    }
                }
            }
            out.push('\n');
        }
        Ok(())
    }

    fn tag(self, data: &DataDecl, ctor: &CtorDecl) -> String {
        match self {
            Self::Lean => format!("c_{}", ctor.name),
            Self::Rocq => format!("C_{}_{}", data.name, ctor.name),
        }
    }

    pub(super) fn constructor(self, program: &Program, data_idx: usize, ctor_idx: usize) -> String {
        let data = &program.types[data_idx];
        let tag = self.tag(data, &data.constructors[ctor_idx]);
        match self {
            Self::Lean => format!("D_{}.{tag}", data.name),
            Self::Rocq => tag,
        }
    }

    pub(super) fn cases(
        self,
        program: &Program,
        scrutinee: &Expr,
        arms: &[MatchArm],
    ) -> Result<String, String> {
        let mut result = format!("(match {} with", self.term(program, scrutinee)?);
        for arm in arms {
            result.push_str("\n    | ");
            match &arm.pattern {
                Pattern::Wildcard => result.push('_'),
                Pattern::Ctor {
                    data_idx,
                    ctor_idx,
                    bindings,
                } => {
                    result.push_str(&self.constructor(program, *data_idx, *ctor_idx));
                    for binding in bindings {
                        result.push(' ');
                        if binding == "_" {
                            result.push('_');
                        } else {
                            result.push_str(&self.variable(binding)?);
                        }
                    }
                }
            }
            let body = self.term(program, &arm.body)?.replace('\n', "\n    ");
            write!(result, " => {body}").unwrap();
        }
        result.push_str(if self == Self::Lean { ")" } else { " end)" });
        Ok(result)
    }

    // Bean selects the split and lemma arguments. Every fact below must be
    // an application of an earlier theorem or a native induction hypothesis.
    pub(super) fn induction(
        self,
        program: &Program,
        law: &TheoremDecl,
        proof: &ProofTerm,
        functions: &[String],
    ) -> Result<Option<String>, String> {
        let mut proof = proof;
        while let ProofTerm::Exists {
            requirements, body, ..
        } = proof
        {
            if !requirements.is_empty() {
                return Ok(None);
            }
            proof = body;
        }
        let ProofTerm::Induct {
            var,
            data_idx,
            with_ih,
            branches,
        } = proof
        else {
            return Ok(None);
        };
        let data = &program.types[*data_idx];
        let mut steps = String::new();
        let other: Vec<_> = law.params.iter().filter(|(n, _)| n != var).collect();
        let generalize = *with_ih && !other.is_empty() && law.preconds.is_empty();
        let names = other
            .iter()
            .map(|(n, _)| self.variable(n))
            .collect::<Result<Vec<_>, _>>()?
            .join(" ");
        let input = self.variable(var)?;
        let mut patterns = Vec::new();
        for branch in branches {
            let ctor = &data.constructors[branch.ctor_idx];
            let mut fields = Vec::new();
            let mut hypotheses = Vec::new();
            let mut count = 0;
            for (name, (_, ty)) in branch.field_vars.iter().zip(&ctor.fields) {
                fields.push(self.variable(name)?);
                if *with_ih
                    && program
                        .data_idx_of(*ty)
                        .is_some_and(|(d, _)| d == *data_idx)
                {
                    let ih = format!("ih{count}");
                    count += 1;
                    match self {
                        Self::Lean => hypotheses.push(ih),
                        Self::Rocq => fields.push(ih),
                    }
                }
            }
            fields.extend(hypotheses);
            patterns.push((fields.join(" "), count));
        }
        match self {
            Self::Lean => {
                let tactic = if *with_ih { "induction" } else { "cases" };
                write!(steps, "  {tactic} {input}").unwrap();
                if generalize {
                    write!(steps, " generalizing {names}").unwrap();
                }
                steps.push_str(" with\n");
            }
            Self::Rocq => {
                if generalize {
                    writeln!(steps, "  revert {names}.").unwrap();
                }
                let tactic = if *with_ih { "induction" } else { "destruct" };
                let cases = patterns
                    .iter()
                    .map(|(pattern, _)| pattern.as_str())
                    .collect::<Vec<_>>();
                write!(steps, "  {tactic} {input} as [{}]", cases.join(" | ")).unwrap();
                if generalize {
                    write!(steps, "; intros {names}").unwrap();
                }
                steps.push_str(".\n");
            }
        }
        for (branch, (pattern, ih_count)) in branches.iter().zip(patterns) {
            let ctor = &data.constructors[branch.ctor_idx];
            match self {
                Self::Lean => {
                    let tag = self.tag(data, ctor);
                    writeln!(steps, "  | {} =>", format!("{tag} {pattern}").trim_end()).unwrap();
                }
                Self::Rocq => steps.push_str("  -\n"),
            }
            let generalized = if generalize { &other[..] } else { &[] };
            steps.push_str(&self.facts(program, &branch.body, generalized, "    ")?);
            let splits = common_splits(&branch.body);
            match self {
                Self::Lean => {
                    for (n, expr) in splits.iter().enumerate() {
                        writeln!(
                            steps,
                            "    cases split{n} : {} <;>",
                            self.term(program, expr)?
                        )
                        .unwrap();
                    }
                    writeln!(steps, "    grind [{}]", functions.join(", ")).unwrap();
                }
                Self::Rocq => {
                    steps.push_str("    reduce_program; ");
                    for expr in splits {
                        write!(steps, "destruct {}; ", self.term(program, expr)?).unwrap();
                    }
                    if matches!(branch.body, BranchProof::IfSplit { .. }) {
                        for (name, ty) in &other {
                            if *ty == Type::Bool {
                                write!(steps, "destruct {}; ", self.variable(name)?).unwrap();
                            }
                        }
                        steps.push_str("reduce_program; ");
                        for i in 0..ih_count {
                            write!(steps, "try rewrite ih{i}; ").unwrap();
                        }
                    }
                    steps.push_str("solve_branch.\n");
                }
            }
        }
        Ok(Some(steps))
    }

    pub(super) fn direct_facts(
        self,
        program: &Program,
        proof: &ProofTerm,
    ) -> Result<String, String> {
        match proof {
            ProofTerm::Direct(branch) => {
                let mut steps = self.facts(program, branch, &[], "  ")?;
                for (i, expr) in common_splits(branch).iter().enumerate() {
                    let value = self.term(program, expr)?;
                    match self {
                        Self::Lean => writeln!(steps, "  all_goals cases split{i} : {value}"),
                        Self::Rocq => writeln!(steps, "  all: destruct {value} eqn:split{i}."),
                    }.unwrap();
                }
                Ok(steps)
            }
            _ => Ok(String::new()),
        }
    }

    fn facts(
        self,
        program: &Program,
        branch: &BranchProof,
        other: &[&(String, Type)],
        indent: &str,
    ) -> Result<String, String> {
        let mut steps = String::new();
        if let BranchProof::Leaf { rewrites } = branch {
            let mut facts = std::collections::BTreeSet::new();
            'rewrite: for rewrite in rewrites {
                let (mut fact, params) = match rewrite.source {
                    RewriteSource::IH(i) if !other.is_empty() => (format!("ih{i}"), other.to_vec()),
                    RewriteSource::IH(_) => continue,
                    RewriteSource::Lemma(i) => {
                        let lemma = &program.theorems[i];
                        (format!("law_{}", lemma.name), lemma.params.iter().collect())
                    }
                };
                for (n, _) in params {
                    // Reverse matches can omit variables absent from one side.
                    // Only pass fully instantiated facts to the external checker.
                    let Some(arg) = rewrite.subst.iter().find(|(k, _)| k == n) else {
                        continue 'rewrite;
                    };
                    write!(fact, " {}", self.term(program, &arg.1)?).unwrap();
                }
                facts.insert(fact);
            }
            for fact in facts {
                match self {
                    Self::Lean => writeln!(steps, "{indent}have := {fact}"),
                    Self::Rocq => writeln!(steps, "{indent}pose proof ({fact})."),
                }
                .unwrap();
            }
        }
        Ok(steps)
    }
}

// Split once per expression shared by all branches at this depth. The external
// prover handles the remaining branch-specific conditions.
fn common_splits(branch: &BranchProof) -> Vec<&Expr> {
    let mut splits = Vec::new();
    let mut level = vec![branch];
    while let Some(BranchProof::DataSplit { scrutinee, .. }) = level.first().copied() {
        let mut next = Vec::new();
        for proof in level {
            match proof {
                BranchProof::DataSplit {
                    scrutinee: expr,
                    branches,
                    ..
                } if expr == scrutinee => {
                    next.extend(branches.iter().map(|b| &b.body));
                }
                _ => return splits,
            }
        }
        splits.push(scrutinee);
        level = next;
    }
    splits
}
