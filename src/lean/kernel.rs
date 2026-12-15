//! Isolated, E-Graph-Free Proof-Term Kernel for Bean (`--verdict` / `--emit-proof-terms`).
//!
//! Zero imports from `egraph.rs`, `ring.rs`, or `prover.rs`.
//! Independently re-checks every `ProofTerm` from scratch:
//!   - Strict topological lemma order (no unverified or circular lemma citations)
//!   - Syntactic verification of every `GroundRewrite` against an already-verified lemma or
//!     strictly-smaller inductive hypothesis (no E-matching or heuristic search!)
//!   - Exhaustive constructor coverage in every `Induct` and `DataSplit`
//!   - Exhaustive boolean coverage in every `CasesBool` and `IfSplit`
//!   - Ground-only congruence + definitional unfolding + standalone polynomial ring + QF_LIA check.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write;

use super::ast::*;
use super::predicate::{Predicate, Predicates};
use crate::prove::rat::BigInt;
use crate::prove::smt::{solve, Formula, LinLe, SolveResult};

const KERNEL_MAX_NODES: usize = 8_000;
const KERNEL_MAX_UNFOLD_PASSES: usize = 24;
// Closed equalities can require a long chain of dependent computations
// (e.g. build an array, update it, then compute an index and read it).
const CLOSED_EQUALITY_PASSES: usize = 64;

#[derive(Debug, Clone)]
pub enum ProofTerm {
    CubicDescent(Box<crate::prove::descent::Descent<Expr>>),
    Direct(BranchProof),
    CasesBool {
        var: String,
        false_proof: Box<ProofTerm>,
        true_proof: Box<ProofTerm>,
    },
    Induct {
        var: String,
        data_idx: usize,
        with_ih: bool,
        branches: Vec<CtorBranchProof>,
    },
    Calc {
        steps: Vec<(Expr, BranchProof)>,
        final_step: BranchProof,
    },
    Exists {
        var: String,
        witness: Expr,
        requirements: Vec<ProofTerm>,
        body: Box<ProofTerm>,
    },
}

#[derive(Debug, Clone)]
pub struct CtorBranchProof {
    pub ctor_idx: usize,
    pub field_vars: Vec<String>,
    pub body: BranchProof,
}

#[derive(Debug, Clone)]
pub enum BranchProof {
    IfSplit {
        cond: Expr,
        then_proof: Box<BranchProof>,
        else_proof: Box<BranchProof>,
    },
    DataSplit {
        scrutinee: Expr,
        data_idx: usize,
        branches: Vec<DataBranchProof>,
    },
    Leaf {
        rewrites: Vec<GroundRewrite>,
    },
}

#[derive(Debug, Clone)]
pub struct DataBranchProof {
    pub ctor_idx: usize,
    pub field_vars: Vec<String>,
    pub body: BranchProof,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RewriteSource {
    IH(usize),
    Lemma(usize),
}

/// Concrete ground instantiation of an inductive hypothesis or previously verified lemma.
#[derive(Debug, Clone)]
pub struct GroundRewrite {
    pub source: RewriteSource,
    pub reversed: bool,
    pub subst: Vec<(String, Expr)>,
    pub inst_lhs: Expr,
    pub inst_rhs: Expr,
}

impl ProofTerm {
    pub(crate) fn require_exportable(&self) -> Result<(), String> {
        match self {
            Self::CubicDescent(_) => Err(crate::prove::descent::NO_EXPORT.into()),
            Self::CasesBool { false_proof, true_proof, .. } => {
                false_proof.require_exportable()?;
                true_proof.require_exportable()
            }
            Self::Exists { requirements, body, .. } => {
                for proof in requirements {
                    proof.require_exportable()?;
                }
                body.require_exportable()
            }
            _ => Ok(()),
        }
    }

    /// Renders an auditable, BendTT-style proof term for `--emit-proof-terms`.
    pub fn render(&self, program: &Program, thm: &TheoremDecl) -> String {
        let mut out = String::new();
        let kind = if thm.is_law { "law" } else { "theorem" };
        writeln!(out, "{kind} {} :=", thm.name).unwrap();
        if thm.pointwise.is_some() {
            for (name, ty) in &thm.params {
                writeln!(out, "  for any {name}: {}", program.type_name(*ty)).unwrap();
            }
        }
        render_term(self, program, 2, &mut out);
        out
    }
}

fn render_witness(expr: &Expr, program: &Program) -> Option<String> {
    match expr {
        Expr::Lambda { params, body, .. } => {
            let names: Vec<_> = params.iter().map(|(name, _)| name.clone()).collect();
            format_sample_callback(&names, body)
        }
        Expr::Var(name) => Some(name.clone()),
        Expr::UnOp(UnOp::Not, arg) => {
            let Expr::Var(name) = arg.as_ref() else { return None };
            Some(format!("not {name}"))
        }
        Expr::BinOp(BinOp::Mul, a, b) => {
            let factor = render_witness(a, program)?;
            let term = render_witness(b, program)?;
            if matches!(a.as_ref(), Expr::Int(_)) && matches!(b.as_ref(), Expr::Var(_)) {
                Some(format!("{factor} * {term}"))
            } else {
                Some(format!("({factor}) * ({term})"))
            }
        }
        Expr::BinOp(op @ (BinOp::Add | BinOp::Sub), a, b) => {
            let left = render_witness(a, program)?;
            let mut right = render_witness(b, program)?;
            if matches!(b.as_ref(), Expr::BinOp(..)) {
                right = format!("({right})");
            }
            let sign = if *op == BinOp::Add { "+" } else { "-" };
            Some(format!("{left} {sign} {right}"))
        }
        Expr::Int(n) => Some(n.to_string()),
        Expr::Bool(b) => Some(b.to_string()),
        Expr::Ctor { data_idx, ctor_idx, args, .. } => {
            let name = &program.types[*data_idx].constructors[*ctor_idx].name;
            if args.is_empty() {
                return Some(name.clone());
            }
            let fields = args.iter().map(|arg| render_witness(arg, program))
                .collect::<Option<Vec<_>>>()?;
            Some(format!("{name}({})", fields.join(", ")))
        }
        _ => None,
    }
}

fn render_term(term: &ProofTerm, program: &Program, indent: usize, out: &mut String) {
    let pad = " ".repeat(indent);
    match term {
        ProofTerm::CubicDescent(_) => {
            writeln!(out, "{pad}infinite descent on the absolute product").unwrap();
            for step in crate::prove::descent::STEPS {
                writeln!(out, "{pad}  {step}").unwrap();
            }
        }
        ProofTerm::Direct(bp) => render_branch(bp, program, indent, out),
        ProofTerm::CasesBool {
            var,
            false_proof,
            true_proof,
        } => {
            writeln!(out, "{pad}cases_bool {var}:").unwrap();
            writeln!(out, "{pad}  false =>").unwrap();
            render_term(false_proof, program, indent + 4, out);
            writeln!(out, "{pad}  true =>").unwrap();
            render_term(true_proof, program, indent + 4, out);
        }
        ProofTerm::Induct {
            var,
            data_idx,
            with_ih,
            branches,
        } => {
            let kw = if *with_ih { "induct" } else { "cases" };
            writeln!(out, "{pad}{kw} {var} : {}:", program.types[*data_idx].name).unwrap();
            for b in branches {
                let cname = &program.types[*data_idx].constructors[b.ctor_idx].name;
                let flds = if b.field_vars.is_empty() {
                    String::new()
                } else {
                    format!("({})", b.field_vars.join(", "))
                };
                writeln!(out, "{pad}  case {cname}{flds} =>").unwrap();
                render_branch(&b.body, program, indent + 4, out);
            }
        }
        ProofTerm::Calc { steps, final_step } => {
            writeln!(out, "{pad}calc ({} links):", steps.len() + 1).unwrap();
            for (i, (_, bp)) in steps.iter().enumerate() {
                writeln!(out, "{pad}  link {} =>", i + 1).unwrap();
                render_branch(bp, program, indent + 4, out);
            }
            writeln!(out, "{pad}  final =>").unwrap();
            render_branch(final_step, program, indent + 4, out);
        }
        ProofTerm::Exists { var, witness, requirements, body } => {
            writeln!(out, "{pad}exists {var} (witness provided):").unwrap();
            if let Some(value) = render_witness(witness, program) {
                writeln!(out, "{pad}  {var} = {value}").unwrap();
            }
            for (i, check) in requirements.iter().enumerate() {
                writeln!(out, "{pad}  witness condition {}:", i + 1).unwrap();
                render_term(check, program, indent + 4, out);
            }
            render_term(body, program, indent + 2, out);
        }
    }
}

fn render_branch(bp: &BranchProof, program: &Program, indent: usize, out: &mut String) {
    let pad = " ".repeat(indent);
    match bp {
        BranchProof::IfSplit {
            then_proof,
            else_proof,
            ..
        } => {
            writeln!(out, "{pad}if_split:").unwrap();
            writeln!(out, "{pad}  then =>").unwrap();
            render_branch(then_proof, program, indent + 4, out);
            writeln!(out, "{pad}  else =>").unwrap();
            render_branch(else_proof, program, indent + 4, out);
        }
        BranchProof::DataSplit {
            data_idx, branches, ..
        } => {
            writeln!(out, "{pad}data_split {}:", program.types[*data_idx].name).unwrap();
            for b in branches {
                let cname = &program.types[*data_idx].constructors[b.ctor_idx].name;
                writeln!(out, "{pad}  case {cname} =>").unwrap();
                render_branch(&b.body, program, indent + 4, out);
            }
        }
        BranchProof::Leaf { rewrites } => {
            let mut tags: Vec<String> = Vec::new();
            for r in rewrites {
                let tag = match r.source {
                    RewriteSource::IH(i) => format!("ih#{i}"),
                    RewriteSource::Lemma(idx) => program.theorems[idx].name.clone(),
                };
                if !tags.contains(&tag) {
                    tags.push(tag);
                }
            }
            if tags.is_empty() {
                writeln!(out, "{pad}qed (def/ring/lia)").unwrap();
            } else {
                writeln!(
                    out,
                    "{pad}qed ({} ground rewrites from [{}])",
                    rewrites.len(),
                    tags.join(", ")
                )
                .unwrap();
            }
        }
    }
}

/// Independently verifies every proof term in strict topological order.
pub fn verify_program_proofs(program: &Program, proofs: &[ProofTerm]) -> Result<(), String> {
    if proofs.len() != program.theorems.len() {
        return Err(format!(
            "kernel error: expected {} proof terms, got {}",
            program.theorems.len(),
            proofs.len()
        ));
    }
    let mut verified_lemmas: HashSet<usize> = HashSet::new();
    for (thm_idx, (thm, proof)) in program.theorems.iter().zip(proofs.iter()).enumerate() {
        verify_theorem_term(program, thm_idx, thm, proof, &verified_lemmas)
            .map_err(|e| format!("kernel rejected proof for '{}': {e}", thm.name))?;
        verified_lemmas.insert(thm_idx);
    }
    Ok(())
}

#[derive(Clone)]
struct IhEq {
    lhs: Expr,
    rhs: Expr,
}

// Only the lambda's own parameters may appear in an inferred predicate.
fn valid_predicate(body: &Expr, params: &[(String, Type)]) -> bool {
    let bound = |name: &String, ty| params.iter().any(|(n, t)| n == name && *t == ty);
    match body {
        Expr::Bool(_) => true,
        Expr::Var(name) => bound(name, Type::Bool),
        Expr::UnOp(UnOp::Not, arg) => valid_predicate(arg, params),
        Expr::BinOp(BinOp::Eq, a, b) => match (a.as_ref(), b.as_ref()) {
            (Expr::Var(name), Expr::Int(_)) => bound(name, Type::Int),
            (Expr::Var(name), Expr::Bool(_)) => bound(name, Type::Bool),
            _ => false,
        },
        Expr::BinOp(BinOp::And | BinOp::Or, a, b) => {
            valid_predicate(a, params) && valid_predicate(b, params)
        }
        _ => false,
    }
}

// Inferred inputs bypass the expression parser. Check their small expression
// language here, independently of the search that selected them.
fn valid_input(program: &Program, law: &TheoremDecl, expr: &Expr, ty: Type) -> bool {
    match expr {
        Expr::Lambda { params, body, single_use, ret_ty } => {
            let (Type::Fn(i) | Type::OnceFn(i)) = ty else { return false };
            let (args, ret) = &program.fn_types[i];
            *single_use == matches!(ty, Type::OnceFn(_))
                && *ret == Type::Bool && ret == ret_ty
                && !args.is_empty() && args.iter().all(|t| matches!(t, Type::Int | Type::Bool))
                && params.iter().map(|(_, t)| t).eq(args)
                && params.iter().map(|(n, _)| n).collect::<HashSet<_>>().len() == params.len()
                && valid_predicate(body, params)
        }
        Expr::Var(name) => !program.is_type_unique(ty)
            && law.params.iter().any(|(n, t)| n == name && *t == ty),
        Expr::Int(_) => ty == Type::Int,
        Expr::Bool(_) => ty == Type::Bool,
        Expr::UnOp(UnOp::Not, arg) => ty == Type::Bool && valid_input(program, law, arg, ty),
        Expr::BinOp(BinOp::Mul, a, b) => ty == Type::Int
            && matches!(a.as_ref(), Expr::Int(_)) && valid_input(program, law, b, ty),
        Expr::BinOp(BinOp::Add | BinOp::Sub, a, b) => ty == Type::Int
            && valid_input(program, law, a, ty) && valid_input(program, law, b, ty),
        Expr::Ctor { data_idx, ctor_idx, type_args, args } => {
            if program.data_idx_of(ty) != Some((*data_idx, type_args.as_slice())) {
                return false;
            }
            let Some(ctor) = program.types[*data_idx].constructors.get(*ctor_idx) else {
                return false;
            };
            ctor.fields.len() == args.len() && ctor.fields_for(type_args).zip(args)
                .all(|((_, field_ty), arg)| valid_input(program, law, arg, field_ty))
        }
        _ => false,
    }
}

fn verify_theorem_term(
    program: &Program,
    thm_idx: usize,
    thm: &TheoremDecl,
    proof: &ProofTerm,
    verified_lemmas: &HashSet<usize>,
) -> Result<(), String> {
    if let Some(ex) = thm.existentials.first() {
        let ex_var = &ex.name;
        let ProofTerm::Exists { var, witness, requirements, body } = proof else {
            return Err(format!(
                "existential theorem '{}' requires a ProofTerm::Exists witness",
                thm.name
            ));
        };
        if var != ex_var {
            return Err(format!(
                "existential variable mismatch: expected '{ex_var}', got '{var}'"
            ));
        }
        let ProofStrategy::Witness { witness: expected, inner } = &thm.proof.strategy else {
            return Err(format!("missing type-checked witness '{ex_var}'"));
        };
        if expected != witness {
            return Err("witness differs from the type-checked expression".to_string());
        }
        if thm.pointwise.is_some() && !valid_input(program, thm, witness, ex.ty) {
            return Err(format!("invalid input witness for '{ex_var}'"));
        }
        if requirements.len() != ex.requirements.len() {
            return Err("wrong number of witness conditions".to_string());
        }
        let mut inst = thm.clone();
        inst.existentials.clear();
        for ((op, lhs, rhs), term) in ex.requirements.iter().zip(requirements) {
            inst.op = *op;
            inst.lhs = k_subst_var(lhs, ex_var, witness);
            inst.rhs = k_subst_var(rhs, ex_var, witness);
            verify_theorem_term(program, thm_idx, &inst, term, verified_lemmas)?;
        }
        inst.existentials = thm.existentials.clone();
        inst.existentials.remove(0);
        for later in &mut inst.existentials {
            for (_, left, right) in &mut later.requirements {
                *left = k_subst_var(left, ex_var, witness);
                *right = k_subst_var(right, ex_var, witness);
            }
        }
        inst.proof.strategy = (**inner).clone();
        inst.op = thm.op;
        inst.lhs = k_subst_var(&thm.lhs, ex_var, witness);
        inst.rhs = k_subst_var(&thm.rhs, ex_var, witness);
        return verify_theorem_term(program, thm_idx, &inst, body, verified_lemmas);
    }
    match proof {
        ProofTerm::CubicDescent(proof) => {
            if !super::descent::roots(program, thm).is_some_and(|roots| proof.check(&roots)) {
                return Err("invalid cubic descent or missing nonzero premise".into());
            }
            Ok(())
        }
        ProofTerm::Exists { .. } => Err(format!(
            "ProofTerm::Exists supplied for non-existential theorem '{}'",
            thm.name
        )),
        ProofTerm::Direct(bp) => {
            let mut kg = KernelGraph::new();
            let env = k_init_skolems(&mut kg, &thm.params);
            let mut assumptions = Vec::new();
            k_lower_preconds(&mut kg, &thm.preconds, &env, program, &mut assumptions);
            let lhs_id = kg
                .add_expr(&thm.lhs, &env, program)
                .ok_or_else(|| "could not lower LHS".to_string())?;
            let rhs_id = kg
                .add_expr(&thm.rhs, &env, program)
                .ok_or_else(|| "could not lower RHS".to_string())?;
            check_branch(
                program,
                thm_idx,
                &mut kg,
                &env,
                lhs_id,
                thm.op,
                rhs_id,
                &[],
                &assumptions,
                bp,
                verified_lemmas,
            )
        }
        ProofTerm::CasesBool {
            var,
            false_proof,
            true_proof,
        } => {
            let Some((_, Type::Bool)) = thm.params.iter().find(|(n, _)| n == var) else {
                return Err(format!("CasesBool variable '{var}' is not a Bool parameter"));
            };
            for (val, sub) in [(false, false_proof), (true, true_proof)] {
                let mut sub_thm = thm.clone();
                sub_thm.lhs = k_subst_var(&thm.lhs, var, &Expr::Bool(val));
                sub_thm.rhs = k_subst_var(&thm.rhs, var, &Expr::Bool(val));
                sub_thm.preconds = thm
                    .preconds
                    .iter()
                    .map(|p| k_subst_var(p, var, &Expr::Bool(val)))
                    .collect();
                verify_theorem_term(program, thm_idx, &sub_thm, sub, verified_lemmas)?;
            }
            Ok(())
        }
        ProofTerm::Induct {
            var,
            data_idx,
            with_ih,
            branches,
        } => {
            let Some((_, var_ty)) = thm.params.iter().find(|(n, _)| n == var) else {
                return Err(format!("Induct variable '{var}' is not a parameter"));
            };
            let Some((actual_data, _)) = program.data_idx_of(*var_ty) else {
                return Err(format!("Induct variable '{var}' is not an inductive type"));
            };
            if actual_data != *data_idx {
                return Err(format!(
                    "Induct data type mismatch for '{var}': expected {}, got {}",
                    program.types[actual_data].name, program.types[*data_idx].name
                ));
            }
            let data = &program.types[*data_idx];
            let mut covered = vec![false; data.constructors.len()];
            for b in branches {
                if b.ctor_idx >= data.constructors.len() {
                    return Err(format!("invalid constructor index {}", b.ctor_idx));
                }
                if covered[b.ctor_idx] {
                    return Err(format!(
                        "duplicate constructor case '{}'",
                        data.constructors[b.ctor_idx].name
                    ));
                }
                covered[b.ctor_idx] = true;
            }
            if let Some(missing) = covered.iter().position(|&c| !c) {
                return Err(format!(
                    "incomplete constructor coverage: missing '{}'",
                    data.constructors[missing].name
                ));
            }

            for b in branches {
                let ctor = &data.constructors[b.ctor_idx];
                if b.field_vars.len() != ctor.fields.len() {
                    return Err(format!(
                        "constructor '{}' expects {} field vars, got {}",
                        ctor.name,
                        ctor.fields.len(),
                        b.field_vars.len()
                    ));
                }
                let mut kg = KernelGraph::new();
                let mut env = k_init_skolems(&mut kg, &thm.params);
                let mut field_ids = Vec::with_capacity(b.field_vars.len());
                let mut rec_skolems = Vec::new();
                for (sk, (_, fty)) in b.field_vars.iter().zip(&ctor.fields) {
                    let sid = kg.fresh_field(sk)?;
                    field_ids.push(sid);
                    if program.data_idx_of(*fty).is_some_and(|(d, _)| d == *data_idx) {
                        rec_skolems.push((sk.clone(), sid));
                    }
                }
                let ctor_id = kg.add(KNode::Ctor(*data_idx, b.ctor_idx, field_ids));
                env.insert(var.clone(), ctor_id);

                let mut assumptions = Vec::new();
                k_lower_preconds(&mut kg, &thm.preconds, &env, program, &mut assumptions);

                let mut ih_eqs = Vec::new();
                if *with_ih && thm.preconds.is_empty() {
                    if thm.op == GoalOp::Eq {
                        for (sk, _) in &rec_skolems {
                            ih_eqs.push(IhEq {
                                lhs: k_subst_var(&thm.lhs, var, &Expr::Var(sk.clone())),
                                rhs: k_subst_var(&thm.rhs, var, &Expr::Var(sk.clone())),
                            });
                        }
                    } else {
                        for (_, sk_id) in &rec_skolems {
                            let mut ih_env = env.clone();
                            ih_env.insert(var.clone(), *sk_id);
                            if let (Some(il), Some(ir)) = (
                                kg.add_expr(&thm.lhs, &ih_env, program),
                                kg.add_expr(&thm.rhs, &ih_env, program),
                            ) {
                                assumptions.push((il, thm.op, ir));
                            }
                        }
                    }
                }

                let lhs_id = kg
                    .add_expr(&thm.lhs, &env, program)
                    .ok_or_else(|| "could not lower LHS".to_string())?;
                let rhs_id = kg
                    .add_expr(&thm.rhs, &env, program)
                    .ok_or_else(|| "could not lower RHS".to_string())?;
                check_branch(
                    program,
                    thm_idx,
                    &mut kg,
                    &env,
                    lhs_id,
                    thm.op,
                    rhs_id,
                    &ih_eqs,
                    &assumptions,
                    &b.body,
                    verified_lemmas,
                )
                .map_err(|e| format!("in case '{}': {e}", ctor.name))?;
            }
            Ok(())
        }
        ProofTerm::Calc { steps, final_step } => {
            if thm.op != GoalOp::Eq {
                return Err("Calc proof term requires an equality goal".to_string());
            }
            if steps.is_empty() {
                return Err("Calc proof term must have at least one intermediate step".to_string());
            }
            let mut prev = &thm.lhs;
            for (i, (next_expr, bp)) in steps.iter().enumerate() {
                let mut kg = KernelGraph::new();
                let env = k_init_skolems(&mut kg, &thm.params);
                let mut assumptions = Vec::new();
                k_lower_preconds(&mut kg, &thm.preconds, &env, program, &mut assumptions);
                let lid = kg
                    .add_expr(prev, &env, program)
                    .ok_or_else(|| format!("calc link {}: could not lower LHS", i + 1))?;
                let rid = kg
                    .add_expr(next_expr, &env, program)
                    .ok_or_else(|| format!("calc link {}: could not lower RHS", i + 1))?;
                check_branch(
                    program,
                    thm_idx,
                    &mut kg,
                    &env,
                    lid,
                    GoalOp::Eq,
                    rid,
                    &[],
                    &assumptions,
                    bp,
                    verified_lemmas,
                )
                .map_err(|e| format!("calc link {}: {e}", i + 1))?;
                prev = next_expr;
            }
            let mut kg = KernelGraph::new();
            let env = k_init_skolems(&mut kg, &thm.params);
            let mut assumptions = Vec::new();
            k_lower_preconds(&mut kg, &thm.preconds, &env, program, &mut assumptions);
            let lid = kg
                .add_expr(prev, &env, program)
                .ok_or_else(|| "calc final link: could not lower LHS".to_string())?;
            let rid = kg
                .add_expr(&thm.rhs, &env, program)
                .ok_or_else(|| "calc final link: could not lower RHS".to_string())?;
            check_branch(
                program,
                thm_idx,
                &mut kg,
                &env,
                lid,
                GoalOp::Eq,
                rid,
                &[],
                &assumptions,
                final_step,
                verified_lemmas,
            )
            .map_err(|e| format!("calc final link: {e}"))
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn check_branch(
    program: &Program,
    thm_idx: usize,
    kg: &mut KernelGraph,
    env: &HashMap<String, KId>,
    lhs_id: KId,
    op: GoalOp,
    rhs_id: KId,
    ih_eqs: &[IhEq],
    assumptions: &[(KId, GoalOp, KId)],
    bp: &BranchProof,
    verified_lemmas: &HashSet<usize>,
) -> Result<(), String> {
    match bp {
        BranchProof::IfSplit {
            cond,
            then_proof,
            else_proof,
        } => {
            kg.unfold_all(program);
            let cond_id = kg
                .add_expr(cond, env, program)
                .ok_or_else(|| "IfSplit: could not lower split condition".to_string())?;
            let cond_nodes = kg.class_nodes(cond_id).to_vec();

            let mut kg_t = kg.clone();
            let t_id = kg_t.add(KNode::Bool(true));
            kg_t.union(cond_id, t_id);
            let mut t_assump = assumptions.to_vec();
            for cn in &cond_nodes {
                match *cn {
                    KNode::BinOp(BinOp::Eq, x, y) => {
                        kg_t.union(x, y);
                        t_assump.push((x, GoalOp::Eq, y));
                    }
                    KNode::BinOp(BinOp::Ne, x, y) => t_assump.push((x, GoalOp::Ne, y)),
                    KNode::BinOp(BinOp::Lt, x, y) => t_assump.push((x, GoalOp::Lt, y)),
                    KNode::BinOp(BinOp::Le, x, y) => t_assump.push((x, GoalOp::Le, y)),
                    KNode::BinOp(BinOp::Gt, x, y) => t_assump.push((x, GoalOp::Gt, y)),
                    KNode::BinOp(BinOp::Ge, x, y) => t_assump.push((x, GoalOp::Ge, y)),
                    _ => {}
                }
            }
            kg_t.rebuild();
            check_branch(
                program,
                thm_idx,
                &mut kg_t,
                env,
                lhs_id,
                op,
                rhs_id,
                ih_eqs,
                &t_assump,
                then_proof,
                verified_lemmas,
            )?;

            let mut kg_f = kg.clone();
            let f_id = kg_f.add(KNode::Bool(false));
            kg_f.union(cond_id, f_id);
            let mut f_assump = assumptions.to_vec();
            for cn in &cond_nodes {
                match *cn {
                    KNode::BinOp(BinOp::Eq, x, y) => f_assump.push((x, GoalOp::Ne, y)),
                    KNode::BinOp(BinOp::Ne, x, y) => {
                        kg_f.union(x, y);
                        f_assump.push((x, GoalOp::Eq, y));
                    }
                    KNode::BinOp(BinOp::Lt, x, y) => f_assump.push((x, GoalOp::Ge, y)),
                    KNode::BinOp(BinOp::Le, x, y) => f_assump.push((x, GoalOp::Gt, y)),
                    KNode::BinOp(BinOp::Gt, x, y) => f_assump.push((x, GoalOp::Le, y)),
                    KNode::BinOp(BinOp::Ge, x, y) => f_assump.push((x, GoalOp::Lt, y)),
                    _ => {}
                }
            }
            kg_f.rebuild();
            check_branch(
                program,
                thm_idx,
                &mut kg_f,
                env,
                lhs_id,
                op,
                rhs_id,
                ih_eqs,
                &f_assump,
                else_proof,
                verified_lemmas,
            )
        }
        BranchProof::DataSplit {
            scrutinee,
            data_idx,
            branches,
        } => {
            if *data_idx >= program.types.len() {
                return Err(format!("DataSplit: invalid data type index {data_idx}"));
            }
            let data = &program.types[*data_idx];
            let mut covered = vec![false; data.constructors.len()];
            for b in branches {
                if b.ctor_idx >= data.constructors.len() || covered[b.ctor_idx] {
                    return Err("DataSplit: invalid or duplicate constructor branch".to_string());
                }
                covered[b.ctor_idx] = true;
            }
            if covered.iter().any(|&c| !c) {
                return Err("DataSplit: incomplete constructor coverage".to_string());
            }
            kg.unfold_all(program);
            let scrut_id = kg
                .add_expr(scrutinee, env, program)
                .ok_or_else(|| "DataSplit: could not lower scrutinee".to_string())?;
            for b in branches {
                let ctor = &data.constructors[b.ctor_idx];
                if b.field_vars.len() != ctor.fields.len() {
                    return Err("DataSplit: constructor field arity mismatch".to_string());
                }
                let mut kg_b = kg.clone();
                let mut fids = Vec::with_capacity(b.field_vars.len());
                for sk in &b.field_vars {
                    fids.push(kg_b.fresh_field(sk)?);
                }
                let cid = kg_b.add(KNode::Ctor(*data_idx, b.ctor_idx, fids));
                kg_b.union(scrut_id, cid);
                kg_b.rebuild();
                check_branch(
                    program,
                    thm_idx,
                    &mut kg_b,
                    env,
                    lhs_id,
                    op,
                    rhs_id,
                    ih_eqs,
                    assumptions,
                    &b.body,
                    verified_lemmas,
                )?;
            }
            Ok(())
        }
        BranchProof::Leaf { rewrites } => {
            // 1. Independently validate EVERY GroundRewrite syntactically!
            for rew in rewrites {
                let (pat_lhs, pat_rhs) = match rew.source {
                    RewriteSource::Lemma(idx) => {
                        if idx >= thm_idx || !verified_lemmas.contains(&idx) {
                            return Err(format!(
                                "cited unverified or circular lemma index {idx} (current theorem index {thm_idx})"
                            ));
                        }
                        let lemma = &program.theorems[idx];
                        if lemma.op != GoalOp::Eq
                            || !lemma.preconds.is_empty()
                            || !lemma.existentials.is_empty()
                        {
                            return Err(format!(
                                "lemma '{}' is not an unconditional equality",
                                lemma.name
                            ));
                        }
                        (&lemma.lhs, &lemma.rhs)
                    }
                    RewriteSource::IH(ih_idx) => {
                        let Some(ih) = ih_eqs.get(ih_idx) else {
                            return Err(format!(
                                "cited out-of-scope inductive hypothesis ih#{ih_idx}"
                            ));
                        };
                        (&ih.lhs, &ih.rhs)
                    }
                };
                let sub_map: HashMap<String, Expr> = rew.subst.iter().cloned().collect();
                // Field names stand for fixed children of this case. Only
                // quantified inputs may be replaced by a rewrite.
                let params = match rew.source {
                    RewriteSource::Lemma(i) => &program.theorems[i].params,
                    RewriteSource::IH(_) => &program.theorems[thm_idx].params,
                };
                if sub_map.len() != rew.subst.len()
                    || sub_map.keys().any(|key| !params.iter().any(|(name, _)| name == key))
                {
                    return Err("invalid rewrite substitution for a fixed or repeated name".into());
                }
                let exp_l = k_subst_map(pat_lhs, &sub_map);
                let exp_r = k_subst_map(pat_rhs, &sub_map);
                let (want_l, want_r) = if rew.reversed {
                    (exp_r, exp_l)
                } else {
                    (exp_l, exp_r)
                };
                if rew.inst_lhs != want_l || rew.inst_rhs != want_r {
                    return Err("forged rewrite instance: instantiated terms do not match source equation".to_string());
                }
                // Union the verified ground equality into the kernel's ground congruence table!
                if let (Some(lid), Some(rid)) = (
                    kg.add_expr(&rew.inst_lhs, env, program),
                    kg.add_expr(&rew.inst_rhs, env, program),
                ) {
                    kg.union(lid, rid);
                }
            }
            kg.rebuild();
            // All rewrites have been checked. Once the two terms share a
            // class, expanding other recursive calls cannot change equality.
            let passes = if op == GoalOp::Eq && env.is_empty() {
                CLOSED_EQUALITY_PASSES
            } else {
                KERNEL_MAX_UNFOLD_PASSES
            };
            kg.unfold_until(program, passes, |g| {
                op == GoalOp::Eq && g.find_immut(lhs_id) == g.find_immut(rhs_id)
            });
            if kg.proves_goal(lhs_id, op, rhs_id, assumptions) {
                Ok(())
            } else {
                Err("leaf goal could not be verified from declared ground rewrites and definitional reduction".to_string())
            }
        }
    }
}

// ============================================================================
// STANDALONE GROUND CONGRUENCE + DEFINITIONAL NORMALIZER + RING + QF_LIA
// (Zero E-matching, zero rewrite search, zero dependency on egraph.rs/ring.rs)
// ============================================================================

type KId = usize;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum KNode {
    Int(i64),
    Bool(bool),
    Var(String),
    Ctor(usize, usize, Vec<KId>),
    Call(usize, Vec<KId>),
    FuncRef(usize),
    Closure(usize),
    Apply(KId, Vec<KId>),
    BinOp(BinOp, KId, KId),
    UnOp(UnOp, KId),
    If(KId, KId, KId),
}

#[derive(Clone)]
struct KernelGraph {
    parent: Vec<KId>,
    classes: Vec<Vec<KNode>>,
    hashcons: HashMap<KNode, KId>,
    closures: Vec<(Vec<String>, Expr, HashMap<String, KId>)>,
    total_nodes: usize,
}

impl KernelGraph {
    fn new() -> Self {
        Self {
            parent: Vec::new(),
            classes: Vec::new(),
            hashcons: HashMap::new(),
            closures: Vec::new(),
            total_nodes: 0,
        }
    }

    fn fresh_field(&mut self, name: &str) -> Result<KId, String> {
        let node = KNode::Var(name.to_string());
        if !name.starts_with('$') || name.starts_with("$p_") || self.hashcons.contains_key(&node) {
            return Err(format!("constructor field '{name}' must have a fresh name"));
        }
        Ok(self.add(node))
    }

    fn find(&mut self, id: KId) -> KId {
        let mut r = id;
        while self.parent[r] != r {
            r = self.parent[r];
        }
        let mut cur = id;
        while self.parent[cur] != r {
            let nxt = self.parent[cur];
            self.parent[cur] = r;
            cur = nxt;
        }
        r
    }

    fn find_immut(&self, mut id: KId) -> KId {
        while self.parent[id] != id {
            id = self.parent[id];
        }
        id
    }

    fn canon(&mut self, node: KNode) -> KNode {
        match node {
            KNode::Int(n) => KNode::Int(n),
            KNode::Bool(b) => KNode::Bool(b),
            KNode::Var(v) => KNode::Var(v),
            KNode::FuncRef(f) => KNode::FuncRef(f),
            KNode::Closure(c) => KNode::Closure(c),
            KNode::Ctor(d, c, args) => KNode::Ctor(d, c, args.into_iter().map(|a| self.find(a)).collect()),
            KNode::Call(f, args) => KNode::Call(f, args.into_iter().map(|a| self.find(a)).collect()),
            KNode::Apply(c, args) => {
                let nc = self.find(c);
                KNode::Apply(nc, args.into_iter().map(|a| self.find(a)).collect())
            }
            KNode::BinOp(op, a, b) => KNode::BinOp(op, self.find(a), self.find(b)),
            KNode::UnOp(op, a) => KNode::UnOp(op, self.find(a)),
            KNode::If(c, t, e) => KNode::If(self.find(c), self.find(t), self.find(e)),
        }
    }

    fn add(&mut self, node: KNode) -> KId {
        let c = self.canon(node);
        if let Some(&id) = self.hashcons.get(&c) {
            return self.find(id);
        }
        let id = self.parent.len();
        self.parent.push(id);
        self.classes.push(vec![c.clone()]);
        self.hashcons.insert(c, id);
        self.total_nodes += 1;
        id
    }

    fn union(&mut self, a: KId, b: KId) -> bool {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra == rb {
            return false;
        }
        self.parent[rb] = ra;
        let moved = std::mem::take(&mut self.classes[rb]);
        for n in moved {
            if !self.classes[ra].contains(&n) {
                self.classes[ra].push(n);
            }
        }
        true
    }

    fn rebuild(&mut self) {
        loop {
            let mut merges = Vec::new();
            let mut new_hc: HashMap<KNode, KId> = HashMap::with_capacity(self.total_nodes);
            for cid in 0..self.parent.len() {
                if self.find_immut(cid) != cid {
                    continue;
                }
                let nodes = std::mem::take(&mut self.classes[cid]);
                let mut dedup = Vec::with_capacity(nodes.len());
                for n in nodes {
                    let cn = self.canon(n);
                    if let Some(&prev) = new_hc.get(&cn) {
                        let rp = self.find(prev);
                        let rc = self.find(cid);
                        if rp != rc {
                            merges.push((rp, rc));
                        }
                    } else {
                        new_hc.insert(cn.clone(), cid);
                    }
                    if !dedup.contains(&cn) {
                        dedup.push(cn);
                    }
                }
                self.classes[cid] = dedup;
            }
            self.hashcons = new_hc;
            let mut changed = false;
            for (a, b) in merges {
                if self.union(a, b) {
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }

    fn class_nodes(&self, id: KId) -> &[KNode] {
        &self.classes[self.find_immut(id)]
    }

    fn class_ids(&self) -> Vec<KId> {
        (0..self.parent.len())
            .filter(|&i| self.parent[i] == i && !self.classes[i].is_empty())
            .collect()
    }

    fn add_expr(
        &mut self,
        expr: &Expr,
        env: &HashMap<String, KId>,
        program: &Program,
    ) -> Option<KId> {
        match expr {
            Expr::Int(n) => Some(self.add(KNode::Int(*n))),
            Expr::Bool(b) => Some(self.add(KNode::Bool(*b))),
            Expr::Var(v) => Some(match env.get(v) {
                Some(&id) => self.find(id),
                None => self.add(KNode::Var(v.clone())),
            }),
            Expr::Ctor {
                data_idx,
                ctor_idx,
                args,
                ..
            } => {
                let mut ids = Vec::with_capacity(args.len());
                for a in args {
                    ids.push(self.add_expr(a, env, program)?);
                }
                Some(self.add(KNode::Ctor(*data_idx, *ctor_idx, ids)))
            }
            Expr::Call { func_idx, args, .. } => {
                let mut ids = Vec::with_capacity(args.len());
                for a in args {
                    ids.push(self.add_expr(a, env, program)?);
                }
                Some(self.add(KNode::Call(*func_idx, ids)))
            }
            Expr::FuncRef(f) => Some(self.add(KNode::FuncRef(*f))),
            Expr::Lambda { params, body, .. } => {
                let pnames: Vec<String> = params.iter().map(|(n, _)| n.clone()).collect();
                let mut skolem_map = HashMap::new();
                let mut cap_env = HashMap::new();
                for (k, &v) in env {
                    if !pnames.contains(k) {
                        let rv = self.find(v);
                        if let Some(sk) = self.class_nodes(rv).iter().find_map(|n| match n {
                            KNode::Var(name) => Some(name.clone()),
                            _ => None,
                        }) {
                            skolem_map.insert(k.clone(), Expr::Var(sk));
                        } else {
                            cap_env.insert(k.clone(), rv);
                        }
                    }
                }
                let canon_body = k_subst_map(body, &skolem_map);
                let cl_idx = if let Some(existing) = self
                    .closures
                    .iter()
                    .position(|(ps, b, ce)| ps == &pnames && b == &canon_body && ce == &cap_env)
                {
                    existing
                } else {
                    let idx = self.closures.len();
                    self.closures.push((pnames, canon_body, cap_env));
                    idx
                };
                Some(self.add(KNode::Closure(cl_idx)))
            }
            Expr::Apply { callee, args } => {
                let c = self.add_expr(callee, env, program)?;
                let mut ids = Vec::with_capacity(args.len());
                for a in args {
                    ids.push(self.add_expr(a, env, program)?);
                }
                Some(self.add(KNode::Apply(c, ids)))
            }
            Expr::BinOp(op, a, b) => {
                let la = self.add_expr(a, env, program)?;
                let rb = self.add_expr(b, env, program)?;
                Some(self.add(KNode::BinOp(*op, la, rb)))
            }
            Expr::UnOp(op, a) => {
                let la = self.add_expr(a, env, program)?;
                Some(self.add(KNode::UnOp(*op, la)))
            }
            Expr::If {
                cond,
                then_br,
                else_br,
            } => {
                let c = self.add_expr(cond, env, program)?;
                let t = self.add_expr(then_br, env, program)?;
                let e = self.add_expr(else_br, env, program)?;
                Some(self.add(KNode::If(c, t, e)))
            }
            Expr::Let { name, value, body, .. } => {
                let vid = self.add_expr(value, env, program)?;
                let mut inner = env.clone();
                inner.insert(name.clone(), vid);
                self.add_expr(body, &inner, program)
            }
            Expr::ParLet {
                name1,
                val1,
                name2,
                val2,
                body,
                ..
            } => {
                let v1 = self.add_expr(val1, env, program)?;
                let v2 = self.add_expr(val2, env, program)?;
                let mut inner = env.clone();
                inner.insert(name1.clone(), v1);
                inner.insert(name2.clone(), v2);
                self.add_expr(body, &inner, program)
            }
            Expr::Print { .. } => None,
            Expr::Match {
                scrutinee,
                data_idx,
                arms,
                ..
            } => {
                let sid = self.add_expr(scrutinee, env, program)?;
                let nodes = self.class_nodes(sid).to_vec();
                for n in nodes {
                    if let KNode::Ctor(d, c, fids) = n {
                        if d == *data_idx {
                            for arm in arms {
                                match &arm.pattern {
                                    Pattern::Ctor {
                                        data_idx: pd,
                                        ctor_idx: pc,
                                        bindings,
                                    } if *pd == d && *pc == c => {
                                        let mut inner = env.clone();
                                        for (b, &fid) in bindings.iter().zip(&fids) {
                                            if b != "_" {
                                                inner.insert(b.clone(), self.find(fid));
                                            }
                                        }
                                        return self.add_expr(&arm.body, &inner, program);
                                    }
                                    Pattern::Wildcard => {
                                        return self.add_expr(&arm.body, env, program);
                                    }
                                    _ => {}
                                }
                            }
                        }
                    }
                }
                None
            }
            Expr::Fork { .. } => None,
        }
    }

    fn unfold_all(&mut self, program: &Program) {
        self.unfold_until(program, KERNEL_MAX_UNFOLD_PASSES, |_| false);
    }

    fn unfold_until(&mut self, program: &Program, passes: usize, done: impl Fn(&Self) -> bool) {
        for _ in 0..passes {
            if done(self) || self.total_nodes >= KERNEL_MAX_NODES || !self.unfold_step(program) {
                break;
            }
        }
    }

    fn unfold_step(&mut self, program: &Program) -> bool {
        let mut unions: Vec<(KId, KId)> = Vec::new();
        for cid in self.class_ids() {
            if self.total_nodes >= KERNEL_MAX_NODES {
                break;
            }
            let nodes = self.class_nodes(cid).to_vec();
            for node in nodes {
                match node {
                    KNode::Call(fidx, args) => {
                        let func = &program.functions[fidx];
                        match &func.body {
                            FuncBody::Expr(body) => {
                                let mut fenv = HashMap::new();
                                for ((pn, _), &aid) in func.params.iter().zip(&args) {
                                    fenv.insert(pn.clone(), aid);
                                }
                                if let Some(res) = self.add_expr(body, &fenv, program) {
                                    if self.find(cid) != self.find(res) {
                                        unions.push((cid, res));
                                    }
                                }
                            }
                            FuncBody::Fold {
                                scrutinee,
                                data_idx,
                                arms,
                            } => {
                                let s_nodes = self.class_nodes(args[*scrutinee]).to_vec();
                                for sn in s_nodes {
                                    if let KNode::Ctor(d, c, fids) = sn {
                                        if d != *data_idx {
                                            continue;
                                        }
                                        let arm = &arms[c];
                                        let mut fenv = HashMap::new();
                                        for ((pn, _), &aid) in func.params.iter().zip(&args) {
                                            fenv.insert(pn.clone(), aid);
                                        }
                                        for ((b, &is_rec), &fid) in arm
                                            .bindings
                                            .iter()
                                            .zip(&arm.is_recursive_field)
                                            .zip(&fids)
                                        {
                                            if b == "_" {
                                                continue;
                                            }
                                            let bid = if is_rec {
                                                let mut rargs = args.clone();
                                                rargs[*scrutinee] = fid;
                                                self.add(KNode::Call(fidx, rargs))
                                            } else {
                                                fid
                                            };
                                            fenv.insert(b.clone(), bid);
                                        }
                                        if let Some(res) = self.add_expr(&arm.body, &fenv, program) {
                                            if self.find(cid) != self.find(res) {
                                                unions.push((cid, res));
                                            }
                                        }
                                    }
                                }
                            }
                            FuncBody::Bend { .. } => {}
                        }
                    }
                    KNode::Apply(callee, args) => {
                        for cn in self.class_nodes(callee).to_vec() {
                            match cn {
                                KNode::FuncRef(fidx) => {
                                    let call_id = self.add(KNode::Call(fidx, args.clone()));
                                    if self.find(cid) != self.find(call_id) {
                                        unions.push((cid, call_id));
                                    }
                                }
                                KNode::Closure(cl_idx) => {
                                    let (params, body, cap_env) = self.closures[cl_idx].clone();
                                    let mut call_env = cap_env;
                                    for (p, &aid) in params.iter().zip(&args) {
                                        call_env.insert(p.clone(), aid);
                                    }
                                    if let Some(res) = self.add_expr(&body, &call_env, program) {
                                        if self.find(cid) != self.find(res) {
                                            unions.push((cid, res));
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    KNode::If(c, t, e) => {
                        for cn in self.class_nodes(c).to_vec() {
                            if let KNode::Bool(b) = cn {
                                let tgt = if b { t } else { e };
                                if self.find(cid) != self.find(tgt) {
                                    unions.push((cid, tgt));
                                }
                            }
                        }
                        if self.find(t) == self.find(e) && self.find(cid) != self.find(t) {
                            unions.push((cid, t));
                        }
                    }
                    KNode::BinOp(op, a, b) => {
                        let an = self.class_nodes(a).to_vec();
                        let bn = self.class_nodes(b).to_vec();
                        for x in &an {
                            for y in &bn {
                                if let (KNode::Int(vx), KNode::Int(vy)) = (x, y) {
                                    let folded = match op {
                                        BinOp::Add => vx.checked_add(*vy).map(KNode::Int),
                                        BinOp::Sub => vx.checked_sub(*vy).map(KNode::Int),
                                        BinOp::Mul => vx.checked_mul(*vy).map(KNode::Int),
                                        BinOp::Div if *vy != 0 => vx.checked_div(*vy).map(KNode::Int),
                                        BinOp::Mod if *vy != 0 => vx.checked_rem(*vy).map(KNode::Int),
                                        BinOp::Eq => Some(KNode::Bool(vx == vy)),
                                        BinOp::Ne => Some(KNode::Bool(vx != vy)),
                                        BinOp::Lt => Some(KNode::Bool(vx < vy)),
                                        BinOp::Le => Some(KNode::Bool(vx <= vy)),
                                        BinOp::Gt => Some(KNode::Bool(vx > vy)),
                                        BinOp::Ge => Some(KNode::Bool(vx >= vy)),
                                        _ => None,
                                    };
                                    if let Some(fnod) = folded {
                                        let fid = self.add(fnod);
                                        if self.find(cid) != self.find(fid) {
                                            unions.push((cid, fid));
                                        }
                                    }
                                } else if let (KNode::Bool(vx), KNode::Bool(vy)) = (x, y) {
                                    let folded = match op {
                                        BinOp::And => Some(KNode::Bool(*vx && *vy)),
                                        BinOp::Or => Some(KNode::Bool(*vx || *vy)),
                                        BinOp::Eq => Some(KNode::Bool(vx == vy)),
                                        BinOp::Ne => Some(KNode::Bool(vx != vy)),
                                        _ => None,
                                    };
                                    if let Some(fnod) = folded {
                                        let fid = self.add(fnod);
                                        if self.find(cid) != self.find(fid) {
                                            unions.push((cid, fid));
                                        }
                                    }
                                }
                            }
                        }
                        if op.comparison(true).is_some() && self.find(a) == self.find(b) {
                            let holds = matches!(op, BinOp::Eq | BinOp::Le | BinOp::Ge);
                            let result = self.add(KNode::Bool(holds));
                            if self.find(cid) != self.find(result) {
                                unions.push((cid, result));
                            }
                        }
                        if matches!(op, BinOp::And | BinOp::Or) {
                            let ab = an.iter().find_map(|n| match n {
                                KNode::Bool(v) => Some(*v),
                                _ => None,
                            });
                            let bb = bn.iter().find_map(|n| match n {
                                KNode::Bool(v) => Some(*v),
                                _ => None,
                            });
                            let simp = match (op, ab, bb) {
                                (BinOp::And, Some(true), _) => Some(b),
                                (BinOp::And, Some(false), _) => Some(self.add(KNode::Bool(false))),
                                (BinOp::And, _, Some(true)) => Some(a),
                                (BinOp::And, _, Some(false)) => Some(self.add(KNode::Bool(false))),
                                (BinOp::Or, Some(false), _) => Some(b),
                                (BinOp::Or, Some(true), _) => Some(self.add(KNode::Bool(true))),
                                (BinOp::Or, _, Some(false)) => Some(a),
                                (BinOp::Or, _, Some(true)) => Some(self.add(KNode::Bool(true))),
                                _ => None,
                            };
                            if let Some(tgt) = simp {
                                if self.find(cid) != self.find(tgt) {
                                    unions.push((cid, tgt));
                                }
                            }
                        }
                        // Constant-factor distributivity
                        if op == BinOp::Mul && self.total_nodes < 2_500 {
                            if an.iter().any(|n| matches!(n, KNode::Int(_))) {
                                for y in &bn {
                                    if let KNode::BinOp(iop @ (BinOp::Add | BinOp::Sub), p, q) = *y {
                                        let lp = self.add(KNode::BinOp(BinOp::Mul, a, p));
                                        let lq = self.add(KNode::BinOp(BinOp::Mul, a, q));
                                        let dist = self.add(KNode::BinOp(iop, lp, lq));
                                        if self.find(cid) != self.find(dist) {
                                            unions.push((cid, dist));
                                        }
                                    }
                                }
                            } else if bn.iter().any(|n| matches!(n, KNode::Int(_))) {
                                for x in &an {
                                    if let KNode::BinOp(iop @ (BinOp::Add | BinOp::Sub), p, q) = *x {
                                        let lp = self.add(KNode::BinOp(BinOp::Mul, p, b));
                                        let lq = self.add(KNode::BinOp(BinOp::Mul, q, b));
                                        let dist = self.add(KNode::BinOp(iop, lp, lq));
                                        if self.find(cid) != self.find(dist) {
                                            unions.push((cid, dist));
                                        }
                                    }
                                }
                            }
                        }
                    }
                    KNode::UnOp(op, a) => {
                        for x in self.class_nodes(a).to_vec() {
                            match (op, x) {
                                (UnOp::Neg, KNode::Int(v)) => {
                                    if let Some(nv) = v.checked_neg() {
                                        let nid = self.add(KNode::Int(nv));
                                        if self.find(cid) != self.find(nid) {
                                            unions.push((cid, nid));
                                        }
                                    }
                                }
                                (UnOp::Not, KNode::Bool(v)) => {
                                    let nid = self.add(KNode::Bool(!v));
                                    if self.find(cid) != self.find(nid) {
                                        unions.push((cid, nid));
                                    }
                                }
                                (UnOp::Not, KNode::UnOp(UnOp::Not, inner)) => {
                                    if self.find(cid) != self.find(inner) {
                                        unions.push((cid, inner));
                                    }
                                }
                                (UnOp::Neg, KNode::UnOp(UnOp::Neg, inner)) => {
                                    if self.find(cid) != self.find(inner) {
                                        unions.push((cid, inner));
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        let mut changed = false;
        for (a, b) in unions {
            if self.union(a, b) {
                changed = true;
            }
        }
        if changed {
            self.rebuild();
        }
        changed
    }

    fn proves_goal(
        &self,
        a: KId,
        op: GoalOp,
        b: KId,
        assumptions: &[(KId, GoalOp, KId)],
    ) -> bool {
        let ra = self.find_immut(a);
        let rb = self.find_immut(b);
        if op == GoalOp::Eq {
            let mut visited = HashSet::new();
            return self.proves_eq_recursive(ra, rb, assumptions, &mut visited);
        }
        if op == GoalOp::Ne {
            for na in self.class_nodes(ra) {
                for nb in self.class_nodes(rb) {
                    if let (KNode::Bool(x), KNode::Bool(y)) = (na, nb) {
                        if x != y {
                            return true;
                        }
                    }
                    if let (KNode::Ctor(d1, c1, _), KNode::Ctor(d2, c2, _)) = (na, nb) {
                        if d1 == d2 && c1 != c2 {
                            return true;
                        }
                    }
                }
            }
        }
        self.lia_proves(ra, op, rb, assumptions)
    }

    fn proves_eq_recursive(
        &self,
        a: KId,
        b: KId,
        assumptions: &[(KId, GoalOp, KId)],
        visited: &mut HashSet<(KId, KId)>,
    ) -> bool {
        let ra = self.find_immut(a);
        let rb = self.find_immut(b);
        if ra == rb {
            return true;
        }
        let pair = if ra <= rb { (ra, rb) } else { (rb, ra) };
        if !visited.insert(pair) {
            return false;
        }
        if self.ring_equal(ra, rb) || self.lia_proves(ra, GoalOp::Eq, rb, assumptions) {
            return true;
        }
        // Structural congruence on identical constructors/calls/ops
        for na in self.class_nodes(ra) {
            for nb in self.class_nodes(rb) {
                match (na, nb) {
                    (KNode::Ctor(d1, c1, xs), KNode::Ctor(d2, c2, ys))
                        if d1 == d2 && c1 == c2 && xs.len() == ys.len() =>
                    {
                        if xs
                            .iter()
                            .zip(ys)
                            .all(|(&x, &y)| self.proves_eq_recursive(x, y, assumptions, visited))
                        {
                            return true;
                        }
                    }
                    (KNode::Call(f1, xs), KNode::Call(f2, ys))
                        if f1 == f2 && xs.len() == ys.len() =>
                    {
                        if xs
                            .iter()
                            .zip(ys)
                            .all(|(&x, &y)| self.proves_eq_recursive(x, y, assumptions, visited))
                        {
                            return true;
                        }
                    }
                    (KNode::BinOp(o1, x1, y1), KNode::BinOp(o2, x2, y2)) if o1 == o2 => {
                        if self.proves_eq_recursive(*x1, *x2, assumptions, visited)
                            && self.proves_eq_recursive(*y1, *y2, assumptions, visited)
                        {
                            return true;
                        }
                    }
                    (KNode::UnOp(o1, x1), KNode::UnOp(o2, x2)) if o1 == o2 => {
                        if self.proves_eq_recursive(*x1, *x2, assumptions, visited) {
                            return true;
                        }
                    }
                    _ => {}
                }
            }
        }
        false
    }

    /// Standalone multivariate polynomial ring equality over canonical KIds.
    fn ring_equal(&self, a: KId, b: KId) -> bool {
        let mut va = HashSet::new();
        let pa = self.extract_polys(a, &mut va, 12);
        let mut vb = HashSet::new();
        let pb = self.extract_polys(b, &mut vb, 12);
        for x in &pa {
            for y in &pb {
                if kpoly_sub(x, y).is_empty() {
                    return true;
                }
            }
        }
        false
    }

    fn extract_polys(
        &self,
        cid: KId,
        vis: &mut HashSet<KId>,
        depth: usize,
    ) -> Vec<BTreeMap<Vec<KId>, BigInt>> {
        let root = self.find_immut(cid);
        if depth == 0 || !vis.insert(root) {
            return vec![kpoly_var(root)];
        }
        for n in self.class_nodes(root) {
            if let KNode::Int(k) = n {
                vis.remove(&root);
                return vec![kpoly_const(*k)];
            }
        }
        let mut out = Vec::new();
        let mut has_opaque = false;
        for n in self.class_nodes(root) {
            if out.len() >= 32 {
                break;
            }
            let mut per = 0usize;
            match n {
                KNode::UnOp(UnOp::Neg, x) => {
                    for px in self.extract_polys(*x, vis, depth - 1) {
                        let neg: BTreeMap<_, _> = px.iter().map(|(m, c)| (m.clone(), -c)).collect();
                        if !out.contains(&neg) {
                            out.push(neg);
                        }
                        per += 1;
                        if per >= 8 || out.len() >= 32 {
                            break;
                        }
                    }
                }
                KNode::BinOp(op @ (BinOp::Add | BinOp::Sub | BinOp::Mul), x, y) => {
                    let pxs = self.extract_polys(*x, vis, depth - 1);
                    let pys = self.extract_polys(*y, vis, depth - 1);
                    for px in &pxs {
                        for py in &pys {
                            let c = match op {
                                BinOp::Add => kpoly_add(px, py),
                                BinOp::Sub => kpoly_sub(px, py),
                                BinOp::Mul => {
                                    if px.len() * py.len() > 256 {
                                        continue;
                                    }
                                    kpoly_mul(px, py)
                                }
                                _ => unreachable!(),
                            };
                            if !out.contains(&c) {
                                out.push(c);
                            }
                            per += 1;
                            if per >= 8 || out.len() >= 32 {
                                break;
                            }
                        }
                        if per >= 8 || out.len() >= 32 {
                            break;
                        }
                    }
                }
                _ => has_opaque = true,
            }
        }
        if out.is_empty() || has_opaque {
            let v = kpoly_var(root);
            if !out.contains(&v) {
                out.push(v);
            }
        }
        vis.remove(&root);
        out
    }

    /// Standalone QF_LIA check over ground canonical KIds.
    fn lia_proves(
        &self,
        ra: KId,
        op: GoalOp,
        rb: KId,
        assumptions: &[(KId, GoalOp, KId)],
    ) -> bool {
        let ids = self.class_ids();
        let mut var_of: HashMap<KId, usize> = HashMap::new();
        for (i, &cid) in ids.iter().enumerate() {
            var_of.insert(cid, i);
        }
        let (Some(&va), Some(&vb)) = (var_of.get(&ra), var_of.get(&rb)) else {
            return false;
        };
        let mut const_of: HashMap<KId, i64> = HashMap::new();
        for &cid in &ids {
            for n in self.class_nodes(cid) {
                if let KNode::Int(k) = *n {
                    const_of.insert(cid, k);
                    break;
                }
            }
        }
        let mut predicates = Predicates::new(ids.len(), k_rel_formula);
        let variable = |id| var_of[&self.find_immut(id)];
        let mut constraints = Vec::new();
        for &cid in &ids {
            // A guard may become a comparison only after a callback unfolds.
            let nodes = self.class_nodes(cid);
            let result = nodes.iter().find_map(|node| match node {
                KNode::Bool(b) => Some(*b),
                _ => None,
            });
            let vc = var_of[&cid];
            for n in nodes {
                match n {
                    KNode::Int(k) => constraints.push(k_eq_terms(vec![(vc, 1)], *k)),
                    KNode::UnOp(UnOp::Neg, x) => {
                        let vx = var_of[&self.find_immut(*x)];
                        constraints.push(k_eq_terms(vec![(vc, 1), (vx, 1)], 0));
                    }
                    KNode::BinOp(BinOp::Add, x, y) => {
                        let vx = var_of[&self.find_immut(*x)];
                        let vy = var_of[&self.find_immut(*y)];
                        constraints.push(k_eq_terms(vec![(vc, 1), (vx, -1), (vy, -1)], 0));
                    }
                    KNode::BinOp(BinOp::Sub, x, y) => {
                        let vx = var_of[&self.find_immut(*x)];
                        let vy = var_of[&self.find_immut(*y)];
                        constraints.push(k_eq_terms(vec![(vc, 1), (vx, -1), (vy, 1)], 0));
                    }
                    KNode::BinOp(BinOp::Mul, x, y) => {
                        let rx = self.find_immut(*x);
                        let ry = self.find_immut(*y);
                        if let Some(&k) = const_of.get(&rx) {
                            constraints.push(k_eq_terms(vec![(vc, 1), (var_of[&ry], -k)], 0));
                        } else if let Some(&k) = const_of.get(&ry) {
                            constraints.push(k_eq_terms(vec![(vc, 1), (var_of[&rx], -k)], 0));
                        }
                    }
                    KNode::Bool(b) if result != Some(*b) => return true, // Unreachable branch.
                    KNode::Bool(b) => predicates.define(vc, Predicate::Literal(*b), result),
                    KNode::UnOp(UnOp::Not, x) => {
                        predicates.define(vc, Predicate::Not(variable(*x)), result);
                    }
                    KNode::BinOp(op, x, y) => {
                        predicates.binary(vc, *op, variable(*x), variable(*y), result);
                    }
                    _ => {}
                }
            }
        }
        for &(al, aop, ar) in assumptions {
            if let (Some(&vl), Some(&vr)) = (
                var_of.get(&self.find_immut(al)),
                var_of.get(&self.find_immut(ar)),
            ) {
                constraints.push(k_rel_formula(vl, aop, vr));
            }
        }
        predicates.add_premises(&mut constraints);
        let violation = predicates.violation(va, op, vb);
        constraints.push(violation.unwrap_or_else(|| Formula::not(k_rel_formula(va, op, vb))));
        matches!(solve(ids.len(), &Formula::and(constraints), 2_000), SolveResult::Unsat)
    }
}

fn kpoly_const(k: i64) -> BTreeMap<Vec<KId>, BigInt> {
    let mut m = BTreeMap::new();
    if k != 0 {
        m.insert(Vec::new(), BigInt::from_i64(k));
    }
    m
}

fn kpoly_var(id: KId) -> BTreeMap<Vec<KId>, BigInt> {
    let mut m = BTreeMap::new();
    m.insert(vec![id], BigInt::one());
    m
}

fn kpoly_add(
    a: &BTreeMap<Vec<KId>, BigInt>,
    b: &BTreeMap<Vec<KId>, BigInt>,
) -> BTreeMap<Vec<KId>, BigInt> {
    let mut out = a.clone();
    for (m, c) in b {
        let next = match out.get(m) {
            Some(prev) => prev + c,
            None => c.clone(),
        };
        if next.is_zero() {
            out.remove(m);
        } else {
            out.insert(m.clone(), next);
        }
    }
    out
}

fn kpoly_sub(
    a: &BTreeMap<Vec<KId>, BigInt>,
    b: &BTreeMap<Vec<KId>, BigInt>,
) -> BTreeMap<Vec<KId>, BigInt> {
    let neg: BTreeMap<_, _> = b.iter().map(|(m, c)| (m.clone(), -c)).collect();
    kpoly_add(a, &neg)
}

fn kpoly_mul(
    a: &BTreeMap<Vec<KId>, BigInt>,
    b: &BTreeMap<Vec<KId>, BigInt>,
) -> BTreeMap<Vec<KId>, BigInt> {
    let mut out: BTreeMap<Vec<KId>, BigInt> = BTreeMap::new();
    for (m1, c1) in a {
        for (m2, c2) in b {
            let mut m = Vec::with_capacity(m1.len() + m2.len());
            m.extend_from_slice(m1);
            m.extend_from_slice(m2);
            m.sort_unstable();
            let p = c1 * c2;
            let next = match out.get(&m) {
                Some(prev) => prev + &p,
                None => p,
            };
            if next.is_zero() {
                out.remove(&m);
            } else {
                out.insert(m, next);
            }
        }
    }
    out
}

fn k_eq_terms(terms: Vec<(usize, i64)>, rhs: i64) -> Formula {
    let pos = terms.iter().map(|&(v, c)| (v, BigInt::from_i64(c))).collect();
    let neg = terms.iter().map(|&(v, c)| (v, BigInt::from_i64(-c))).collect();
    Formula::and(vec![
        Formula::atom(LinLe::from_terms(pos, BigInt::from_i64(rhs))),
        Formula::atom(LinLe::from_terms(neg, BigInt::from_i64(-rhs))),
    ])
}

fn k_rel_formula(va: usize, op: GoalOp, vb: usize) -> Formula {
    match op {
        GoalOp::Eq => k_eq_terms(vec![(va, 1), (vb, -1)], 0),
        GoalOp::Ne => Formula::or(vec![
            Formula::atom(LinLe::from_terms(
                vec![(va, BigInt::one()), (vb, BigInt::from_i64(-1))],
                BigInt::from_i64(-1),
            )),
            Formula::atom(LinLe::from_terms(
                vec![(vb, BigInt::one()), (va, BigInt::from_i64(-1))],
                BigInt::from_i64(-1),
            )),
        ]),
        GoalOp::Lt => Formula::atom(LinLe::from_terms(
            vec![(va, BigInt::one()), (vb, BigInt::from_i64(-1))],
            BigInt::from_i64(-1),
        )),
        GoalOp::Le => Formula::atom(LinLe::from_terms(
            vec![(va, BigInt::one()), (vb, BigInt::from_i64(-1))],
            BigInt::zero(),
        )),
        GoalOp::Gt => Formula::atom(LinLe::from_terms(
            vec![(vb, BigInt::one()), (va, BigInt::from_i64(-1))],
            BigInt::from_i64(-1),
        )),
        GoalOp::Ge => Formula::atom(LinLe::from_terms(
            vec![(vb, BigInt::one()), (va, BigInt::from_i64(-1))],
            BigInt::zero(),
        )),
    }
}

fn k_init_skolems(kg: &mut KernelGraph, params: &[(String, Type)]) -> HashMap<String, KId> {
    let mut env = HashMap::new();
    for (pname, _) in params {
        let id = kg.add(KNode::Var(format!("$p_{pname}")));
        env.insert(pname.clone(), id);
    }
    env
}

fn k_lower_preconds(
    kg: &mut KernelGraph,
    preconds: &[Expr],
    env: &HashMap<String, KId>,
    program: &Program,
    out: &mut Vec<(KId, GoalOp, KId)>,
) {
    for p in preconds {
        k_lower_single_precond(kg, p, env, program, out);
    }
}

fn k_lower_single_precond(
    kg: &mut KernelGraph,
    expr: &Expr,
    env: &HashMap<String, KId>,
    program: &Program,
    out: &mut Vec<(KId, GoalOp, KId)>,
) {
    match expr {
        Expr::BinOp(BinOp::And, a, b) => {
            k_lower_single_precond(kg, a, env, program, out);
            k_lower_single_precond(kg, b, env, program, out);
        }
        // A disjunction or negated conjunction holds as a whole.
        Expr::BinOp(BinOp::Or, ..) | Expr::UnOp(UnOp::Not, _) => {
            if let Some(predicate) = kg.add_expr(expr, env, program) {
                let truth = kg.add(KNode::Bool(true));
                kg.union(predicate, truth);
                kg.rebuild();
            }
        }
        Expr::BinOp(op, a, b) => {
            if let Some(gop) = op.comparison(true) {
                if let (Some(la), Some(rb)) = (kg.add_expr(a, env, program), kg.add_expr(b, env, program))
                {
                    if gop == GoalOp::Eq {
                        kg.union(la, rb);
                        kg.rebuild();
                    }
                    out.push((la, gop, rb));
                }
            }
        }
        _ => {}
    }
}

fn k_subst_var(expr: &Expr, target: &str, replacement: &Expr) -> Expr {
    let mut map = HashMap::new();
    map.insert(target.to_string(), replacement.clone());
    k_subst_map(expr, &map)
}

fn k_subst_map(expr: &Expr, map: &HashMap<String, Expr>) -> Expr {
    match expr {
        Expr::Int(n) => Expr::Int(*n),
        Expr::Bool(b) => Expr::Bool(*b),
        Expr::Var(v) => map.get(v).cloned().unwrap_or_else(|| Expr::Var(v.clone())),
        Expr::Ctor {
            data_idx,
            ctor_idx,
            type_args,
            args,
        } => Expr::Ctor {
            data_idx: *data_idx,
            ctor_idx: *ctor_idx,
            type_args: type_args.clone(),
            args: args.iter().map(|a| k_subst_map(a, map)).collect(),
        },
        Expr::Call { func_idx, type_args, args } => Expr::Call {
            func_idx: *func_idx,
            type_args: type_args.clone(),
            args: args.iter().map(|a| k_subst_map(a, map)).collect(),
        },
        Expr::FuncRef(f) => Expr::FuncRef(*f),
        Expr::Lambda {
            single_use,
            params,
            ret_ty,
            body,
        } => {
            let mut inner = map.clone();
            for (p, _) in params {
                inner.remove(p);
            }
            Expr::Lambda {
                single_use: *single_use,
                params: params.clone(),
                ret_ty: *ret_ty,
                body: Box::new(k_subst_map(body, &inner)),
            }
        }
        Expr::Apply { callee, args } => Expr::Apply {
            callee: Box::new(k_subst_map(callee, map)),
            args: args.iter().map(|a| k_subst_map(a, map)).collect(),
        },
        Expr::Fork { args } => Expr::Fork {
            args: args.iter().map(|a| k_subst_map(a, map)).collect(),
        },
        Expr::BinOp(op, a, b) => Expr::BinOp(
            *op,
            Box::new(k_subst_map(a, map)),
            Box::new(k_subst_map(b, map)),
        ),
        Expr::UnOp(op, a) => Expr::UnOp(*op, Box::new(k_subst_map(a, map))),
        Expr::If {
            cond,
            then_br,
            else_br,
        } => Expr::If {
            cond: Box::new(k_subst_map(cond, map)),
            then_br: Box::new(k_subst_map(then_br, map)),
            else_br: Box::new(k_subst_map(else_br, map)),
        },
        Expr::Let { ty, name, value, body } => {
            let mut inner = map.clone();
            inner.remove(name);
            Expr::Let {
                ty: *ty,
                name: name.clone(),
                value: Box::new(k_subst_map(value, map)),
                body: Box::new(k_subst_map(body, &inner)),
            }
        }
        Expr::ParLet {
            types,
            name1,
            val1,
            name2,
            val2,
            body,
        } => {
            let mut inner = map.clone();
            inner.remove(name1);
            inner.remove(name2);
            Expr::ParLet {
                types: *types,
                name1: name1.clone(),
                val1: Box::new(k_subst_map(val1, map)),
                name2: name2.clone(),
                val2: Box::new(k_subst_map(val2, map)),
                body: Box::new(k_subst_map(body, &inner)),
            }
        }
        Expr::Print { msg, value, body } => Expr::Print {
            msg: msg.clone(),
            value: value.as_ref().map(|v| Box::new(k_subst_map(v, map))),
            body: Box::new(k_subst_map(body, map)),
        },
        Expr::Match {
            scrutinee,
            data_idx,
            scrut_type_args,
            arms,
        } => Expr::Match {
            scrutinee: Box::new(k_subst_map(scrutinee, map)),
            data_idx: *data_idx,
            scrut_type_args: scrut_type_args.clone(),
            arms: arms
                .iter()
                .map(|arm| {
                    let mut inner = map.clone();
                    if let Pattern::Ctor { bindings, .. } = &arm.pattern {
                        for b in bindings {
                            inner.remove(b);
                        }
                    }
                    MatchArm {
                        pattern: arm.pattern.clone(),
                        body: k_subst_map(&arm.body, &inner),
                    }
                })
                .collect(),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lean::{parser, prover};

    #[test]
    fn descent_cannot_be_reused_with_a_different_guard_or_function() {
        let source = include_str!("../../examples/impossible/fermat_frontier.bean");
        let program = parser::parse_program(source).unwrap();
        let terms = prover::verify_program(&program).unwrap().proof_terms;
        assert!(matches!(terms[0], ProofTerm::CubicDescent(_)));
        verify_program_proofs(&program, &terms).unwrap();
        // A different signed equation is true too, but needs its own certificate.
        let changed = parser::parse_program(&source.replace("cube(a) +", "cube(a) -")).unwrap();
        let fresh = prover::verify_program(&changed).unwrap().proof_terms;
        verify_program_proofs(&changed, &fresh).unwrap();
        assert!(verify_program_proofs(&changed, &terms).is_err());
        for (from, to) in [
            ("a > 0", "a >= 0"),
            ("b > 0", "a > 0"),
            ("a > 0 and", "a > 0 or"),
            ("else true", "else false"),
            ("x * x * x", "x * x"),
            ("cube(a) +", "cube(a) *"),
            ("cube(c)", "cube(0)"),
        ] {
            let changed = parser::parse_program(&source.replace(from, to)).unwrap();
            assert!(verify_program_proofs(&changed, &terms).is_err(), "{from} -> {to}");
        }
    }

    #[test]
    fn kernel_rechecks_compound_predicates_without_sampling_inputs() {
        let direct = [ProofTerm::Direct(BranchProof::Leaf { rewrites: Vec::new() })];
        let source = "program Bounds
  fn allowed(x: Int) -> Bool
    x >= 1 and x >= 36
  law minimum
    for any x: Int
    then allowed(x) is (x >= 36)";
        let check = |text: &str| {
            let program = parser::parse_program(text).unwrap();
            verify_program_proofs(&program, &direct)
        };
        check(source).unwrap();
        for cutoff in [35, 37] {
            assert!(check(&source.replace("is (x >= 36)", &format!("is (x >= {cutoff})"))).is_err());
        }
        let opaque = "program Permissions
  fn denied(x: Int, approved: Bool) -> Bool
    not (x >= 1 and approved)
  law check
    for any x: Int
    for any approved: Bool
    then denied(x, approved) is (x < 1)";
        assert!(check(opaque).is_err());
    }

    #[test]
    fn kernel_keeps_distinct_approval_calls_separate() {
        let source = include_str!("../../examples/order_approval.bean");
        let program = parser::parse_program(source).unwrap();
        let terms = prover::verify_program(&program).unwrap().proof_terms;
        verify_program_proofs(&program, &terms).unwrap();
        for change in ["or not approved(packs)", "then approved(packs)"] {
            let changed = source.replace(change, &change.replace("(packs)", "(packs + 1)"));
            let mutant = parser::parse_program(&changed).unwrap();
            assert!(verify_program_proofs(&mutant, &terms).is_err(), "{change}");
        }
    }

    #[test]
    fn kernel_rechecks_both_sides_of_the_order_limits() {
        let source = include_str!("../../examples/order_sizes.bean");
        let program = parser::parse_program(source).unwrap();
        let proofs = prover::verify_program(&program).unwrap().proof_terms;
        verify_program_proofs(&program, &proofs).unwrap();
        for (original, changed) in [
            ("when accepted(packs)", "when not accepted(packs)"),
            ("when not rejected(packs)", "when rejected(packs)"),
            ("when packs is less than 10", "when packs is at most 10"),
            ("or packs is greater than 1000\n    then", "or packs is at least 1000\n    then"),
        ] {
            let mutant = parser::parse_program(&source.replace(original, changed)).unwrap();
            assert!(verify_program_proofs(&mutant, &proofs).is_err(), "{changed}");
        }
    }

    #[test]
    fn kernel_rechecks_the_named_guard_on_later_payments() {
        let source = include_str!("../../tests/reference/PaymentRules.bean");
        let program = parser::parse_program(source).unwrap();
        let terms = prover::verify_program(&program).unwrap().proof_terms;
        verify_program_proofs(&program, &terms).unwrap();
        let changed = parser::parse_program(&source.replace("    n > 0", "    n >= 0")).unwrap();
        assert!(verify_program_proofs(&changed, &terms).is_err());
    }

    #[test]
    fn kernel_rechecks_the_inputs_that_distinguish_functions() {
        let program = parser::parse_program(include_str!("../../examples/same_prices.bean")).unwrap();
        let mut proofs = prover::verify_program(&program).unwrap().proof_terms;
        verify_program_proofs(&program, &proofs).unwrap();
        let index = program.theorems.iter()
            .position(|law| law.name == "subtracting_the_fee_changes_the_bill").unwrap();
        let ProofTerm::Exists { body, .. } = &mut proofs[index] else { panic!() };
        let ProofTerm::Exists { witness, .. } = body.as_mut() else { panic!() };
        *witness = Expr::Int(0);
        let error = verify_program_proofs(&program, &proofs).unwrap_err();
        assert!(error.contains("witness differs"), "{error}");
    }

    #[test]
    fn inferred_predicates_need_a_valid_signature_scope_and_result() {
        let program = parser::parse_program(include_str!("../../examples/order_policies.bean")).unwrap();
        let mut proofs = prover::verify_program(&program).unwrap().proof_terms;
        verify_program_proofs(&program, &proofs).unwrap();
        for edit in ["type", "duplicate", "scope", "wrong answer"] {
            // Forge both copies so equality with the proposed strategy alone
            // cannot reject the edit.
            let mut changed = program.clone();
            let ProofStrategy::Witness { witness, .. } = &mut changed.theorems[0].proof.strategy else { panic!() };
            let Expr::Lambda { params, body, .. } = witness else { panic!() };
            match edit {
                "type" => params[0].1 = Type::Bool,
                "duplicate" => params[1].0 = params[0].0.clone(),
                "scope" => **body = Expr::Var("missing".into()),
                _ => **body = Expr::Bool(true),
            }
            let ProofTerm::Exists { witness: proposed, .. } = &mut proofs[0] else { panic!() };
            *proposed = witness.clone();
            let error = verify_program_proofs(&changed, &proofs).unwrap_err();
            let expected = if edit == "wrong answer" { "leaf goal" } else { "invalid input witness" };
            assert!(error.contains(expected), "{edit}: {error}");
        }
    }

    #[test]
    fn inferred_inputs_must_be_in_scope_and_have_the_declared_type() {
        let source = "program Generic
  law different<T>
    for any original: fn(T) -> Int
    for any item: T
    then original is not x => original(x) + 1";
        let mut program = parser::parse_program(source).unwrap();
        let proofs = prover::verify_program(&program).unwrap().proof_terms;
        verify_program_proofs(&program, &proofs).unwrap();
        // Corrupt the inferred strategy too. The arithmetic alone would
        // still prove original(x) != original(x) + 1 for an invalid x.
        for value in [Expr::Int(0), Expr::Var("missing".into()), Expr::Var("input.1".into())] {
            let strategy = &mut program.theorems[0].proof.strategy;
            let ProofStrategy::Witness { witness, .. } = strategy else { panic!() };
            *witness = value;
            let forged = prover::verify_program(&program).unwrap().proof_terms;
            let error = verify_program_proofs(&program, &forged).unwrap_err();
            assert!(error.contains("invalid input witness"), "{error}");
        }
    }

    #[test]
    fn inferred_products_need_a_constant_factor_and_an_in_scope_input() {
        let source = "program Fees
  fn regular(price: Int) -> Int
    price
  law different
    for any base: Int
    then regular is not price => price + 1";
        let mut program = parser::parse_program(source).unwrap();
        let base = Expr::Var("base".into());
        for (factor, term) in [
            (base.clone(), base),
            (Expr::Int(2), Expr::Var("missing".into())),
        ] {
            let strategy = &mut program.theorems[0].proof.strategy;
            let ProofStrategy::Witness { witness, .. } = strategy else { panic!() };
            *witness = Expr::BinOp(BinOp::Mul, factor.into(), term.into());
            let forged = prover::verify_program(&program).unwrap().proof_terms;
            let error = verify_program_proofs(&program, &forged).unwrap_err();
            assert!(error.contains("invalid input witness"), "{error}");
        }
    }

    #[test]
    fn kernel_rechecks_the_guard_on_a_saved_quote() {
        let source = include_str!("../../examples/saved_quote.bean");
        let program = parser::parse_program(source).unwrap();
        let proofs = prover::verify_program(&program).unwrap().proof_terms;
        verify_program_proofs(&program, &proofs).unwrap();
        let changed = parser::parse_program(&source.replace(
            "if quoted_amount(offer) is greater than",
            "if quoted_amount(offer) is at least",
        )).unwrap();
        assert!(verify_program_proofs(&changed, &proofs).is_err());
    }

    #[test]
    fn kernel_checks_the_witness_and_all_its_conditions() {
        let program = parser::parse_program(
            "laws Seats\n  type Positive = Int where it > 0\n  law first\n    there is n: Positive where n == n\n    witness 1",
        ).unwrap();
        let mut terms = prover::verify_program(&program).unwrap().proof_terms;
        verify_program_proofs(&program, &terms).unwrap();
        let ProofTerm::Exists { requirements, .. } = &mut terms[0] else { panic!() };
        let check = requirements.pop().unwrap();
        assert!(verify_program_proofs(&program, &terms).unwrap_err().contains("witness conditions"));
        let ProofTerm::Exists { requirements, witness, .. } = &mut terms[0] else { panic!() };
        requirements.push(check);
        *witness = Expr::Bool(false);
        assert!(verify_program_proofs(&program, &terms).unwrap_err().contains("type-checked"));
    }

    #[test]
    fn kernel_rechecks_the_second_witness() {
        let program = parser::parse_program(include_str!("../../examples/split_bill.bean")).unwrap();
        let mut terms = prover::verify_program(&program).unwrap().proof_terms;
        verify_program_proofs(&program, &terms).unwrap();
        let ProofTerm::Exists { body, .. } = &mut terms[0] else { panic!() };
        let ProofTerm::Exists { requirements, .. } = body.as_mut() else { panic!() };
        requirements.clear();
        let error = verify_program_proofs(&program, &terms).unwrap_err();
        assert!(error.contains("witness conditions"), "{error}");
    }

    #[test]
    fn kernel_rejects_missing_constructor_circular_lemmas_and_forged_rewrites() {
        let src = r#"
program Kernel Test
  enum Nat
    zero
    succ(pred: Nat)

  fn add(a: Nat, b: Nat) -> Nat
    match a
      zero    => b
      succ(k) => succ(add(k, b))

  guarantee add_zero_right (for any n: Nat)
    add(n, zero) == n
"#;
        let prog = parser::parse_program(src).unwrap();
        let verified = prover::verify_program(&prog).unwrap();
        // Genuine proof term passes the E-Graph-free kernel
        verify_program_proofs(&prog, &verified.proof_terms).unwrap();

        let mut reused = verified.proof_terms.clone();
        let ProofTerm::Induct { branches, .. } = &mut reused[0] else { panic!() };
        branches[1].field_vars[0] = "$p_n".into();
        let error = verify_program_proofs(&prog, &reused).unwrap_err();
        assert!(error.contains("fresh name"), "{error}");

        let mut rebound = verified.proof_terms.clone();
        let ProofTerm::Induct { branches, .. } = &mut rebound[0] else { panic!() };
        let field = branches[1].field_vars[0].clone();
        let BranchProof::Leaf { rewrites } = &mut branches[1].body else { panic!() };
        rewrites[0].subst.push((field.clone(), Expr::Var(field)));
        let error = verify_program_proofs(&prog, &rebound).unwrap_err();
        assert!(error.contains("invalid rewrite substitution"), "{error}");

        // Tamper 1: drop the `succ` constructor branch from the induction proof term!
        let mut incomplete = verified.proof_terms.clone();
        if let ProofTerm::Induct { branches, .. } = &mut incomplete[0] {
            branches.pop();
        }
        let err = verify_program_proofs(&prog, &incomplete).unwrap_err();
        assert!(err.contains("incomplete constructor coverage"), "{err}");

        // Tamper 2: forge a circular self-citation (`Lemma(0)` on theorem 0)!
        let circular = vec![ProofTerm::Direct(BranchProof::Leaf {
            rewrites: vec![GroundRewrite {
                source: RewriteSource::Lemma(0),
                reversed: false,
                subst: vec![("n".to_string(), Expr::Var("$p_n".to_string()))],
                inst_lhs: prog.theorems[0].lhs.clone(),
                inst_rhs: prog.theorems[0].rhs.clone(),
            }],
        })];
        let err2 = verify_program_proofs(&prog, &circular).unwrap_err();
        assert!(err2.contains("unverified or circular lemma"), "{err2}");

        // Tamper 3: forge a rewrite whose `inst_rhs` was altered!
        let mut forged = verified.proof_terms.clone();
        if let ProofTerm::Induct { branches, .. } = &mut forged[0] {
            if let BranchProof::Leaf { rewrites } = &mut branches[1].body {
                if let Some(r) = rewrites.first_mut() {
                    r.inst_rhs = Expr::Int(999);
                }
            }
        }
        let err3 = verify_program_proofs(&prog, &forged).unwrap_err();
        assert!(err3.contains("forged rewrite instance"), "{err3}");
    }
}
