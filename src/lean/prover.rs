//! Trusted Inductive & Equational Proof Kernel for Bean Lean+Bend programs.
//!
//! Soundness guarantee: a theorem is accepted ONLY when every generated case
//! (direct, case-split, or structural induction over all constructors of an inductive type)
//! is discharged by E-Graph congruence closure using exclusively:
//! 1. Definitional unfolding of termination-checked functions and folds
//! 2. Active inductive hypotheses (over strictly smaller constructor subterms)
//! 3. Previously verified theorems explicitly cited in `using`
//! 4. Exact QF_LIA SMT arithmetic identities over canonical e-class IDs

use std::collections::{HashMap, HashSet, VecDeque};

use super::ast::*;
use super::egraph::{EGraph, ENode, Id};
use super::kernel::{
    BranchProof, CtorBranchProof, DataBranchProof, GroundRewrite, ProofTerm, RewriteSource,
};
use crate::bend::eval::{eval_sample, Value};

mod inputs;
mod tuples;

const MAX_SAT_ITERS: usize = 12;
const MAX_EGRAPH_NODES: usize = 2_500;
const MAX_SPLIT_DEPTH: usize = 3;
// Both children spend from the same allowance, so a compound predicate
// cannot double the search at every comparison.
const MAX_COMPARISON_SPLITS: usize = 32;
const MAX_INPUT_TUPLES: usize = 64;
const MAX_SAMPLES: usize = 512;
const MAX_GUIDED_SAMPLES: usize = 32;

#[derive(Debug, Clone)]
pub struct ProofCertificate {
    pub theorem: String,
    pub strategy: String,
    pub lemmas_used: Vec<String>,
    pub cases: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct VerifiedProgram {
    pub theorems_proved: usize,
    pub cases_discharged: usize,
    pub certificates: Vec<ProofCertificate>,
    pub proof_terms: Vec<ProofTerm>,
}

#[derive(Clone)]
struct RewriteRule {
    source: RewriteSource,
    reversed: bool,
    qvars: HashSet<String>,
    lhs: Expr,
    rhs: Expr,
}

/// Verifies every theorem in `program` in declaration order and produces a ProofCertificate + ProofTerm for each.
pub fn verify_program(program: &Program) -> Result<VerifiedProgram, String> {
    let mut total_cases = 0usize;
    let mut certificates = Vec::with_capacity(program.theorems.len());
    let mut proof_terms = Vec::with_capacity(program.theorems.len());
    for (thm_idx, thm) in program.theorems.iter().enumerate() {
        let (cert, term) = verify_theorem(program, thm_idx, thm).map_err(|error| {
            match &thm.call_context {
                Some(context) => format!("{context}\n{error}"),
                None => error,
            }
        })?;
        total_cases += cert.cases.len();
        certificates.push(cert);
        proof_terms.push(term);
    }
    Ok(VerifiedProgram {
        theorems_proved: program.theorems.len(),
        cases_discharged: total_cases,
        certificates,
        proof_terms,
    })
}

pub(crate) fn subst_var_pub(expr: &Expr, target: &str, replacement: &Expr) -> Expr {
    subst_var(expr, target, replacement)
}

// A bare quantified variable matches every e-class, even values of other
// types. Only match the structured side of equations such as f(xs, n) = n.
fn add_equality_rules(
    rules: &mut Vec<RewriteRule>,
    source: RewriteSource,
    qvars: &HashSet<String>,
    lhs: &Expr,
    rhs: &Expr,
) {
    for (reversed, from, to) in [(false, lhs, rhs), (true, rhs, lhs)] {
        if matches!(from, Expr::Var(v) if qvars.contains(v)) {
            continue;
        }
        rules.push(RewriteRule {
            source,
            reversed,
            qvars: qvars.clone(),
            lhs: from.clone(),
            rhs: to.clone(),
        });
    }
}

fn collect_lemma_rules(program: &Program, lemma_indices: &[usize]) -> Vec<RewriteRule> {
    let mut rules = Vec::with_capacity(lemma_indices.len() * 2);
    for &idx in lemma_indices {
        let lemma = &program.theorems[idx];
        if lemma.op != GoalOp::Eq || !lemma.preconds.is_empty() || !lemma.existentials.is_empty() {
            continue;
        }
        let qvars: HashSet<String> = lemma.params.iter().map(|(n, _)| n.clone()).collect();
        add_equality_rules(&mut rules, RewriteSource::Lemma(idx), &qvars, &lemma.lhs, &lemma.rhs);
    }
    rules
}

fn display_theorem_name(program: &Program, thm: &TheoremDecl) -> String {
    if thm.type_params.is_empty() {
        thm.name.clone()
    } else {
        let tps: Vec<&str> = thm
            .type_params
            .iter()
            .map(|&v| program.type_var_names[v].as_str())
            .collect();
        format!("{}<{}>", thm.name, tps.join(", "))
    }
}

fn verify_theorem(
    program: &Program,
    thm_idx: usize,
    thm: &TheoremDecl,
) -> Result<(ProofCertificate, ProofTerm), String> {
    if matches!(thm.proof.strategy, ProofStrategy::Todo) {
        return Err(format!(
            "law/theorem '{}' is open (marked 'todo'); supply a valid proof",
            thm.name
        ));
    }
    if let Some(ex) = thm.existentials.first() {
        let ex_var = &ex.name;
        let ProofStrategy::Witness { witness, inner } = &thm.proof.strategy else {
            if thm.pointwise.is_some() {
                return Err(format!(
                    "theorem '{}': could not find inputs where the functions differ. Give an explicit 'there is' law with a witness.",
                    thm.name
                ));
            }
            return Err(format!(
                "theorem '{}' needs a value for '{ex_var}': add 'witness {ex_var} = <value>'",
                thm.name
            ));
        };
        let mut inst = thm.clone();
        inst.existentials.remove(0);
        for later in &mut inst.existentials {
            for (_, left, right) in &mut later.requirements {
                *left = subst_var(left, ex_var, witness);
                *right = subst_var(right, ex_var, witness);
            }
        }
        inst.lhs = subst_var(&thm.lhs, ex_var, witness);
        inst.rhs = subst_var(&thm.rhs, ex_var, witness);
        inst.proof = ProofScript {
            strategy: (**inner).clone(),
            using: thm.proof.using.clone(),
        };
        let (mut cert, inner_term) = verify_theorem(program, thm_idx, &inst)?;
        let mut requirements = Vec::new();
        inst.existentials.clear();
        inst.proof.strategy = ProofStrategy::Auto;
        for (i, (op, lhs, rhs)) in ex.requirements.iter().enumerate() {
            inst.name = format!("{} witness {} condition {}", thm.name, ex_var, i + 1);
            inst.op = *op;
            inst.lhs = subst_var(lhs, ex_var, witness);
            inst.rhs = subst_var(rhs, ex_var, witness);
            let (check, term) = verify_theorem(program, thm_idx, &inst)?;
            cert.cases.extend(check.cases.into_iter().map(|case| {
                format!("{ex_var} condition {} ({case})", i + 1)
            }));
            requirements.push(term);
        }
        cert.strategy = format!("witness {ex_var} + {}", cert.strategy);
        return Ok((
            cert,
            ProofTerm::Exists {
                var: ex_var.clone(),
                witness: witness.clone(),
                requirements,
                body: Box::new(inner_term),
            },
        ));
    }
    if matches!(thm.proof.strategy, ProofStrategy::Auto) {
        return verify_theorem_auto(program, thm_idx, thm);
    }
    let base_rules = collect_lemma_rules(program, &thm.proof.using);
    let lemma_names: Vec<String> = thm
        .proof
        .using
        .iter()
        .map(|&i| program.theorems[i].name.clone())
        .collect();
    verify_theorem_with_strategy(
        program,
        thm,
        &thm.proof.strategy,
        &base_rules,
        &thm.proof.using,
        lemma_names,
    )
}

fn verify_theorem_auto(
    program: &Program,
    thm_idx: usize,
    thm: &TheoremDecl,
) -> Result<(ProofCertificate, ProofTerm), String> {
    // Fast counterexample check first so false guarantees report immediately!
    if let Some(ce) = find_counterexample(program, thm) {
        return Err(format!(
            "theorem '{}' is false (disproved)!\n  counterexample: {ce}",
            thm.name
        ));
    }

    let mut strategies: Vec<ProofStrategy> = vec![ProofStrategy::Direct];
    for (pname, pty) in &thm.params {
        if *pty == Type::Bool {
            strategies.push(ProofStrategy::Cases(pname.clone()));
        }
    }
    for (pname, pty) in &thm.params {
        if matches!(pty, Type::Data(_) | Type::App(_)) {
            strategies.push(ProofStrategy::Induction(pname.clone()));
        }
    }

    // Pass 1: try without extra lemmas (fast path, or with explicit `using` if supplied).
    let explicit_rules = collect_lemma_rules(program, &thm.proof.using);
    let explicit_names: Vec<String> = thm
        .proof
        .using
        .iter()
        .map(|&i| program.theorems[i].name.clone())
        .collect();
    for strat in &strategies {
        if let Ok(res) = verify_theorem_with_strategy(
            program,
            thm,
            strat,
            &explicit_rules,
            &thm.proof.using,
            explicit_names.clone(),
        ) {
            return Ok(res);
        }
    }

    // Pass 2: automatically use all previously verified equational guarantees as rewrite lemmas.
    if thm_idx > 0 && thm.proof.using.is_empty() {
        let prior: Vec<usize> = (0..thm_idx)
            .filter(|&i| {
                program.theorems[i].op == GoalOp::Eq
                    && program.theorems[i].preconds.is_empty()
                    && program.theorems[i].existentials.is_empty()
            })
            .collect();
        let prior_rules = collect_lemma_rules(program, &prior);
        let prior_names: Vec<String> = prior
            .iter()
            .map(|&i| program.theorems[i].name.clone())
            .collect();
        for strat in &strategies {
            if let Ok(res) = verify_theorem_with_strategy(
                program,
                thm,
                strat,
                &prior_rules,
                &prior,
                prior_names.clone(),
            ) {
                return Ok(res);
            }
        }
    }

    Err(format_proof_failure(program, thm, "auto"))
}

fn lower_precond_assumptions(
    eg: &mut EGraph,
    preconds: &[Expr],
    env: &HashMap<String, Id>,
    program: &Program,
    out: &mut Vec<(Id, GoalOp, Id)>,
) {
    for p in preconds {
        lower_single_precond(eg, p, env, program, out);
    }
}

fn lower_single_precond(
    eg: &mut EGraph,
    expr: &Expr,
    env: &HashMap<String, Id>,
    program: &Program,
    out: &mut Vec<(Id, GoalOp, Id)>,
) {
    match expr {
        Expr::BinOp(BinOp::And, a, b) => {
            lower_single_precond(eg, a, env, program, out);
            lower_single_precond(eg, b, env, program, out);
        }
        // A disjunction or negated conjunction holds as a whole.
        Expr::BinOp(BinOp::Or, ..) | Expr::UnOp(UnOp::Not, _) => {
            if let Some(predicate) = eg.add_expr(expr, env, program) {
                let truth = eg.add(ENode::Bool(true));
                eg.union(predicate, truth);
                eg.rebuild();
            }
        }
        Expr::BinOp(op, a, b) => {
            if let Some(gop) = op.comparison(true) {
                if let (Some(la), Some(rb)) = (eg.add_expr(a, env, program), eg.add_expr(b, env, program)) {
                    if gop == GoalOp::Eq {
                        eg.union(la, rb);
                        eg.rebuild();
                    }
                    out.push((la, gop, rb));
                }
            }
        }
        _ => {}
    }
}

fn verify_theorem_with_strategy(
    program: &Program,
    thm: &TheoremDecl,
    strategy: &ProofStrategy,
    base_rules: &[RewriteRule],
    lemma_indices: &[usize],
    lemmas_used: Vec<String>,
) -> Result<(ProofCertificate, ProofTerm), String> {
    let mut fresh_counter = 0usize;

    match strategy {
        ProofStrategy::Auto => unreachable!("handled by verify_theorem_auto"),
        ProofStrategy::Direct => {
            let mut eg = EGraph::new();
            let env = init_skolem_env(&mut eg, &thm.params);
            let mut assumptions = Vec::new();
            lower_precond_assumptions(&mut eg, &thm.preconds, &env, program, &mut assumptions);
            let Some(lhs_id) = eg.add_expr(&thm.lhs, &env, program) else {
                return Err(format!("theorem '{}': could not lower LHS", thm.name));
            };
            let Some(rhs_id) = eg.add_expr(&thm.rhs, &env, program) else {
                return Err(format!("theorem '{}': could not lower RHS", thm.name));
            };
            let Some(bp) = discharge_goal(
                &mut eg,
                lhs_id,
                thm.op,
                rhs_id,
                base_rules,
                lemma_indices,
                &assumptions,
                program,
                MAX_SPLIT_DEPTH,
                &mut fresh_counter,
            ) else {
                if let Some(roots) = super::descent::roots(program, thm) {
                    let proof = crate::prove::descent::Descent::derive(roots)
                        .ok_or("cubic descent certificate failed")?;
                    return Ok((
                        ProofCertificate {
                            theorem: display_theorem_name(program, thm),
                            strategy: "infinite descent".into(),
                            lemmas_used: vec![],
                            cases: vec!["nonzero integer cubes".into()],
                        },
                        ProofTerm::CubicDescent(Box::new(proof)),
                    ));
                }
                return Err(format_proof_failure(program, thm, "direct"));
            };
            Ok((
                ProofCertificate {
                    theorem: display_theorem_name(program, thm),
                    strategy: "direct".to_string(),
                    lemmas_used,
                    cases: vec!["direct".to_string()],
                },
                ProofTerm::Direct(bp),
            ))
        }
        ProofStrategy::Cases(var_name) => {
            let (_, var_ty) = thm
                .params
                .iter()
                .find(|(n, _)| n == var_name)
                .unwrap();
            match *var_ty {
                Type::Bool => {
                    let mut cases = Vec::new();
                    let mut branch_terms = Vec::with_capacity(2);
                    for val in [false, true] {
                        let mut eg = EGraph::new();
                        let mut env = init_skolem_env(&mut eg, &thm.params);
                        let bid = eg.add(ENode::Bool(val));
                        env.insert(var_name.clone(), bid);
                        let mut assumptions = Vec::new();
                        lower_precond_assumptions(&mut eg, &thm.preconds, &env, program, &mut assumptions);
                        let lhs_id = eg.add_expr(&thm.lhs, &env, program).unwrap();
                        let rhs_id = eg.add_expr(&thm.rhs, &env, program).unwrap();
                        let Some(bp) = discharge_goal(
                            &mut eg,
                            lhs_id,
                            thm.op,
                            rhs_id,
                            base_rules,
                            lemma_indices,
                            &assumptions,
                            program,
                            MAX_SPLIT_DEPTH,
                            &mut fresh_counter,
                        ) else {
                            return Err(format_proof_failure(
                                program,
                                thm,
                                &format!("{var_name} = {val}"),
                            ));
                        };
                        cases.push(format!("{var_name} = {val}"));
                        branch_terms.push(ProofTerm::Direct(bp));
                    }
                    let true_proof = Box::new(branch_terms.pop().unwrap());
                    let false_proof = Box::new(branch_terms.pop().unwrap());
                    Ok((
                        ProofCertificate {
                            theorem: display_theorem_name(program, thm),
                            strategy: format!("cases {var_name}"),
                            lemmas_used,
                            cases,
                        },
                        ProofTerm::CasesBool {
                            var: var_name.clone(),
                            false_proof,
                            true_proof,
                        },
                    ))
                }
                Type::Data(data_idx) => verify_over_constructors(
                    program,
                    thm,
                    var_name,
                    data_idx,
                    false,
                    base_rules,
                    lemma_indices,
                    lemmas_used,
                ),
                Type::App(app_idx) => {
                    let data_idx = program.type_apps[app_idx].0;
                    verify_over_constructors(
                        program,
                        thm,
                        var_name,
                        data_idx,
                        false,
                        base_rules,
                        lemma_indices,
                        lemmas_used,
                    )
                }
                Type::Int | Type::Fn(_) | Type::OnceFn(_) | Type::TypeVar(_) => {
                    unreachable!("parser rejects cases on Int/Fn/TypeVar")
                }
            }
        }
        ProofStrategy::Induction(var_name) => {
            let (_, var_ty) = thm
                .params
                .iter()
                .find(|(n, _)| n == var_name)
                .unwrap();
            let Some((data_idx, _)) = program.data_idx_of(*var_ty) else {
                unreachable!("parser enforces induction on Data/App type");
            };
            verify_over_constructors(
                program,
                thm,
                var_name,
                data_idx,
                true,
                base_rules,
                lemma_indices,
                lemmas_used,
            )
        }
        ProofStrategy::Calc(steps) => {
            let mut chain: Vec<(&Expr, &Expr, String)> = Vec::new();
            chain.push((&thm.lhs, &steps[0], "lhs == step 1".to_string()));
            for i in 0..steps.len() - 1 {
                chain.push((
                    &steps[i],
                    &steps[i + 1],
                    format!("step {} == step {}", i + 1, i + 2),
                ));
            }
            chain.push((
                steps.last().unwrap(),
                &thm.rhs,
                format!("step {} == rhs", steps.len()),
            ));
            let mut cases = Vec::with_capacity(chain.len());
            let mut link_proofs = Vec::with_capacity(chain.len());
            for (l_expr, r_expr, label) in chain {
                let mut eg = EGraph::new();
                let env = init_skolem_env(&mut eg, &thm.params);
                let mut assumptions = Vec::new();
                lower_precond_assumptions(&mut eg, &thm.preconds, &env, program, &mut assumptions);
                let Some(lid) = eg.add_expr(l_expr, &env, program) else {
                    return Err(format!("theorem '{}' ({label}): could not lower LHS", thm.name));
                };
                let Some(rid) = eg.add_expr(r_expr, &env, program) else {
                    return Err(format!("theorem '{}' ({label}): could not lower RHS", thm.name));
                };
                let Some(bp) = discharge_goal(
                    &mut eg,
                    lid,
                    GoalOp::Eq,
                    rid,
                    base_rules,
                    lemma_indices,
                    &assumptions,
                    program,
                    MAX_SPLIT_DEPTH,
                    &mut fresh_counter,
                ) else {
                    return Err(format_proof_failure(program, thm, &format!("calc {label}")));
                };
                cases.push(label);
                link_proofs.push(bp);
            }
            let final_step = link_proofs.pop().unwrap();
            let calc_steps = steps.iter().cloned().zip(link_proofs).collect();
            Ok((
                ProofCertificate {
                    theorem: display_theorem_name(program, thm),
                    strategy: format!("calc ({} steps)", steps.len()),
                    lemmas_used,
                    cases,
                },
                ProofTerm::Calc {
                    steps: calc_steps,
                    final_step,
                },
            ))
        }
        ProofStrategy::Witness { .. } => unreachable!("handled in verify_theorem"),
        ProofStrategy::Todo => Err(format!(
            "law/theorem '{}' is open (marked 'todo'); supply a valid proof",
            thm.name
        )),
    }
}

#[allow(clippy::too_many_arguments)]
fn verify_over_constructors(
    program: &Program,
    thm: &TheoremDecl,
    var_name: &str,
    data_idx: usize,
    with_ih: bool,
    base_rules: &[RewriteRule],
    lemma_indices: &[usize],
    lemmas_used: Vec<String>,
) -> Result<(ProofCertificate, ProofTerm), String> {
    let data = &program.types[data_idx];
    let mut fresh_counter = 0usize;
    let mut case_names = Vec::with_capacity(data.constructors.len());
    let mut branches = Vec::with_capacity(data.constructors.len());

    for (ctor_idx, ctor) in data.constructors.iter().enumerate() {
        let mut eg = EGraph::new();
        let mut env = init_skolem_env(&mut eg, &thm.params);

        let mut field_vars = Vec::with_capacity(ctor.fields.len());
        let mut field_ids = Vec::with_capacity(ctor.fields.len());
        let mut rec_skolems: Vec<(String, Id)> = Vec::new();
        for (fname, fty) in &ctor.fields {
            fresh_counter += 1;
            let skolem = format!("$field_{fname}_{fresh_counter}");
            let sid = eg.add(ENode::Var(skolem.clone()));
            field_vars.push(skolem.clone());
            field_ids.push(sid);
            if program.data_idx_of(*fty).is_some_and(|(d, _)| d == data_idx) {
                rec_skolems.push((skolem, sid));
            }
        }
        let ctor_id = eg.add(ENode::Ctor(data_idx, ctor_idx, field_ids));
        env.insert(var_name.to_string(), ctor_id);

        let mut assumptions = Vec::new();
        lower_precond_assumptions(&mut eg, &thm.preconds, &env, program, &mut assumptions);

        let mut rules = base_rules.to_vec();
        if with_ih && thm.preconds.is_empty() {
            if thm.op == GoalOp::Eq {
                let other_qvars: HashSet<String> = thm
                    .params
                    .iter()
                    .filter(|(n, _)| n != var_name)
                    .map(|(n, _)| n.clone())
                    .collect();
                for (ih_idx, (sk, _)) in rec_skolems.iter().enumerate() {
                    let ih_lhs = subst_var(&thm.lhs, var_name, &Expr::Var(sk.clone()));
                    let ih_rhs = subst_var(&thm.rhs, var_name, &Expr::Var(sk.clone()));
                    add_equality_rules(
                        &mut rules, RewriteSource::IH(ih_idx), &other_qvars, &ih_lhs, &ih_rhs,
                    );
                }
            } else {
                for (_, sk_id) in &rec_skolems {
                    let mut ih_env = env.clone();
                    ih_env.insert(var_name.to_string(), *sk_id);
                    if let (Some(il), Some(ir)) = (
                        eg.add_expr(&thm.lhs, &ih_env, program),
                        eg.add_expr(&thm.rhs, &ih_env, program),
                    ) {
                        assumptions.push((il, thm.op, ir));
                    }
                }
            }
        }

        let Some(lhs_id) = eg.add_expr(&thm.lhs, &env, program) else {
            return Err(format!(
                "theorem '{}' (case {}): could not lower LHS",
                thm.name, ctor.name
            ));
        };
        let Some(rhs_id) = eg.add_expr(&thm.rhs, &env, program) else {
            return Err(format!(
                "theorem '{}' (case {}): could not lower RHS",
                thm.name, ctor.name
            ));
        };

        let Some(bp) = discharge_goal(
            &mut eg,
            lhs_id,
            thm.op,
            rhs_id,
            &rules,
            lemma_indices,
            &assumptions,
            program,
            MAX_SPLIT_DEPTH,
            &mut fresh_counter,
        ) else {
            return Err(format_proof_failure(
                program,
                thm,
                &format!("case {} = {}(...)", var_name, ctor.name),
            ));
        };
        case_names.push(format!("{var_name} = {}", ctor.name));
        branches.push(CtorBranchProof {
            ctor_idx,
            field_vars,
            body: bp,
        });
    }
    Ok((
        ProofCertificate {
            theorem: display_theorem_name(program, thm),
            strategy: if with_ih {
                format!("induction {var_name}")
            } else {
                format!("cases {var_name}")
            },
            lemmas_used,
            cases: case_names,
        },
        ProofTerm::Induct {
            var: var_name.to_string(),
            data_idx,
            with_ih,
            branches,
        },
    ))
}

fn init_skolem_env(eg: &mut EGraph, params: &[(String, Type)]) -> HashMap<String, Id> {
    let mut env = HashMap::new();
    for (pname, _) in params {
        let id = eg.add(ENode::Var(format!("$p_{pname}")));
        env.insert(pname.clone(), id);
    }
    env
}

#[allow(clippy::too_many_arguments)]
fn discharge_goal(
    eg: &mut EGraph,
    lhs_id: Id,
    op: GoalOp,
    rhs_id: Id,
    rules: &[RewriteRule],
    _lemma_indices: &[usize],
    assumptions: &[(Id, GoalOp, Id)],
    program: &Program,
    split_depth: usize,
    fresh_counter: &mut usize,
) -> Option<BranchProof> {
    let mut comparisons = MAX_COMPARISON_SPLITS;
    discharge_goal_with_log(
        eg,
        lhs_id,
        op,
        rhs_id,
        rules,
        assumptions,
        program,
        split_depth,
        &mut comparisons,
        fresh_counter,
        Vec::new(),
    )
}

#[allow(clippy::too_many_arguments)]
fn discharge_goal_with_log(
    eg: &mut EGraph,
    lhs_id: Id,
    op: GoalOp,
    rhs_id: Id,
    rules: &[RewriteRule],
    assumptions: &[(Id, GoalOp, Id)],
    program: &Program,
    mut split_depth: usize,
    comparisons: &mut usize,
    fresh_counter: &mut usize,
    mut rewrites_log: Vec<GroundRewrite>,
) -> Option<BranchProof> {
    let mut open_symbolic_calls = true;
    // Equality saturation loop: alternate definitional unfolding + lemma/IH rewriting.
    for _ in 0..MAX_SAT_ITERS {
        let mut progressed = false;
        while eg.total_nodes < MAX_EGRAPH_NODES
            && eg.unfold_definitions(program, MAX_EGRAPH_NODES, open_symbolic_calls)
        {
            open_symbolic_calls = false;
            progressed = true;
            if eg.proves_goal(lhs_id, op, rhs_id, assumptions) {
                return Some(BranchProof::Leaf {
                    rewrites: rewrites_log,
                });
            }
        }
        if eg.proves_goal(lhs_id, op, rhs_id, assumptions) {
            return Some(BranchProof::Leaf {
                rewrites: rewrites_log,
            });
        }
        if eg.total_nodes >= MAX_EGRAPH_NODES {
            break;
        }

        // Collect all matches across rules before mutating E-Graph
        let mut pending_applies: Vec<(usize, Id, HashMap<String, Id>)> = Vec::new();
        for (r_idx, rule) in rules.iter().enumerate() {
            let matches = eg.ematch(&rule.lhs, &rule.qvars);
            for (matched_id, subst) in matches {
                pending_applies.push((r_idx, matched_id, subst));
            }
        }

        let mut merged_any = false;
        for (r_idx, matched_id, subst) in pending_applies {
            if eg.total_nodes >= MAX_EGRAPH_NODES {
                break;
            }
            let rule = &rules[r_idx];
            if let Some(new_id) = eg.add_expr(&rule.rhs, &subst, program) {
                if eg.find(matched_id) != eg.find(new_id) {
                    // Extract concrete ground instantiation for the E-Graph-free proof kernel!
                    let mut subst_exprs: Vec<(String, Expr)> = Vec::with_capacity(subst.len());
                    let mut ok_extract = true;
                    for (k, &vid) in &subst {
                        if let Some(ex) = eg.extract_expr(vid) {
                            subst_exprs.push((k.clone(), ex));
                        } else {
                            ok_extract = false;
                            break;
                        }
                    }
                    if ok_extract {
                        let smap: HashMap<String, Expr> = subst_exprs.iter().cloned().collect();
                        let inst_lhs = subst_map(&rule.lhs, &smap);
                        let inst_rhs = subst_map(&rule.rhs, &smap);
                        rewrites_log.push(GroundRewrite {
                            source: rule.source,
                            reversed: rule.reversed,
                            subst: subst_exprs,
                            inst_lhs,
                            inst_rhs,
                        });
                    }
                    eg.union(matched_id, new_id);
                    merged_any = true;
                }
            }
        }
        if merged_any {
            eg.rebuild();
            progressed = true;
            if eg.proves_goal(lhs_id, op, rhs_id, assumptions) {
                return Some(BranchProof::Leaf {
                    rewrites: rewrites_log,
                });
            }
        }
        if !progressed {
            break;
        }
    }

    if eg.proves_goal(lhs_id, op, rhs_id, assumptions) {
        return Some(BranchProof::Leaf {
            rewrites: rewrites_log,
        });
    }

    let guard = eg.find_symbolic_if();
    let scrutinee = if guard.is_none() { eg.find_stuck_scrutinee(program) } else { None };
    let condition = if let Some(root) = guard {
        Some(eg.guard_comparison(root).unwrap_or(root))
    } else if scrutinee.is_none() {
        eg.guard_comparison(lhs_id)
            .or_else(|| eg.guard_comparison(rhs_id))
            .or_else(|| eg.premise_comparison())
    } else {
        None
    };
    if let Some(cond_id) = condition {
        // After the structural depth limit, a scalar comparison can
        // still use the shared comparison budget. Never unroll more data.
        if guard == Some(cond_id) && (split_depth > 0 || eg.guard_comparison(cond_id).is_none()) {
            split_depth = split_depth.checked_sub(1)?;
        } else {
            *comparisons = comparisons.checked_sub(1)?;
        }
        let cond_expr = eg.extract_expr(cond_id)?;
        // Snapshot before merging with true. That class may also contain
        // unrelated facts which must not be negated in the false branch.
        let cond_nodes = eg.class_nodes(cond_id).to_vec();
        let mut eg_true = eg.clone();
        let t_id = eg_true.add(ENode::Bool(true));
        eg_true.union(cond_id, t_id);
        let mut true_assumptions = assumptions.to_vec();
        for cn in &cond_nodes {
            match *cn {
                ENode::BinOp(BinOp::Eq, x, y) => {
                    eg_true.union(x, y);
                    true_assumptions.push((x, GoalOp::Eq, y));
                }
                ENode::BinOp(BinOp::Ne, x, y) => true_assumptions.push((x, GoalOp::Ne, y)),
                ENode::BinOp(BinOp::Lt, x, y) => true_assumptions.push((x, GoalOp::Lt, y)),
                ENode::BinOp(BinOp::Le, x, y) => true_assumptions.push((x, GoalOp::Le, y)),
                ENode::BinOp(BinOp::Gt, x, y) => true_assumptions.push((x, GoalOp::Gt, y)),
                ENode::BinOp(BinOp::Ge, x, y) => true_assumptions.push((x, GoalOp::Ge, y)),
                _ => {}
            }
        }
        eg_true.rebuild();
        let then_proof = discharge_goal_with_log(
            &mut eg_true,
            lhs_id,
            op,
            rhs_id,
            rules,
            &true_assumptions,
            program,
            split_depth,
            comparisons,
            fresh_counter,
            rewrites_log.clone(),
        )?;

        let mut eg_false = eg.clone();
        let f_id = eg_false.add(ENode::Bool(false));
        eg_false.union(cond_id, f_id);
        let mut false_assumptions = assumptions.to_vec();
        for cn in &cond_nodes {
            match *cn {
                ENode::BinOp(BinOp::Eq, x, y) => false_assumptions.push((x, GoalOp::Ne, y)),
                ENode::BinOp(BinOp::Ne, x, y) => {
                    eg_false.union(x, y);
                    false_assumptions.push((x, GoalOp::Eq, y));
                }
                ENode::BinOp(BinOp::Lt, x, y) => false_assumptions.push((x, GoalOp::Ge, y)),
                ENode::BinOp(BinOp::Le, x, y) => false_assumptions.push((x, GoalOp::Gt, y)),
                ENode::BinOp(BinOp::Gt, x, y) => false_assumptions.push((x, GoalOp::Le, y)),
                ENode::BinOp(BinOp::Ge, x, y) => false_assumptions.push((x, GoalOp::Lt, y)),
                _ => {}
            }
        }
        eg_false.rebuild();
        let else_proof = discharge_goal_with_log(
            &mut eg_false,
            lhs_id,
            op,
            rhs_id,
            rules,
            &false_assumptions,
            program,
            split_depth,
            comparisons,
            fresh_counter,
            rewrites_log,
        )?;
        return Some(BranchProof::IfSplit {
            cond: cond_expr,
            then_proof: Box::new(then_proof),
            else_proof: Box::new(else_proof),
        });
    }

    // Automatic sound case-split on stuck `match` / `fold` scrutinees (exhaustive over all constructors!)
    if let Some((scrut_id, data_idx)) = scrutinee {
        split_depth = split_depth.checked_sub(1)?;
        let scrut_expr = eg.extract_expr(scrut_id)?;
        let data = &program.types[data_idx];
        let mut branches = Vec::with_capacity(data.constructors.len());
        for (ctor_idx, ctor) in data.constructors.iter().enumerate() {
            let mut eg_branch = eg.clone();
            let mut fvars = Vec::with_capacity(ctor.fields.len());
            let mut fids = Vec::with_capacity(ctor.fields.len());
            for (fname, _) in &ctor.fields {
                *fresh_counter += 1;
                let sk_name = format!("$s_{fname}_{}", *fresh_counter);
                let sk = eg_branch.add(ENode::Var(sk_name.clone()));
                fvars.push(sk_name);
                fids.push(sk);
            }
            let cid = eg_branch.add(ENode::Ctor(data_idx, ctor_idx, fids));
            eg_branch.union(scrut_id, cid);
            eg_branch.rebuild();
            let body = discharge_goal_with_log(
                &mut eg_branch,
                lhs_id,
                op,
                rhs_id,
                rules,
                assumptions,
                program,
                split_depth,
                comparisons,
                fresh_counter,
                rewrites_log.clone(),
            )?;
            branches.push(DataBranchProof {
                ctor_idx,
                field_vars: fvars,
                body,
            });
        }
        return Some(BranchProof::DataSplit {
            scrutinee: scrut_expr,
            data_idx,
            branches,
        });
    }

    None
}

// A fold binds the result of each recursive call, including calls whose
// result is discarded. Keep child fields and computed results distinct.
pub(crate) fn fold_match(index: usize, f: &FuncDecl, type_apps: &[(usize, Vec<Type>)]) -> Expr {
    let FuncBody::Fold {
        scrutinee,
        data_idx,
        arms,
    } = &f.body
    else {
        unreachable!("only folds have implicit child calls");
    };
    let (name, ty) = &f.params[*scrutinee];
    let scrut_type_args = match ty {
        Type::App(i) => type_apps[*i].1.clone(),
        _ => Vec::new(),
    };
    let mut cases = Vec::new();
    for arm in arms {
        let mut bindings = Vec::new();
        let mut rename = HashMap::new();
        let mut children = Vec::new();
        for (i, (name, recursive)) in arm.bindings.iter().zip(&arm.is_recursive_field).enumerate() {
            let field = format!("$field{i}");
            let value = if *recursive {
                let result = format!("$result{i}");
                children.push((result.clone(), field.clone()));
                result
            } else {
                field.clone()
            };
            bindings.push(field);
            if name != "_" {
                rename.insert(name.clone(), Expr::Var(value));
            }
        }
        let mut body = subst_map(&arm.body, &rename);
        for (result, child) in children {
            let mut args: Vec<_> = f.params.iter().map(|(n, _)| Expr::Var(n.clone())).collect();
            args[*scrutinee] = Expr::Var(child);
            body = Expr::Let {
                name: result,
                ty: f.ret_ty,
                value: Box::new(Expr::Call {
                    func_idx: index,
                    type_args: f.type_params.iter().copied().map(Type::TypeVar).collect(),
                    args,
                }),
                body: Box::new(body),
            };
        }
        cases.push(MatchArm {
            pattern: Pattern::Ctor {
                data_idx: *data_idx,
                ctor_idx: arm.ctor_idx,
                bindings,
            },
            body,
        });
    }
    Expr::Match {
        scrutinee: Box::new(Expr::Var(name.clone())),
        data_idx: *data_idx,
        scrut_type_args,
        arms: cases,
    }
}

pub(super) fn subst_map(expr: &Expr, map: &HashMap<String, Expr>) -> Expr {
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
            args: args.iter().map(|a| subst_map(a, map)).collect(),
        },
        Expr::Call { func_idx, type_args, args } => Expr::Call {
            func_idx: *func_idx,
            type_args: type_args.clone(),
            args: args.iter().map(|a| subst_map(a, map)).collect(),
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
                body: Box::new(subst_map(body, &inner)),
            }
        }
        Expr::Apply { callee, args } => Expr::Apply {
            callee: Box::new(subst_map(callee, map)),
            args: args.iter().map(|a| subst_map(a, map)).collect(),
        },
        Expr::Fork { args } => Expr::Fork {
            args: args.iter().map(|a| subst_map(a, map)).collect(),
        },
        Expr::BinOp(op, a, b) => Expr::BinOp(
            *op,
            Box::new(subst_map(a, map)),
            Box::new(subst_map(b, map)),
        ),
        Expr::UnOp(op, a) => Expr::UnOp(*op, Box::new(subst_map(a, map))),
        Expr::If {
            cond,
            then_br,
            else_br,
        } => Expr::If {
            cond: Box::new(subst_map(cond, map)),
            then_br: Box::new(subst_map(then_br, map)),
            else_br: Box::new(subst_map(else_br, map)),
        },
        Expr::Let { ty, name, value, body } => {
            let mut inner = map.clone();
            inner.remove(name);
            Expr::Let {
                ty: *ty,
                name: name.clone(),
                value: Box::new(subst_map(value, map)),
                body: Box::new(subst_map(body, &inner)),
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
                val1: Box::new(subst_map(val1, map)),
                name2: name2.clone(),
                val2: Box::new(subst_map(val2, map)),
                body: Box::new(subst_map(body, &inner)),
            }
        }
        Expr::Print { msg, value, body } => Expr::Print {
            msg: msg.clone(),
            value: value.as_ref().map(|v| Box::new(subst_map(v, map))),
            body: Box::new(subst_map(body, map)),
        },
        Expr::Match {
            scrutinee,
            data_idx,
            scrut_type_args,
            arms,
        } => Expr::Match {
            scrutinee: Box::new(subst_map(scrutinee, map)),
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
                        body: subst_map(&arm.body, &inner),
                    }
                })
                .collect(),
        },
    }
}

fn subst_var(expr: &Expr, target: &str, replacement: &Expr) -> Expr {
    match expr {
        Expr::Int(n) => Expr::Int(*n),
        Expr::Bool(b) => Expr::Bool(*b),
        Expr::Var(v) if v == target => replacement.clone(),
        Expr::Var(v) => Expr::Var(v.clone()),
        Expr::Ctor {
            data_idx,
            ctor_idx,
            type_args,
            args,
        } => Expr::Ctor {
            data_idx: *data_idx,
            ctor_idx: *ctor_idx,
            type_args: type_args.clone(),
            args: args
                .iter()
                .map(|a| subst_var(a, target, replacement))
                .collect(),
        },
        Expr::Call { func_idx, type_args, args } => Expr::Call {
            func_idx: *func_idx,
            type_args: type_args.clone(),
            args: args
                .iter()
                .map(|a| subst_var(a, target, replacement))
                .collect(),
        },
        Expr::FuncRef(f) => Expr::FuncRef(*f),
        Expr::Lambda {
            single_use,
            params,
            ret_ty,
            body,
        } => {
            let shadowed = params.iter().any(|(n, _)| n == target);
            Expr::Lambda {
                single_use: *single_use,
                params: params.clone(),
                ret_ty: *ret_ty,
                body: if shadowed {
                    body.clone()
                } else {
                    Box::new(subst_var(body, target, replacement))
                },
            }
        }
        Expr::Apply { callee, args } => Expr::Apply {
            callee: Box::new(subst_var(callee, target, replacement)),
            args: args
                .iter()
                .map(|a| subst_var(a, target, replacement))
                .collect(),
        },
        Expr::Fork { args } => Expr::Fork {
            args: args
                .iter()
                .map(|a| subst_var(a, target, replacement))
                .collect(),
        },
        Expr::BinOp(op, a, b) => Expr::BinOp(
            *op,
            Box::new(subst_var(a, target, replacement)),
            Box::new(subst_var(b, target, replacement)),
        ),
        Expr::UnOp(op, a) => Expr::UnOp(*op, Box::new(subst_var(a, target, replacement))),
        Expr::If {
            cond,
            then_br,
            else_br,
        } => Expr::If {
            cond: Box::new(subst_var(cond, target, replacement)),
            then_br: Box::new(subst_var(then_br, target, replacement)),
            else_br: Box::new(subst_var(else_br, target, replacement)),
        },
        Expr::Let { ty, name, value, body } => Expr::Let {
            ty: *ty,
            name: name.clone(),
            value: Box::new(subst_var(value, target, replacement)),
            body: if name == target {
                body.clone()
            } else {
                Box::new(subst_var(body, target, replacement))
            },
        },
        Expr::ParLet {
            types,
            name1,
            val1,
            name2,
            val2,
            body,
        } => Expr::ParLet {
            types: *types,
            name1: name1.clone(),
            val1: Box::new(subst_var(val1, target, replacement)),
            name2: name2.clone(),
            val2: Box::new(subst_var(val2, target, replacement)),
            body: if name1 == target || name2 == target {
                body.clone()
            } else {
                Box::new(subst_var(body, target, replacement))
            },
        },
        Expr::Print { msg, value, body } => Expr::Print {
            msg: msg.clone(),
            value: value
                .as_ref()
                .map(|v| Box::new(subst_var(v, target, replacement))),
            body: Box::new(subst_var(body, target, replacement)),
        },
        Expr::Match {
            scrutinee,
            data_idx,
            scrut_type_args,
            arms,
        } => Expr::Match {
            scrutinee: Box::new(subst_var(scrutinee, target, replacement)),
            data_idx: *data_idx,
            scrut_type_args: scrut_type_args.clone(),
            arms: arms
                .iter()
                .map(|arm| {
                    let shadowed = match &arm.pattern {
                        Pattern::Ctor { bindings, .. } => bindings.iter().any(|b| b == target),
                        Pattern::Wildcard => false,
                    };
                    MatchArm {
                        pattern: arm.pattern.clone(),
                        body: if shadowed {
                            arm.body.clone()
                        } else {
                            subst_var(&arm.body, target, replacement)
                        },
                    }
                })
                .collect(),
        },
    }
}

fn format_proof_failure(program: &Program, thm: &TheoremDecl, case_label: &str) -> String {
    if let Some(cex) = find_counterexample(program, thm) {
        format!(
            "theorem '{}' disproved ({case_label})\n  counterexample: {cex}",
            thm.name
        )
    } else {
        format!(
            "theorem '{}' could not be proved in {case_label} (try adding 'induction <var>' or 'using <lemma>')",
            thm.name
        )
    }
}

// Rebuild inputs from constructor fields and local equations. If equations
// form a cycle, sample one of its variables and check the equality on replay.
fn derived_inputs<'a>(program: &Program, thm: &'a TheoremDecl) -> Vec<(&'a str, &'a Expr)> {
    let mut pending = Vec::new();
    for pre in &thm.preconds {
        let Expr::BinOp(BinOp::Eq, lhs, rhs) = pre else { continue };
        let (name, value) = match (lhs.as_ref(), rhs.as_ref()) {
            (Expr::Var(name), value) | (value, Expr::Var(name)) => (name.as_str(), value),
            _ => continue,
        };
        let Some(inputs) = value.first_order_inputs(&program.functions) else { continue };
        if !inputs.contains(&name) && !pending.iter().any(|(n, _, _)| *n == name) {
            pending.push((name, value, inputs));
        }
    }

    let mut ordered = Vec::new();
    while !pending.is_empty() {
        let ready = pending.iter().position(|(_, _, inputs)| {
            !pending.iter().any(|(n, _, _)| inputs.contains(n))
        });
        if let Some(i) = ready {
            let (name, value, _) = pending.remove(i);
            ordered.push((name, value));
        } else {
            // Follow unresolved dependencies until a name repeats. Sampling
            // that name breaks the cycle without dropping unrelated equations.
            let mut seen = HashSet::new();
            let mut i = 0;
            while seen.insert(i) {
                i = pending.iter().position(|(n, _, _)| pending[i].2.contains(n))
                    .expect("every remaining equation has an unresolved input");
            }
            pending.remove(i);
        }
    }
    ordered
}

struct Counterexample {
    env: HashMap<String, Value>,
    left: Value,
    right: Value,
}

fn find_counterexample(program: &Program, thm: &TheoremDecl) -> Option<String> {
    let Counterexample { env, left, right } = sample_counterexample(program, thm)?;
    let assigns: Vec<String> = thm.params.iter()
        .map(|(n, _)| format!("{n} = {}", env[n].format(program)))
        .collect();
    let relation = match thm.op {
        GoalOp::Eq => "to equal",
        GoalOp::Ne => "to differ from",
        GoalOp::Lt => "to be less than",
        GoalOp::Le => "to be at most",
        GoalOp::Gt => "to be greater than",
        GoalOp::Ge => "to be at least",
    };
    let expected = format!("expected {} {relation} {}", left.format(program), right.format(program));
    Some(if assigns.is_empty() {
        expected
    } else {
        format!("{}\n  {expected}", assigns.join(", "))
    })
}

// The call checks still cover every input. Only the arguments introduced by
// compare_outputs are existential, after all user-written parameters.
pub(super) fn infer_differences(program: &mut Program) {
    for index in 0..program.theorems.len() {
        let law = &program.theorems[index];
        let Some(sig) = law.pointwise else { continue };
        let arity = program.fn_types[sig].0.len();
        if law.op != GoalOp::Ne || arity == 0 {
            continue;
        }
        let mut goal = law.clone();
        let start = goal.params.len() - arity;
        for (name, ty) in goal.params.drain(start..) {
            goal.existentials.push(Existential { name, ty, requirements: Vec::new() });
        }
        if let Some(strategy) = difference_proof(program, index, &goal) {
            goal.proof.strategy = strategy;
        }
        program.theorems[index] = goal;
    }
}

fn difference_proof(program: &Program, index: usize, goal: &TheoremDecl) -> Option<ProofStrategy> {
    if matches!(goal.proof.strategy, ProofStrategy::Todo) {
        return None;
    }
    let with_inputs = |inputs: Vec<Expr>| {
        inputs.into_iter().rev().fold(goal.proof.strategy.clone(), |inner, witness| {
            ProofStrategy::Witness { witness, inner: Box::new(inner) }
        })
    };
    // A concrete disagreement suffices for a closed law.
    if goal.params.is_empty() && goal.type_params.is_empty() {
        let mut equality = program.theorems[index].clone();
        equality.op = GoalOp::Eq;
        let sample = sample_counterexample(program, &equality)?;
        let inputs = goal.existentials.iter()
            .map(|ex| literal(program, ex.ty, &sample.env[&ex.name]))
            .collect::<Option<_>>()?;
        return Some(with_inputs(inputs));
    }

    // A failed choice refutes only that witness. Do not report it as a
    // counterexample to the existential claim.
    let mut hints = inputs::hints(program, &program.theorems[index], inputs::Purpose::Witness);
    let mut pools = Vec::new();
    for ex in &goal.existentials {
        let mut choices = hints.choices.remove(&ex.name).unwrap_or_default();
        for other in input_candidates(program, goal, ex) {
            if !choices.contains(&other) {
                choices.push(other);
            }
        }
        if choices.is_empty() {
            return None;
        }
        pools.push(choices);
    }

    // Try each branch as a unit before varying individual inputs. A branch
    // can require several changes that are far apart in the separate pools.
    let mut candidate = goal.clone();
    let mut proves_difference = |inputs| {
        candidate.proof.strategy = with_inputs(inputs);
        verify_theorem(program, index, &candidate).is_ok()
    };
    let mut tried = Vec::new();
    for group in hints.groups.iter().take(MAX_INPUT_TUPLES) {
        let inputs: Vec<_> = goal.existentials.iter().zip(&pools)
            .map(|(ex, pool)| group.get(&ex.name).unwrap_or(&pool[0]).clone())
            .collect();
        if tried.contains(&inputs) {
            continue;
        }
        if proves_difference(inputs.clone()) {
            return Some(candidate.proof.strategy);
        }
        tried.push(inputs);
    }

    // Only advance indices in order so every tuple has a single parent.
    let mut pending = VecDeque::from([(vec![0; pools.len()], 0)]);
    let mut attempt = tried.len();
    while attempt < MAX_INPUT_TUPLES {
        let (indices, start) = pending.pop_front()?;
        let inputs = pools.iter().zip(&indices).map(|(p, &i)| p[i].clone()).collect();
        if !tried.contains(&inputs) {
            attempt += 1;
            if proves_difference(inputs) {
                return Some(candidate.proof.strategy);
            }
        }
        for i in start..pools.len() {
            if pending.len() >= MAX_INPUT_TUPLES - attempt {
                break;
            }
            if indices[i] + 1 < pools[i].len() {
                let mut next = indices.clone();
                next[i] += 1;
                pending.push_back((next, i));
            }
        }
    }
    None
}

fn input_candidates(program: &Program, goal: &TheoremDecl, ex: &Existential) -> Vec<Expr> {
    let mut choices = Vec::new();
    for (name, ty) in &goal.params {
        if *ty != ex.ty || program.is_type_unique(*ty) {
            continue;
        }
        let var = Expr::Var(name.clone());
        choices.push(var.clone());
        match ty {
            Type::Int => {
                for op in [BinOp::Add, BinOp::Sub] {
                    choices.push(Expr::BinOp(op, var.clone().into(), Expr::Int(1).into()));
                }
            }
            Type::Bool => choices.push(Expr::UnOp(UnOp::Not, var.into())),
            _ => {}
        }
    }
    choices.extend(enumerate_values(program, ex.ty, &[], 3).iter()
        .filter_map(|v| literal(program, ex.ty, v)));
    choices
}

// Sampling may instantiate a type variable with Int. An integer literal
// is a valid proof witness only if the declared type really is Int.
fn literal(program: &Program, ty: Type, value: &Value) -> Option<Expr> {
    match (ty, value) {
        (Type::Int, Value::Int(n)) => Some(Expr::Int(*n)),
        (Type::Bool, Value::Bool(b)) => Some(Expr::Bool(*b)),
        (Type::Fn(i) | Type::OnceFn(i), Value::Closure { params, body, env }) if env.is_empty() => {
            let (args, ret) = &program.fn_types[i];
            if *ret != Type::Bool || args.len() != params.len() || args.is_empty()
                || !args.iter().all(|t| matches!(t, Type::Int | Type::Bool))
            {
                return None;
            }
            Some(Expr::Lambda {
                single_use: matches!(ty, Type::OnceFn(_)),
                params: params.iter().cloned().zip(args.iter().copied()).collect(),
                ret_ty: *ret,
                body: Box::new(body.as_ref().clone()),
            })
        }
        (_, Value::Ctor(ctor)) => {
            let (data_idx, types) = program.data_idx_of(ty)?;
            if data_idx != ctor.data_idx {
                return None;
            }
            let decl = &program.types[data_idx].constructors[ctor.ctor_idx];
            let args = decl.fields_for(types).zip(&ctor.fields)
                .map(|((_, field_ty), v)| literal(program, field_ty, v))
                .collect::<Option<_>>()?;
            Some(Expr::Ctor { data_idx, ctor_idx: ctor.ctor_idx, type_args: types.to_vec(), args })
        }
        _ => None,
    }
}

// A constant callback cannot distinguish f(x, y) from f(x, y + 1).
// Try each integer argument at a cutoff before moving to the next cutoff.
fn predicate_samples(thm: &TheoremDecl, hints: &inputs::Hints, args: &[Type]) -> Vec<Value> {
    const LIMIT: usize = 8;
    let mut inputs = vec![0];
    let cutoffs = thm.params.iter().filter_map(|(name, _)| hints.choices.get(name));
    // With several arguments, save room for each parameter's boundary
    // before trying other values near the first one.
    let first = cutoffs.clone().filter(|_| args.len() > 1).filter_map(|c| c.first());
    for choice in first.chain(cutoffs.flat_map(|c| c.iter().rev())) {
        if let Expr::Int(n) = choice {
            if !inputs.contains(n) {
                inputs.push(*n);
            }
            if inputs.len() == LIMIT {
                break;
            }
        }
    }
    let params = callback_parameters(args);
    let mut samples = Vec::new();
    for n in inputs {
        for (name, ty) in params.iter().zip(args) {
            if *ty != Type::Int {
                continue;
            }
            samples.push(Value::Closure {
                params: params.clone(),
                body: Expr::BinOp(
                    BinOp::Eq,
                    Expr::Var(name.clone()).into(),
                    Expr::Int(n).into(),
                ).into(),
                env: HashMap::new().into(),
            });
            if samples.len() == LIMIT {
                return samples;
            }
        }
    }
    samples
}

fn sample_counterexample(program: &Program, thm: &TheoremDecl) -> Option<Counterexample> {
    let derived = derived_inputs(program, thm);
    let hints = if thm.pointwise.is_none() || thm.op == GoalOp::Eq {
        inputs::hints(program, thm, inputs::Purpose::Sample)
    } else {
        inputs::Hints::default()
    };
    let starts = inputs::starting_values(program, thm);
    let mut pools = Vec::new();
    for (name, ty) in &thm.params {
        if derived.iter().any(|(n, _)| n == name) {
            continue;
        }
        let mut vals = enumerate_values(program, *ty, &[], 3);
        if let Type::Fn(i) | Type::OnceFn(i) = ty {
            let (args, result) = &program.fn_types[*i];
            if *result == Type::Bool && args.contains(&Type::Int) {
                vals.extend(predicate_samples(thm, &hints, args));
            }
        }
        if let Some(start) = starts.get(name) {
            if let Ok(value @ Value::Int(_)) = eval_sample(program, start, &HashMap::new()) {
                vals.retain(|v| *v != value);
                vals.insert(0, value);
            }
        }
        if let Some(choices) = hints.choices.get(name) {
            for choice in choices {
                if let Expr::Int(n) = choice {
                    if !vals.contains(&Value::Int(*n)) {
                        vals.push(Value::Int(*n));
                    }
                }
            }
        }
        if vals.is_empty() {
            return None;
        }
        pools.push((name.as_str(), vals));
    }
    let pools: Vec<_> = pools.iter().map(|(n, values)| (*n, values.as_slice())).collect();
    let mut chosen = Vec::with_capacity(pools.len());
    // Keep the familiar small counterexamples first for straight-line laws.
    // The solver can leave other inputs (such as flags) for replay to try.
    let defaults_first = hints.defaults_first && !hints.groups.is_empty();
    if defaults_first {
        let mut budget = MAX_SAMPLES - MAX_GUIDED_SAMPLES;
        if let Some(found) = search_counterexample(
            program, thm, &pools, &derived, &mut chosen, &mut budget,
        ) {
            return Some(found);
        }
    }
    // Try the suggested inputs together, after reconstructing the outer
    // parameters. Replay the conditions and both outputs before reporting.
    let mut remaining_budget = MAX_GUIDED_SAMPLES;
    for (i, group) in hints.groups.iter().enumerate() {
        let mut guided = derived.clone();
        let mut remaining = Vec::new();
        for (name, values) in &pools {
            if let Some(value) = group.get(*name) {
                guided.push((*name, value));
            } else {
                remaining.push((*name, *values));
            }
        }
        // A joint sample can supply a parameter needed by a local equation.
        // Keep all nonliteral dependencies in their original order.
        guided.sort_by_key(|(_, expr)| !matches!(expr, Expr::Int(_)));
        let share = remaining_budget / (hints.groups.len() - i);
        let mut available = share;
        if let Some(found) = search_counterexample(
            program, thm, &remaining, &guided, &mut chosen, &mut available,
        ) {
            return Some(found);
        }
        remaining_budget -= share - available;
    }
    if !defaults_first {
        let mut budget = MAX_SAMPLES - (MAX_GUIDED_SAMPLES - remaining_budget);
        if let Some(found) = search_counterexample(
            program, thm, &pools, &derived, &mut chosen, &mut budget,
        ) {
            return Some(found);
        }
    }
    tuples::search(program, thm, &pools, &derived, &hints)
}

fn search_counterexample(
    program: &Program,
    thm: &TheoremDecl,
    pools: &[(&str, &[Value])],
    derived: &[(&str, &Expr)],
    chosen: &mut Vec<Value>,
    budget: &mut usize,
) -> Option<Counterexample> {
    if *budget == 0 {
        return None;
    }
    let idx = chosen.len();
    if idx == pools.len() {
        *budget -= 1;
        let mut env = HashMap::new();
        for ((name, _), val) in pools.iter().zip(chosen.iter()) {
            env.insert((*name).to_owned(), val.clone());
        }
        return replay_counterexample(program, thm, env, derived);
    }
    for v in pools[idx].1 {
        chosen.push(v.clone());
        if let Some(cex) = search_counterexample(program, thm, pools, derived, chosen, budget) {
            return Some(cex);
        }
        chosen.pop();
    }
    None
}

fn replay_counterexample(
    program: &Program,
    thm: &TheoremDecl,
    mut env: HashMap<String, Value>,
    derived: &[(&str, &Expr)],
) -> Option<Counterexample> {
    // Recheck every assumption, including the equations used to build the input.
    for &(name, definition) in derived {
        let value = eval_sample(program, definition, &env).ok()?;
        env.insert(name.to_owned(), value);
    }
    for pre in &thm.preconds {
        match eval_sample(program, pre, &env) {
            Ok(Value::Bool(true)) => {}
            _ => return None,
        }
    }
    let lv = eval_sample(program, &thm.lhs, &env).ok()?;
    let rv = eval_sample(program, &thm.rhs, &env).ok()?;
    if !lv.is_data() || !rv.is_data() {
        return None;
    }
    let holds = match thm.op {
        GoalOp::Eq => lv == rv,
        GoalOp::Ne => lv != rv,
        GoalOp::Lt => matches!((&lv, &rv), (Value::Int(a), Value::Int(b)) if a < b),
        GoalOp::Le => matches!((&lv, &rv), (Value::Int(a), Value::Int(b)) if a <= b),
        GoalOp::Gt => matches!((&lv, &rv), (Value::Int(a), Value::Int(b)) if a > b),
        GoalOp::Ge => matches!((&lv, &rv), (Value::Int(a), Value::Int(b)) if a >= b),
    };
    (!holds).then_some(Counterexample { env, left: lv, right: rv })
}

// An enum's arguments refer to the enclosing scope. Resolve each parameter
// there so Mail<T> containing Maybe<T> works even when both use the name T.
type TypeScope<'a> = (&'a [usize], &'a [Type]);

fn callback_parameters(args: &[Type]) -> Vec<String> {
    (1..=args.len()).map(|i| format!("arg{i}")).collect()
}

fn enumerate_values(
    program: &Program,
    ty: Type,
    scopes: &[TypeScope<'_>],
    remaining: usize,
) -> Vec<Value> {
    match ty {
        Type::Int => vec![Value::Int(0), Value::Int(1), Value::Int(-1), Value::Int(2)],
        Type::Bool => vec![Value::Bool(false), Value::Bool(true)],
        Type::Fn(sig_idx) | Type::OnceFn(sig_idx) => {
            let (ref want_params, want_ret) = program.fn_types[sig_idx];
            let mut candidates: Vec<_> = program.functions.iter().enumerate()
                .filter(|(_, f)| {
                    !f.is_io && f.preconditions.is_empty() && f.type_params.is_empty()
                        && f.ret_ty == want_ret
                        && f.params.len() == want_params.len()
                        && f.params.iter().zip(want_params).all(|((_, t), w)| t == w)
                })
                .map(|(i, _)| Value::FuncRef(i))
                .collect();

            // Even a program containing only inline callbacks can have a
            // counterexample. Try closed constants and projections.
            let params = callback_parameters(want_params);
            let mut add = |body: Expr| candidates.push(Value::Closure {
                params: params.clone(),
                body: body.into(),
                env: HashMap::new().into(),
            });
            match want_ret {
                Type::Int => {
                    add(Expr::Int(0));
                    add(Expr::Int(1));
                }
                Type::Bool => {
                    add(Expr::Bool(false));
                    add(Expr::Bool(true));
                }
                _ => {}
            }
            for (name, ty) in params.iter().zip(want_params) {
                if *ty == want_ret && matches!(ty, Type::Int | Type::Bool) {
                    add(Expr::Var(name.clone()));
                }
            }
            candidates
        }
        Type::TypeVar(v) => {
            if let Some(((params, args), outer)) = scopes.split_last() {
                if let Some(i) = params.iter().position(|&p| p == v) {
                    return enumerate_values(program, args[i], outer, remaining);
                }
            }
            // A free theorem parameter can be instantiated with Int.
            vec![Value::Int(0), Value::Int(1)]
        }
        Type::Data(_) | Type::App(_) if remaining == 0 => Vec::new(),
        Type::Data(d) => enumerate_data_values(program, d, &[], remaining - 1),
        Type::App(i) => {
            let (d, args) = &program.type_apps[i];
            let mut inner = scopes.to_vec();
            inner.push((&program.types[*d].type_params, args));
            enumerate_data_values(program, *d, &inner, remaining - 1)
        }
    }
}

fn enumerate_data_values(
    program: &Program,
    d_idx: usize,
    scopes: &[TypeScope<'_>],
    remaining: usize,
) -> Vec<Value> {
    let mut out = Vec::new();
    let data = &program.types[d_idx];
    for (c_idx, ctor) in data.constructors.iter().enumerate() {
        let mut field_pools = Vec::new();
        for (_, ty) in &ctor.fields {
            let mut p = enumerate_values(program, *ty, scopes, remaining);
            p.truncate(3);
            field_pools.push(p);
        }
        let mut combos = vec![Vec::new()];
        for pool in field_pools {
            let mut next = Vec::new();
            for existing in &combos {
                for item in &pool {
                    if next.len() >= 6 {
                        break;
                    }
                    let mut row = existing.clone();
                    row.push(item.clone());
                    next.push(row);
                }
            }
            combos = next;
        }
        for args in combos.into_iter().take(4) {
            out.push(Value::ctor(d_idx, c_idx, args));
        }
    }
    out
}
