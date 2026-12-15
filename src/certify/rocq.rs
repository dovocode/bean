//! Produce a standalone Rocq proof and check each theorem for assumptions.
use super::{identifier, integer::Backend::Rocq};
use crate::lean::{ast::*, kernel::ProofTerm};
use std::fmt::Write;

// Recdef compares a single argument. Pack all inputs so both sides of
// the comparison refer to their own values, including in measures like a+b.
pub(super) fn measured(
    program: &Program,
    f: &FuncDecl,
    measure: &str,
    result: &str,
    body: &str,
    out: &mut String,
) -> Result<(), String> {
    if !f.type_params.is_empty() {
        let types = Rocq.type_parameters(program, &f.type_params)?;
        writeln!(out, "Section Measured.\nContext{types}.").unwrap();
    }
    let names = f
        .params
        .iter()
        .map(|(n, _)| Rocq.variable(n))
        .collect::<Result<Vec<_>, _>>()?;
    let types = f
        .params
        .iter()
        .map(|(_, t)| Rocq.argument_type(program, *t))
        .collect::<Result<Vec<_>, _>>()?;
    let (arg, unpack) = if names.len() == 1 {
        (names[0].clone(), String::new())
    } else {
        (
            "inputs".into(),
            format!("let '({}) := inputs in ", names.join(", ")),
        )
    };
    let ty = types.join(" * ");
    writeln!(out, "Function f_{} ({arg} : {ty}) {{measure (fun {arg} => {unpack}Z.to_nat ({measure} + 1)) {arg}}} : {result} :=\n  {unpack}{body}.", f.name).unwrap();
    out.push_str("Proof. all: check_decrease. Defined.\n");
    if !f.type_params.is_empty() {
        out.push_str("End Measured.\n");
    }
    Ok(())
}

fn has_boolean_callback(program: &Program, law: &TheoremDecl) -> bool {
    law.params.iter().any(|(_, ty)| {
        matches!(ty, Type::Fn(i) | Type::OnceFn(i) if program.fn_types[*i].1 == Type::Bool)
    })
}

fn theorem(
    program: &Program,
    law: &TheoremDecl,
    term: &ProofTerm,
    functions: &[String],
    hints: &str,
) -> Result<String, String> {
    identifier(&law.name)?;
    let name = format!("law_{}", law.name);
    let mut statement = format!(
        "Theorem {name}{}{}",
        Rocq.type_parameters(program, &law.type_params)?,
        Rocq.parameters(program, &law.params)?
    );
    for (i, cond) in law.preconds.iter().enumerate() {
        write!(statement, " (h{i} : {})", Rocq.assumption(program, cond)?).unwrap();
    }
    statement.push_str(" :\n  ");
    let mut steps = String::new();
    let mut proof = String::new();
    let mut strategy = &law.proof.strategy;
    for ex in &law.existentials {
        let var = Rocq.variable(&ex.name)?;
        let ProofStrategy::Witness { witness, inner } = strategy else {
            return Err(format!("missing witness for '{}'", ex.name));
        };
        let ty = Rocq.value_type(program, ex.ty)?;
        write!(statement, "exists {var} : {ty}, ").unwrap();
        // A constructor with no fields needs its expected type to infer T.
        let value = Rocq.term(program, witness)?;
        writeln!(steps, "  pose ({var} := ({value} : {ty})).").unwrap();
        write!(proof, "(ex_intro _ {var} ").unwrap();
        for (op, lhs, rhs) in &ex.requirements {
            write!(
                statement,
                "({}) /\\ ",
                Rocq.comparison(program, *op, lhs, rhs)?
            )
            .unwrap();
            proof.push_str("(conj _ ");
        }
        strategy = inner;
    }
    if !proof.is_empty() {
        let close = ")".repeat(proof.matches('(').count());
        writeln!(steps, "  refine {proof}_{close}.").unwrap();
        // Keep choices in scope for later witnesses, then expose their
        // values so pattern matches reduce in every resulting goal.
        for ex in law.existentials.iter().rev() {
            let var = Rocq.variable(&ex.name)?;
            writeln!(steps, "  all: unfold {var} in *; clear {var}.").unwrap();
        }
    }
    let goal = Rocq.goal(program, law.op, &law.lhs, &law.rhs, &law.type_params)?;
    if let Some(induction) = Rocq.induction(program, law, term, functions)? {
        steps.push_str(&induction);
    } else {
        steps.push_str(&Rocq.direct_facts(program, term)?);
        steps.push_str(hints);
        if law.params.iter().any(|(_, ty)| *ty == Type::Bool) {
            steps.push_str("  all: try solve [solve_scalar].\n");
            for (name, ty) in &law.params {
                if *ty == Type::Bool {
                    writeln!(steps, "  all: destruct {}.", Rocq.variable(name)?).unwrap();
                }
            }
            steps.push_str("  all: cbn in *.\n");
        }
        if has_boolean_callback(program, law) {
            steps.push_str("  all: try solve [solve_scalar].\n  all: abstract_callbacks.\n");
        }
        steps.push_str("  all: solve_scalar.\n");
    }
    Ok(format!(
        "\n{statement}{goal}.\nProof.\n{steps}Qed.\nPrint Assumptions {name}.\n"
    ))
}

fn compile(program: &Program, proofs: &[ProofTerm]) -> Result<String, String> {
    if program.theorems.is_empty() {
        return Err("add a law or an output contract to export a proof".into());
    }
    let mut source = String::from(
        "From Stdlib Require Import ZArith Lia Classes.DecidableClass.\nOpen Scope Z_scope.\n\n",
    );
    let mut measured = Vec::new();
    for f in &program.functions {
        if matches!(f.recursion, Recursion::Measured(_)) {
            measured.push(format!("f_{}", f.name));
        }
    }
    if !measured.is_empty() {
        source.push_str(
            r#"From Stdlib Require Import Recdef.
Ltac check_decrease :=
  intros; cbn [decide Decidable_witness Z.Decidable_eq_Z Bool.Decidable_eq_bool] in *;
  repeat match goal with
  | H : orb _ _ = false |- _ => apply Bool.orb_false_iff in H; destruct H
  | H : andb _ _ = true |- _ => apply Bool.andb_true_iff in H; destruct H
  | H : orb _ _ = true |- _ => apply Bool.orb_true_iff in H; destruct H
  | H : andb _ _ = false |- _ => apply Bool.andb_false_iff in H; destruct H
  | H : negb _ = _ |- _ => apply Bool.negb_true_iff in H || apply Bool.negb_false_iff in H
  end; lia.
"#,
        );
    }
    let mut functions = Rocq.definitions(program, &mut source)?;
    functions.retain(|name| !measured.contains(name));
    let mut hints = if functions.is_empty() {
        String::new()
    } else {
        format!(
            "  all: cbv beta iota zeta delta [{}] in *.\n",
            functions.join(" ")
        )
    };
    if !measured.is_empty() {
        // Compute closed calls directly. For a known count with symbolic data,
        // reduce just the branch test and leave the arithmetic for nia.
        hints.push_str("  all: try solve [vm_compute; reflexivity].\n");
        source.push_str(
            r#"Ltac measured_step equation :=
  rewrite equation at 1; cbv beta iota zeta;
  lazymatch goal with
  | |- context[if ?b then _ else _] =>
    let value := eval cbv in b in
    lazymatch value with
    | true => change b with true
    | false => change b with false
    end
  end;
"#,
        );
        if functions.is_empty() {
            source.push_str("  cbv beta iota zeta.\n");
        } else {
            writeln!(source, "  cbv beta iota zeta delta [{}].", functions.join(" ")).unwrap();
        }
        // Keep unfolding bounded even for nested or symbolic branches.
        hints.push_str("  all: try solve [do 24 (first [");
        for name in &measured {
            write!(hints, "measured_step {name}_equation | ").unwrap();
        }
        hints.push_str("solve_scalar]); solve_scalar].\n");
        for name in &measured {
            writeln!(hints, "  all: try rewrite {name}_equation at 1.").unwrap();
        }
    }
    if functions.is_empty() {
        source.push_str("Ltac reduce_program := idtac.\n");
    } else {
        writeln!(
            source,
            "Ltac reduce_program := cbn [{}] in *.",
            functions.join(" ")
        )
        .unwrap();
    }
    source.push_str(
        r#"
Ltac solve_scalar :=
  cbn [decide Decidable_witness Z.Decidable_eq_Z Bool.Decidable_eq_bool] in *;
  repeat match goal with
  | |- context[if ?b then _ else _] => destruct b eqn:?
  | H : context[if ?b then _ else _] |- _ => destruct b eqn:?
  end;
  reduce_program; try assumption; try reflexivity; try congruence; nia.
"#,
    );
    if program
        .theorems
        .iter()
        .any(|law| has_boolean_callback(program, law))
    {
        // Give arithmetic one unknown per distinct callback result. Replacing
        // equal calls throughout the context preserves their shared value.
        source.push_str(
            r#"
Lemma callback_as_test (b : bool) : b = Z.eqb (Z.b2z b) 1.
Proof. destruct b; reflexivity. Qed.

Ltac callback_head f :=
  lazymatch f with
  | ?g ?x => callback_head g
  | _ => is_var f
  end.
Ltac abstract_callback call :=
  let t := type of call in unify t bool; callback_head call;
  rewrite (callback_as_test call) in *;
  let n := fresh "choice" in let e := fresh in
  remember (Z.b2z call) as n eqn:e in *; clear e.
Ltac abstract_callbacks :=
  repeat match goal with
  | |- context[?f ?x] => abstract_callback (f x)
  | H : context[?f ?x] |- _ => abstract_callback (f x)
  end.
"#,
        );
    }
    if !program.types.is_empty() {
        source.push_str(
            r#"
From Stdlib Require Import Btauto.
Ltac solve_branch :=
  reduce_program; try solve [solve_scalar];
  repeat match goal with H : _ = _ |- _ => rewrite H; clear H end;
  reduce_program; try solve [solve_scalar]; btauto.
"#,
        );
    }
    for f in program.functions.iter().filter(|f| f.is_recursive()) {
        writeln!(source, "Print Assumptions f_{}.", f.name).unwrap();
    }
    for (law, term) in program.theorems.iter().zip(proofs) {
        source.push_str(&theorem(program, law, term, &functions, &hints)?);
    }
    Ok(source)
}

pub(super) fn emit(program: &Program, proofs: &[ProofTerm]) -> Result<(), String> {
    let source = compile(program, proofs)?;
    print!("{source}");
    Ok(())
}
