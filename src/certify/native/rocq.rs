//! Translate checked theory signatures and replayed proof steps. Only emit a
//! complete file, so an unsupported declaration cannot silently drop a law.
use super::*;
use crate::certify::Funext;
use std::fmt::Write;

pub(super) fn ident(x: &str) -> Result<String> {
    if let Some(local) = x.strip_prefix('_') {
        identifier(local)?;
        return Ok(format!("local_{local}"));
    }
    if let Some(internal) = x.strip_prefix('#') {
        identifier(internal)?;
        return Ok(format!("internal_{internal}"));
    }
    if let Some((family, tag)) = x.split_once('.') {
        identifier(family)?;
        identifier(tag)?;
        return Ok(format!("ctor_{}_{family}_{tag}", family.len()));
    }
    identifier(x)?;
    Ok(format!("b_{x}"))
}

fn universe(t: &Term) -> Result<String> {
    match t {
        Name(x) => ident(x),
        Num(n) => Ok(format!("Set+{n}")),
        Op('+', a, b) if matches!(**b, Num(_)) => Ok(format!("{}+{b}", universe(a)?)),
        App(f, b) => {
            if let App(h, a) = &**f {
                if **h == name("max") {
                    return Ok(format!("max({},{})", universe(a)?, universe(b)?));
                }
            }
            Err("invalid universe".into())
        }
        _ => Err("invalid universe".into()),
    }
}

fn render(t: &Term) -> Result<String> {
    Ok(match t {
        Name(x) if x == "Nat" => "nat".into(),
        Name(x) if x == "Type" => "Set".into(),
        Name(x) if matches!(x.as_str(), "Prop" | "True" | "False") => x.clone(),
        Name(x) if x == "Nonempty" => "inhabited".into(),
        Name(x) if x == "Fin" => "BeanFin".into(),
        Name(x) if x == "Fin.last" => "lastFin".into(),
        Name(x) if x == "Nat.zero_le" => "Nat.le_0_l".into(),
        Name(x) => ident(x)?,
        Num(n) => n.to_string(),
        App(f, level) if **f == name("Type") => format!("Type@{{{}}}", universe(level)?),
        App(f, a) => format!("({} {})", render(f)?, render(a)?),
        Op('+', a, b) => format!("(beanAdd {} {})", render(a)?, render(b)?),
        Op(k, a, b) => {
            let symbol = match k {
                '∧' => "/\\",
                '∨' => "\\/",
                '≤' => "<=",
                '≥' => ">=",
                '≠' => "<>",
                '-' | '*' | '=' | '<' | '>' => &k.to_string(),
                _ => return Err(format!("unsupported operator {k}")),
            };
            format!("({} {symbol} {})", render(a)?, render(b)?)
        }
        Bind(All, x, a, b) if x == "_" => format!("({} -> {})", render(a)?, render(b)?),
        Bind(kind, x, a, b) => {
            let x = ident(x)?;
            let b = render(b)?;
            if *kind == Lambda && **a == name("#domain") {
                return Ok(format!("(fun {x} => {b})"));
            }
            let a = render(a)?;
            match kind {
                All => format!("(forall {x} : {a}, {b})"),
                Exists => format!("(exists {x} : {a}, {b})"),
                Lambda => format!("(fun {x} : {a} => {b})"),
                Sigma => format!("(sigT (fun {x} : {a} => {b}))"),
            }
        }
        Field(pair, i) => format!("(projT{i} {})", render(pair)?),
        Pair(a, b) => format!("(existT _ {} {})", render(a)?, render(b)?),
    })
}

fn names(s: &str) -> Result<String> {
    Ok(s.split_whitespace()
        .map(ident)
        .collect::<Result<Vec<_>>>()?
        .join(" "))
}

fn step(line: &Line<'_>, rest: &[Line<'_>]) -> Result<String> {
    let expression = |text| render(&parse(text)?);
    let s = line.text;
    if let Some((x, f)) = crate::certify::tactics::induction_step(s) {
        return Ok(format!(
            "induction {}; cbn [{}]; bean_arithmetic",
            ident(x)?,
            ident(f)?
        ));
    }
    Ok(match s {
        "by definition" => "first [reflexivity | assumption | exact I]".into(),
        "fail" => "fail".into(),
        _ if s.starts_with("by contradiction as ") => {
            // Only use double negation when the current goal is stable.
            format!(
                "match goal with |- ?P => cut (~ ~ P); [tauto | intro {}] end",
                ident(&s[20..])?
            )
        }
        "solve" | "arithmetic" | "decide" => "bean_arithmetic".into(),
        "simplify" | "simplify all" => {
            "first [reflexivity | congruence | intuition (try nia)]".into()
        }
        "both" | "construct" | "split branches" => "constructor".into(),
        "prove false" => "exfalso".into(),
        "left" | "right" | "assumption" | "symmetry" | "contradiction" => s.into(),
        "congruence" => "f_equal".into(),
        _ if s.starts_with("choose through ") => {
            format!("apply (beanThrough {})", expression(&s[15..])?)
        }
        _ if s.starts_with("choose using ") => {
            format!("apply (beanChoose {})", expression(&s[13..])?)
        }
        _ if s.starts_with("compare at ") => {
            format!(
                "apply functional_extensionality_dep; intro {}",
                ident(&s[11..])?
            )
        }
        _ if s.starts_with("consider ") => {
            let (claim, x) = s[9..].rsplit_once(" as ").ok_or("missing name")?;
            let prop = expression(claim)?;
            let x = ident(x)?;
            format!(
                r"assert ({prop} \/ ~ {prop}) as [{x} | {x}] by (repeat rewrite beanAdd_eq in *; intuition lia)"
            )
        }
        _ if s.starts_with("coinduct with ") => {
            let (id, rest) = s[14..].split_once(" keeping ").ok_or("missing invariant")?;
            let (xs, predicate) = rest.split_once(" where ").ok_or("missing condition")?;
            format!(
                "apply (co_{} (fun {} => {}))",
                ident(id)?,
                names(xs)?,
                expression(predicate)?
            )
        }
        _ if s.starts_with("simplify using ") => {
            let mut vars = s[15..].split_whitespace();
            let f = ident(vars.next().ok_or("missing definition")?)?;
            let mut rewrites = String::new();
            for x in vars {
                write!(rewrites, "try rewrite {}; ", ident(x)?).unwrap();
            }
            // cbn may keep a wrapper opaque when its argument is a variable.
            // Try explicit unfolding only if the recursive reduction failed.
            format!("first [cbn [{f}]; {rewrites}reflexivity | unfold {f}; {rewrites}reflexivity]")
        }
        _ if s.starts_with("change to ") => format!("change {}", expression(&s[10..])?),
        _ if s.starts_with("case ") => return Ok(String::new()),
        _ if s.starts_with("induct on ") || s.starts_with("split on ") => {
            let (action, x) = s.split_once(" on ").unwrap();
            let tactic = if action == "induct" {
                "induction"
            } else {
                "destruct"
            };
            let branches = rest
                .iter()
                .skip_while(|l| l.indent > line.indent)
                .filter(|l| l.indent == line.indent)
                .map_while(|l| l.text.strip_prefix("case "))
                .map(|case| names(case.split_once(' ').map_or("", |(_, xs)| xs)))
                .collect::<Result<Vec<_>>>()?;
            format!("{tactic} {} as [{}]", ident(x)?, branches.join(" | "))
        }
        _ if s.starts_with("take apart ") => {
            let (proof, vars) = s[11..]
                .split_once(" as ")
                .ok_or("expected destructuring names")?;
            let pattern = match vars.split_once(" or ") {
                Some((a, b)) => format!("{} | {}", ident(a)?, ident(b)?),
                None => names(vars)?,
            };
            format!("destruct {} as [{pattern}]", expression(proof)?)
        }
        _ if s.starts_with("rewrite ") => {
            let (value, at) = match s[8..].rsplit_once(" in ") {
                Some((value, x)) => (value, format!(" in {}", ident(x)?)),
                None => (&s[8..], String::new()),
            };
            let (dir, t) = value
                .strip_prefix("backwards ")
                .map_or(("", value), |t| ("<- ", t));
            format!("rewrite {dir}{}{at}", expression(t)?)
        }
        _ => {
            let (verb, value) = s.split_once(' ').unwrap_or((s, ""));
            match verb {
                "transitivity" => format!("transitivity {}", expression(value)?),
                "have" | "suffices" => {
                    let (x, t) = value.split_once(':').ok_or("missing hypothesis")?;
                    let action = if verb == "have" { "assert" } else { "enough" };
                    format!(
                        "{action} ({} : {})",
                        ident(x.trim())?,
                        expression(t.trim())?
                    )
                }
                "show" => format!("change {}", expression(value)?),
                "specialize" => format!("specialize {}", expression(value)?),
                "introduce" => format!("intros {}", names(value)?),
                "choose" => format!("exists {}", expression(value)?),
                "use" => format!("exact {}", expression(value)?),
                "apply" => format!("apply {}", expression(value)?),
                "clear" => format!("clear {}", ident(value)?),
                "substitute" => format!("subst {}", ident(value)?),
                "generalize" => format!("revert {}", ident(value)?),
                "unfold" => {
                    let id = ident(value)?;
                    format!("first [progress cbn [{id}] | unfold {id}]")
                }
                _ => return Err(format!("unsupported Rocq proof step '{s}'")),
            }
        }
    })
}

fn choice(line: &Line<'_>, body: &[Line<'_>]) -> Result<String> {
    if line.text == "if possible" {
        return Ok(format!("try ({})", goal_by_goal(body)?));
    }
    let mut choices = vec![];
    for attempt in crate::certify::tactics::attempts(body, line.indent + 2)? {
        let steps = goal_by_goal(attempt)?;
        choices.push(if line.text == "first that works" {
            format!("solve [{steps}]")
        } else {
            steps
        });
    }
    Ok(format!("first [{}]", choices.join(" | ")))
}

// An attempt that may leave goals has to act like Bean's steps: each step
// takes the first open goal. Ltac's "a; b" would run b on every goal of a.
fn goal_by_goal(mut lines: &[Line<'_>]) -> Result<String> {
    let mut proof = String::new();
    while let Some((line, rest)) = lines.split_first() {
        let end = rest
            .iter()
            .position(|l| l.indent <= line.indent)
            .unwrap_or(rest.len());
        let (body, next) = rest.split_at(end);
        lines = next;
        let tactic = match line.text {
            "all goals" => {
                let every = format!("({})", goal_by_goal(body)?);
                if !proof.is_empty() {
                    proof.push_str("; ");
                }
                proof.push_str(&every);
                continue;
            }
            "first that works" | "first that applies" | "if possible" => choice(line, body)?,
            _ if !body.is_empty() => {
                return Err("Rocq export needs separate steps for nested proof blocks".into())
            }
            _ => step(line, rest).map_err(|why| format!("line {}: {why}", line.number))?,
        };
        if proof.is_empty() {
            write!(proof, "({tactic})").unwrap();
        } else {
            write!(proof, "; [({tactic}) | idtac ..]").unwrap();
        }
    }
    Ok(proof)
}

// A case or intermediate proof gets its own focus, so "all goals"
// cannot consume the next case or the enclosing proof's remaining goals.
fn proof_steps(mut lines: &[Line<'_>], inline: bool) -> Result<String> {
    let mut proof = String::new();
    while let Some((line, rest)) = lines.split_first() {
        let end = rest
            .iter()
            .position(|l| l.indent <= line.indent)
            .unwrap_or(rest.len());
        let (body, next) = rest.split_at(end);
        lines = next;
        let tactic = match line.text {
            "all goals" => format!("all: ({})", proof_steps(body, true)?),
            "first that works" | "first that applies" | "if possible" => choice(line, body)?,
            _ => step(line, rest).map_err(|why| format!("line {}: {why}", line.number))?,
        };
        let nested = !body.is_empty()
            && !matches!(
                line.text,
                "all goals" | "first that works" | "first that applies" | "if possible"
            );
        if inline {
            if nested {
                return Err("Rocq export needs separate steps for nested proof blocks".into());
            }
            if !proof.is_empty() {
                proof.push_str("; ");
            }
            proof.push_str(&tactic);
        } else {
            let indent = " ".repeat(line.indent - 2);
            if !tactic.is_empty() {
                writeln!(proof, "{indent}{tactic}.").unwrap();
            }
            if nested {
                writeln!(proof, "{indent}{{\n{}{indent}}}", proof_steps(body, false)?).unwrap();
            }
        }
    }
    Ok(proof)
}

fn binders(params: &[(String, Term)]) -> Result<String> {
    let mut args = String::new();
    for (x, ty) in params {
        write!(args, " ({} : {})", ident(x)?, render(ty)?).unwrap();
    }
    Ok(args)
}

fn arguments(params: &[(String, Term)]) -> Result<String> {
    params
        .iter()
        .map(|(x, _)| ident(x))
        .collect::<Result<Vec<_>>>()
        .map(|xs| xs.join(" "))
}

impl Checker {
    fn rocq_family(&self, id: &str, out: &mut String) -> Result<()> {
        let data = &self.families[id];
        let mut ty = &self.types[id];
        for _ in &data.params {
            let Bind(All, _, _, b) = ty else {
                return Err("invalid data signature".into());
            };
            ty = b;
        }
        let family = ident(id)?;
        let params = arguments(&data.params)?;
        let applied = format!("{family} {params}");
        let kind = if data.coinductive {
            "CoInductive"
        } else {
            "Inductive"
        };
        write!(
            out,
            "\n{kind} {family}{} : {} :=",
            binders(&data.params)?,
            render(ty)?
        )
        .unwrap();
        for c in &data.constructors {
            write!(
                out,
                "\n  | {}{} : {}",
                ident(&c.tag)?,
                binders(&c.fields)?,
                applied.trim_end()
            )
            .unwrap();
            for index in &c.indices {
                write!(out, " {}", render(index)?).unwrap();
            }
        }
        out.push_str(".\n");
        if !params.is_empty() {
            for c in &data.constructors {
                writeln!(
                    out,
                    "Arguments {} {{{params}}}{}.",
                    ident(&c.tag)?,
                    " _".repeat(c.fields.len())
                )
                .unwrap();
            }
        }
        if data.coinductive {
            let ctor = &data.constructors[0];
            let (state, fields) = ctor.fields.split_at(data.index_count);
            let args = arguments(state)?;
            let vars = binders(state)?;
            let mut obligations = vec![];
            for (_, claim) in fields {
                let (head, _) = claim.args();
                obligations.push(if *head == name(id) {
                    render(&claim.sub(id, &name("Invariant")))?
                } else {
                    render(claim)?
                });
            }
            // The recursive proof is guarded by the constructor in every branch.
            writeln!(
                out,
                "Lemma co_{family} (b_Invariant : {}) :
  (forall{vars}, b_Invariant {args} -> {}) ->
  forall{vars}, b_Invariant {args} -> {family} {args}.
Proof.
  intro step. cofix again. intros {args} holds.
  specialize (step {args} holds).
  repeat match goal with H : _ /\\ _ |- _ => destruct H end.
  constructor; first [assumption | apply again; assumption].
Qed.",
                render(ty)?,
                obligations.join(" /\\ ")
            )
            .unwrap();
        }
        Ok(())
    }

    fn rocq_function(&self, id: &str) -> Result<String> {
        let f = &self.functions[id];
        let mut result = &self.types[id];
        for _ in &f.params {
            let Bind(All, _, _, body) = result else {
                return Err("invalid function signature".into());
            };
            result = body;
        }
        let header = format!("{}{}", ident(id)?, binders(&f.params)?);
        let ty = render(result)?;
        match &f.body {
            Body::Return(t) => Ok(format!("Definition {header} : {ty} := {}.", render(t)?)),
            Body::Match(i, branches) => {
                let x = ident(&f.params[*i].0)?;
                let recursive = branches.values().any(|b| b.value.contains(id));
                let mut out = if recursive {
                    format!("Fixpoint {header} {{struct {x}}}")
                } else {
                    format!("Definition {header}")
                };
                write!(out, " : {ty} :=\n  match {x} with").unwrap();
                for (tag, branch) in branches {
                    let pattern = match tag.as_str() {
                        "zero" => "O".into(),
                        "succ" => "S".into(),
                        _ => ident(tag)?,
                    };
                    write!(out, "\n  | {pattern}").unwrap();
                    for field in &branch.fields {
                        let y = if field.starts_with('#') {
                            "_".to_owned()
                        } else {
                            ident(field)?
                        };
                        write!(out, " {y}").unwrap();
                    }
                    write!(out, " => {}", render(&branch.value)?).unwrap();
                }
                Ok(format!("{out}\n  end."))
            }
        }
    }

    pub(in crate::certify) fn rocq(&self, mut lines: &[Line<'_>]) -> Result<String> {
        let mut out = String::from(
            "From Stdlib Require Import Arith Lia.
Set Universe Polymorphism.
Section BeanTheory.
Fixpoint beanAdd (x y : nat) {struct y} : nat :=
  match y with O => x | S n => S (beanAdd x n) end.
Lemma beanAdd_eq (x y : nat) : beanAdd x y = x + y.
Proof. induction y; cbn; lia. Qed.
Ltac bean_arithmetic :=
  cbn [beanAdd] in *; repeat rewrite beanAdd_eq in *; repeat rewrite Nat.add_1_r in *;
  first [solve [congruence] | solve [nia] | solve [repeat f_equal; nia]
        | solve [intuition (first [congruence | nia])]].
Definition BeanFin (n : nat) := {i : nat | i < n}.
Definition lastFin (n : nat) : BeanFin (S n) := exist _ n (Nat.lt_succ_diag_r n).
",
        );
        if lines.iter().any(|l| l.text.starts_with("choose through ")) {
            out.push_str("
Lemma beanThrough {A B : Type} (f : A -> B) {P : B -> Prop}
    (inner : exists a, P (f a)) : exists b, P b.
Proof. destruct inner as [a h]. exists (f a). exact h. Qed.
");
        }
        if lines.iter().any(|l| l.text.starts_with("choose using ")) {
            out.push_str("
Lemma beanChoose {A B : Type} (f : A -> B) {P : B -> Prop}
    (all : forall a, P (f a)) (someA : inhabited A) : exists b, P b.
Proof. destruct someA as [a]. exists (f a). apply all. Qed.
");
        }
        let compares = lines.iter().any(|line| line.text.starts_with("compare at "));
        if compares {
            match self.options.funext {
                Funext::Axiom => out.insert_str(
                    0,
                    "From Stdlib Require Import Logic.FunctionalExtensionality.\n",
                ),
                Funext::Disabled => return Err("functional extensionality disabled".into()),
                Funext::Premise => out.push_str("
(* Conditional export. End BeanTheory turns this input into an argument
   of exactly the theorems whose proofs depend on it. *)
Variable functional_extensionality_dep :
  forall {A : Type} {B : A -> Type} (f g : forall x, B x),
    (forall x, f x = g x) -> f = g.
"),
            }
        }
        while let Some((header, rest)) = lines.split_first() {
            let end = rest
                .iter()
                .position(|l| l.indent == 2)
                .unwrap_or(rest.len());
            let (body, next) = rest.split_at(end);
            lines = next;
            let (kind, id) = header.text.split_once(' ').ok_or("missing declaration")?;
            match kind {
                "universe" => writeln!(out, "Universe {}.", ident(id)?).unwrap(),
                "data" | "proposition" | "coinductive" => {
                    let name = id.split([' ', ':', '(']).next().unwrap();
                    self.rocq_family(name, &mut out)?;
                }
                "function" => writeln!(out, "\n{}", self.rocq_function(id)?).unwrap(),
                "law" => {
                    let law = ident(id)?;
                    let (params, proof) = body.split_at(
                        body.iter()
                            .position(|l| l.text.starts_with("then "))
                            .ok_or("missing claim")?,
                    );
                    let mut sig = &self.types[id];
                    let mut args = String::new();
                    for param in params {
                        let Bind(All, x, a, b) = sig else {
                            return Err("invalid law signature".into());
                        };
                        if param.text.starts_with("infer ") {
                            // The public proof script omits inferred law arguments.
                            write!(args, " {{{} : {}}}", ident(x)?, render(a)?).unwrap();
                        } else {
                            write!(args, " ({} : {})", ident(x)?, render(a)?).unwrap();
                        }
                        sig = b;
                    }
                    writeln!(out, "\nTheorem {law}{args} : {}.\nProof.", render(sig)?).unwrap();
                    if let Some((x, upper)) = self.arithmetic_split(id, &proof[1..]) {
                        let x = ident(x)?;
                        writeln!(out, "  first [destruct (le_dec {x} {upper}); bean_arithmetic | bean_arithmetic].").unwrap();
                    } else if let Some((x, y, upper)) = self.product_split(id, &proof[1..]) {
                        let (x, y, count) = (ident(x)?, ident(y)?, upper + 1);
                        writeln!(out, "  first [assert ({x} <= {upper} \\/ {y} <= {upper}) as bounds by nia; destruct bounds;
    [do {count} (destruct {x} as [|{x}]; [nia|]) | do {count} (destruct {y} as [|{y}]; [nia|])]; lia
    | bean_arithmetic].").unwrap();
                    } else if let Some(script) = self.rocq_ratio(id, &proof[1..]) {
                        out.push_str(&script);
                    } else if let Some(script) = self.rocq_remainders(id, &proof[1..]) {
                        out.push_str(&script);
                    } else if let Some(hints) = self.square_hints(id, &proof[1..], |x| {
                        Some(format!("Z.of_nat {}", ident(x).ok()?))
                    }) {
                        out.push_str("  repeat rewrite beanAdd_eq. zify.\n");
                        for hint in hints {
                            writeln!(out, "  pose proof (Z.square_nonneg ({hint})).").unwrap();
                        }
                        out.push_str("  unfold Z.square in *. nia.\n");
                    } else if let Some(orders) = self.ordered_law(id, &proof[1..]) {
                        let mut cases = vec![];
                        for [x, y, z] in orders {
                            let (x, y, z) = (ident(x)?, ident(y)?, ident(z)?);
                            cases.push(format!(r"({x} <= {y} /\ {y} <= {z})"));
                        }
                        let cases = cases.join(r" \/ ");
                        writeln!(out, "  repeat rewrite beanAdd_eq.
  assert ({cases}) as [[lo hi]|[[lo hi]|[[lo hi]|[[lo hi]|[[lo hi]|[lo hi]]]]]] by lia;
  destruct (Nat.le_exists_sub _ _ hi) as [gap [-> _]];
  destruct (Nat.le_exists_sub _ _ lo) as [gap2 [-> _]];
  nia.").unwrap();
                    } else {
                        out.push_str(&proof_steps(&proof[1..], false)?);
                    }
                    out.push_str("Qed.\n");
                }
                _ => return Err(format!("Rocq theory export does not yet support '{kind}'")),
            }
        }
        if out.contains("Z.square_nonneg") {
            out.insert_str(0, "From Stdlib Require Import ZArith.\n");
        }
        out.push_str("End BeanTheory.\n");
        for law in &self.laws {
            if compares && self.options.funext == Funext::Premise {
                writeln!(out, "Check {}.", ident(law)?).unwrap();
            }
            writeln!(out, "Print Assumptions {}.", ident(law)?).unwrap();
        }
        Ok(out)
    }
}
