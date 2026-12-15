use super::{identifier, native::Checker, Certificate, Line};

// Keep expressions on one line. Only names, ordinary application, binders,
// arithmetic and logical operators belong here. Commands and tactics are
// generated separately, never copied from the source.
pub(super) fn expression(source: &str) -> Result<String, String> {
    let source = source.trim();
    if source.is_empty()
        || source.contains("--")
        || source.contains(":=")
        || !source
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || " _.:(),+-*<>=!".contains(c))
    {
        return Err(format!("invalid theory expression '{source}'"));
    }
    for word in source.split(|c: char| !c.is_ascii_alphanumeric() && c != '_') {
        if matches!(
            word,
            "by" | "sorry" | "sorryAx" | "admit" | "axiom" | "unsafe" | "where" | "native_decide"
        ) {
            return Err(format!("'{word}' is not allowed in a theory expression"));
        }
    }
    translate(source, 0)
}

// Split only outside parentheses so a binder's domain can itself depend on
// a value. Each comma introduces a new scope extending to the right.
pub(super) fn split_outer<'a>(s: &'a str, separator: &str) -> Option<(&'a str, &'a str)> {
    let mut depth = 0usize;
    for (i, c) in s.char_indices() {
        if depth == 0 && s[i..].starts_with(separator) {
            return Some((&s[..i], &s[i + separator.len()..]));
        }
        match c {
            '(' => depth += 1,
            ')' => depth = depth.saturating_sub(1),
            _ => {}
        }
    }
    None
}

fn translate(source: &str, depth: usize) -> Result<String, String> {
    if depth > 128 || source.is_empty() {
        return Err("expected a nonempty expression with at most 128 nested terms".into());
    }
    if let Some(rest) = source.strip_prefix("over time ") {
        let (clock, formula) = rest
            .split_once(':')
            .ok_or("expected 'over time t: CONDITION'")?;
        identifier(clock.trim())?;
        let formula = crate::parser::stream_formula(formula)?;
        return over_time(&formula, clock.trim(), "0", depth + 1);
    }
    let inner = |s: &str| translate(s.trim(), depth + 1);
    for (prefix, quantifier) in [
        ("for every ", "∀"),
        ("there is ", "∃"),
        ("pair ", "Sigma"),
        ("fun ", "fun"),
    ] {
        if let Some(rest) = source.strip_prefix(prefix) {
            let separator = if quantifier == "fun" { "=>" } else { "," };
            let (binding, body) = split_outer(rest, separator)
                .ok_or_else(|| format!("expected '{separator}' after the binder in '{source}'"))?;
            if quantifier == "fun" && !binding.contains(':') {
                identifier(binding.trim())?;
                return Ok(format!("(fun ({} : _) => {})", binding.trim(), inner(body)?));
            }
            let (name, domain) = binding.split_once(':').ok_or("expected 'name: type'")?;
            identifier(name.trim())?;
            let arg = format!("({} : {})", name.trim(), inner(domain)?);
            let body = inner(body)?;
            return Ok(match quantifier {
                "Sigma" => format!("(Sigma (fun {arg} => {body}))"),
                "fun" => format!("(fun {arg} => {body})"),
                _ => format!("({quantifier} {arg}, {body})"),
            });
        }
    }
    if let Some(rest) = source.strip_prefix("pack ") {
        let (key, value) = split_outer(rest, " with ").ok_or("expected 'pack KEY with VALUE'")?;
        return Ok(format!("⟨{}, {}⟩", inner(key)?, inner(value)?));
    }
    if let Some(call) = source.strip_prefix("explicit ") {
        let (id, args) = call
            .split_once(' ')
            .ok_or("expected 'explicit NAME ARGUMENTS'")?;
        identifier(id)?;
        return Ok(format!("@{id} {}", inner(args)?));
    }
    let mut text = String::new();
    let mut remaining = source;
    while let Some((before, rest)) = remaining.split_once('(') {
        let (term, tail) = split_outer(rest, ")").ok_or("missing ')' in theory expression")?;
        text.push_str(before);
        text.push('(');
        text.push_str(&inner(term)?);
        text.push(')');
        remaining = tail;
    }
    if remaining.contains(')') {
        return Err("unexpected ')' in theory expression".into());
    }
    text.push_str(remaining);
    Ok(text
        .replace(" explicit ", " @")
        .replace(" is at least ", " ≥ ")
        .replace(" is at most ", " ≤ ")
        .replace(" is greater than ", " > ")
        .replace(" is less than ", " < ")
        .replace(" is not ", " ≠ ")
        .replace(" is ", " = ")
        .replace(" implies ", " → ")
        .replace(" and ", " ∧ ")
        .replace(" or ", " ∨ ")
        .replace("->", "→")
        .replace("==", "=")
        .replace("!=", "≠"))
}

// Interpret the same temporal syntax over arbitrary streams indexed by Nat.
// Each new time ranges over the suffix beginning at the current instant.
fn over_time(
    formula: &crate::model::Temporal<String>,
    clock: &str,
    now: &str,
    depth: usize,
) -> Result<String, String> {
    use crate::model::Temporal::*;
    let at = |f, time: &str| over_time(f, clock, time, depth + 1);
    let later = format!("_time{depth}");
    let step = format!("_step{depth}");
    Ok(match formula {
        Atom(predicate) => {
            let term = translate(predicate, depth + 1)?;
            format!("((fun {clock} : Nat => {term}) {now})")
        }
        Implies(a, b) => format!("({} → {})", at(a, now)?, at(b, now)?),
        Not(f) => format!("(¬ {})", at(f, now)?),
        And(a, b) => format!("({} ∧ {})", at(a, now)?, at(b, now)?),
        Or(a, b) => format!("({} ∨ {})", at(a, now)?, at(b, now)?),
        Next(f) => at(f, &format!("({now} + 1)"))?,
        Always(f) => format!("(∀ {later} : Nat, {now} ≤ {later} → {})", at(f, &later)?),
        Eventually(f) => format!("(∃ {later} : Nat, {now} ≤ {later} ∧ {})", at(f, &later)?),
        Until(a, b) => {
            let end = at(b, &later)?;
            let before = at(a, &step)?;
            format!(
                "(∃ {later} : Nat, {now} ≤ {later} ∧ {end} ∧ \
                (∀ {step} : Nat, {now} ≤ {step} → {step} < {later} → {before}))"
            )
        }
        Unless(a, b) => {
            let stop = at(b, &step)?;
            let holds = at(a, &later)?;
            format!(
                "(∀ {later} : Nat, {now} ≤ {later} → \
                (∀ {step} : Nat, {now} ≤ {step} → {step} ≤ {later} → ¬ {stop}) → {holds})"
            )
        }
    })
}

pub(super) fn tactic(text: &str) -> Result<String, String> {
    if let Some((x, f)) = super::tactics::induction_step(text) {
        return Ok(format!("induction {x} <;> simp only [{f}] <;> grind"));
    }
    let simple = match text {
        "construct" | "both" => "constructor",
        "left" => "left",
        "right" => "right",
        "decide" => "decide",
        "solve" => "grind",
        "simplify all" => "simp_all",
        "split branches" => "split",
        "symmetry" => "symm",
        "prove false" => "exfalso",
        "congruence" => "congr 1",
        "by definition" => "rfl",
        "arithmetic" => "omega",
        "simplify" => "simp",
        "assumption" => "assumption",
        "contradiction" => "contradiction",
        "?" => "skip",
        "fail" => "fail",
        _ => "",
    };
    if !simple.is_empty() {
        return Ok(simple.into());
    }
    if let Some(term) = text.strip_prefix("transitivity ") {
        return Ok(format!("apply Eq.trans (b := {})", expression(term)?));
    }
    if let Some(term) = text.strip_prefix("choose through ") {
        return Ok(format!("apply «bean.through» ({})", expression(term)?));
    }
    if let Some(term) = text.strip_prefix("choose using ") {
        return Ok(format!("apply «bean.choose» ({})", expression(term)?));
    }
    if let Some(term) = text.strip_prefix("choose ") {
        return Ok(format!("refine ⟨{}, ?_⟩", expression(term)?));
    }
    if let Some(rest) = text.strip_prefix("take apart ") {
        let (proof, names) = rest
            .split_once(" as ")
            .ok_or("expected 'take apart PROOF as NAMES'")?;
        let names: Vec<_> = names.split_whitespace().collect();
        for name in &names {
            identifier(name)?;
        }
        if let [left, "or", right] = names.as_slice() {
            return Ok(format!(
                "refine Or.elim ({}) (fun {left} => ?_) (fun {right} => ?_)",
                expression(proof)?
            ));
        }
        return Ok(format!(
            "obtain ⟨{}⟩ := {}",
            names.join(", "),
            expression(proof)?
        ));
    }
    if let Some(rest) = text.strip_prefix("consider ") {
        let (condition, name) = rest
            .rsplit_once(" as ")
            .ok_or("expected 'consider CONDITION as NAME'")?;
        identifier(name)?;
        return Ok(format!("by_cases {name} : {}", expression(condition)?));
    }
    for (prefix, command) in [
        ("by contradiction as ", "apply Classical.byContradiction <;> intro"),
        ("use ", "exact"),
        ("apply ", "apply"),
        ("compare at ", "funext"),
        ("unfold ", "unfold"),
        ("specialize ", "specialize"),
        ("show ", "show"),
        ("change to ", "change"),
        ("introduce ", "intro"),
        ("generalize ", "revert"),
        ("substitute ", "subst"),
        ("clear ", "clear"),
        ("induct on ", "induction"),
        ("split on ", "cases"),
    ] {
        if let Some(value) = text.strip_prefix(prefix) {
            return Ok(format!("{command} {}", expression(value)?));
        }
    }
    if let Some(names) = text.strip_prefix("simplify using ") {
        let terms: Vec<_> = names
            .split_whitespace()
            .map(expression)
            .collect::<Result<_, _>>()?;
        return Ok(format!("simp [{}]", terms.join(", ")));
    }
    if let Some(value) = text.strip_prefix("rewrite ") {
        let (direction, lemma) = value
            .strip_prefix("backwards ")
            .map_or(("", value), |lemma| ("← ", lemma));
        let (lemma, at) = match lemma.rsplit_once(" in ") {
            Some((lemma, name)) => {
                identifier(name)?;
                (lemma, format!(" at {name}"))
            }
            None => (lemma, String::new()),
        };
        // Lean's rw also tries reflexivity. Bean checks that as a separate step.
        return Ok(format!("rewrite [{direction}{}]{at}", expression(lemma)?));
    }
    if let Some(value) = text.strip_prefix("coinduct with ") {
        let (name, rest) = value
            .split_once(" keeping ")
            .ok_or("expected 'keeping NAME where CONDITION'")?;
        let (var, condition) = rest
            .split_once(" where ")
            .ok_or("missing coinduction condition")?;
        identifier(name)?;
        for state in var.split_whitespace() {
            identifier(state)?;
        }
        return Ok(format!(
            "apply {name}.coinduct (fun {var} => {})",
            expression(condition)?
        ));
    }
    Err(format!(
        "unknown proof step '{text}'. Try 'apply', 'use', 'rewrite' or 'arithmetic'"
    ))
}

fn binder(text: &str) -> Result<String, String> {
    let (var, ty) = text.split_once(':').ok_or("expected 'name: type'")?;
    identifier(var.trim())?;
    Ok(format!(" ({} : {})", var.trim(), expression(ty)?))
}

fn implicit_binder(line: &Line<'_>) -> Result<String, String> {
    let (x, domain) = line.after(4, "infer ")?.split_once(':').ok_or("expected name: type")?;
    identifier(x.trim())?;
    Ok(format!(" {{{} : {}}}", x.trim(), expression(domain)?))
}

fn function(name: &str, body: &[Line<'_>], checker: &Checker) -> Result<String, String> {
    identifier(name)?;
    let mut lean = format!("def {name}");
    let mut lines = body.iter().peekable();
    while let Some(line) = lines.next_if(|l| l.text.starts_with("infer ")) {
        lean.push_str(&implicit_binder(line)?);
    }
    while let Some(line) = lines.next_if(|l| l.text.starts_with("takes ")) {
        lean.push_str(&binder(line.after(4, "takes ")?)?);
    }
    let (Some(result), Some(value)) = (lines.next(), lines.next()) else {
        return Err(format!("function '{name}' needs a result type and a value"));
    };
    let ty = expression(result.after(4, "returns ")?)?;
    let value = value.after(4, "")?;
    let Some(subject) = value.strip_prefix("match ") else {
        if let Some(extra) = lines.next() {
            return Err(format!(
                "line {}: expected a single return value",
                extra.number
            ));
        }
        let value = checker.explicit_value(name, None).unwrap_or(expression(value)?);
        return Ok(format!("{lean} : {ty} := {value}"));
    };
    identifier(subject)?;
    if lines.len() == 0 {
        return Err(format!("give at least one branch for 'match {subject}'"));
    }
    lean.push_str(&format!(" : {ty} :=\n  match {subject} with"));
    for line in lines {
        let (pattern, term) = line.after(6, "")?.split_once(" => ").ok_or_else(|| {
            format!(
                "line {}: expected 'Constructor fields => value'",
                line.number
            )
        })?;
        let (tag, mut fields) = super::pattern_parts(pattern)?;
        let pattern = match tag {
            "zero" => "Nat.zero".into(),
            "succ" => format!("Nat.succ {}", fields.next().ok_or("missing predecessor")?),
            _ => expression(pattern)?,
        };
        let value = checker
            .explicit_value(name, Some(tag))
            .unwrap_or(expression(term)?);
        lean.push_str(&format!("\n  | {pattern} => {value}"));
    }
    Ok(lean)
}

fn steps(
    lean: &mut String,
    mut lines: &[Line<'_>],
    indent: usize,
    show: bool,
) -> Result<(), String> {
    let spaces = " ".repeat(indent - 2);
    while let Some((line, rest)) = lines.split_first() {
        let text = line.after(indent, "")?;
        lines = rest;
        if super::starts_proof_block(text) {
            let end = rest
                .iter()
                .position(|l| l.indent <= indent)
                .unwrap_or(rest.len());
            if end == 0 {
                return Err(format!(
                    "line {}: add a proof step under this case or intermediate claim",
                    line.number
                ));
            }
            if matches!(text, "first that works" | "first that applies") {
                lean.push_str(&format!("\n{spaces}first"));
                for proof in super::tactics::attempts(&rest[..end], indent + 2)? {
                    if text == "first that works" {
                        lean.push_str(&format!("\n{spaces}|"));
                        steps(lean, proof, indent + 4, show)?;
                        lean.push_str(&format!("\n{spaces}    done"));
                    } else {
                        // Later steps of an attempt must not reach goals outside it.
                        lean.push_str(&format!("\n{spaces}| focus"));
                        steps(lean, proof, indent + 4, show)?;
                    }
                }
                lines = &rest[end..];
                continue;
            } else if text == "try" {
                return Err("use 'try' under 'first that works' or 'first that applies'".into());
            } else if text == "if possible" {
                lean.push_str(&format!("\n{spaces}try focus"));
            } else if text == "all goals" {
                lean.push_str(&format!("\n{spaces}all_goals"));
            } else if let Some(names) = text.strip_prefix("case ") {
                lean.push_str(&format!("\n{spaces}case {} =>", expression(names)?));
            } else {
                let (kind, header) = text.split_once(' ').ok_or("missing claim")?;
                let (name, claim) = header.split_once(':').ok_or("expected NAME: CLAIM")?;
                identifier(name.trim())?;
                let proof = if kind == "have" { ":= by" } else { "by" };
                lean.push_str(&format!(
                    "\n{spaces}{kind} {} : {} {proof}",
                    name.trim(),
                    expression(claim)?
                ));
            }
            steps(lean, &rest[..end], indent + 2, show)?;
            lines = &rest[end..];
        } else {
            if show {
                lean.push_str(&format!("\n{spaces}trace_state"));
            }
            let step = tactic(text).map_err(|e| format!("line {}: {e}", line.number))?;
            lean.push_str(&format!("\n{spaces}{step}"));
        }
    }
    Ok(())
}

fn law(name: &str, body: &[Line<'_>], checker: &Checker) -> Result<String, String> {
    identifier(name)?;
    let mut lean = format!("theorem {name}");
    let mut lines = body.iter();
    let claim = loop {
        let line = lines
            .next()
            .ok_or_else(|| format!("law '{name}' needs a 'then' claim"))?;
        let text = line.after(4, "")?;
        if let Some(claim) = text.strip_prefix("then ") {
            let params = body.len() - lines.len() - 1;
            break checker.explicit_claim(name, params).unwrap_or(expression(claim)?);
        }
        if text.starts_with("infer ") {
            lean.push_str(&implicit_binder(line)?);
            continue;
        }
        let param = text
            .strip_prefix("for any ")
            .or_else(|| text.strip_prefix("given "))
            .ok_or_else(|| {
                format!(
                    "line {}: expected 'for any', 'given' or 'then'",
                    line.number
                )
            })?;
        lean.push_str(&binder(param)?);
    };
    lean.push_str(&format!(" : {claim} := by"));
    if lines.len() == 0 {
        lean.push_str("\n  skip");
    }
    if let Some((x, upper)) = checker.arithmetic_split(name, lines.as_slice()) {
        let lower = upper + 1;
        lean.push_str(&format!("
  first
  | by_cases beanBound : {x} ≤ {upper}
    · have := Nat.mul_le_mul_right {x} beanBound
      omega
    · have beanLower : {lower} ≤ {x} := by omega
      have := Nat.mul_le_mul_right {x} beanLower
      omega
  | grind"));
    } else if let Some((x, y, upper)) = checker.product_split(name, lines.as_slice()) {
        let count = upper + 1;
        let split = |factor: &str| format!("by_cases beanSmall_{factor} : {factor} ≤ {upper}
    · iterate {count}
        cases {factor}
        · omega
        rename_i {factor}
      omega");
        lean.push_str(&format!("
  first
  | {}
    {}
    have := Nat.mul_le_mul (show {count} ≤ {x} by omega) (show {count} ≤ {y} by omega)
    omega
  | grind", split(x), split(y)));
    } else if let Some(script) = checker.lean_ratio(name, lines.as_slice()) {
        lean.push_str(&script);
    } else if let Some(script) = checker.lean_remainders(name, lines.as_slice()) {
        lean.push_str(&script);
    } else if let Some(hints) = checker.square_hints(name, lines.as_slice(), |x| {
        Some(format!("({x} : Int)"))
    }) {
        for (i, hint) in hints.iter().enumerate() {
            lean.push_str(&format!("\n  have beanSquare{i} := Int.sq_nonneg ({hint})"));
        }
        lean.push_str("\n  grind");
    } else if let Some(orders) = checker.ordered_law(name, lines.as_slice()) {
        let cases = orders.map(|[x, y, z]| format!("({x} ≤ {y} ∧ {y} ≤ {z})")).join(" ∨ ");
        let branches = ["⟨beanLow, beanHigh⟩"; 6].join(" | ");
        lean.push_str(&format!("
  have beanOrder : {cases} := by omega
  rcases beanOrder with {branches}
  all_goals
    obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le beanHigh
    obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le beanLow
    grind"));
    } else {
        steps(&mut lean, lines.as_slice(), 4, false)?;
    }
    Ok(lean)
}

pub(super) fn compile(lines: &[Line<'_>], checker: &Checker) -> Result<Certificate, String> {
    let cert = declarations(lines, checker)?;
    if cert.laws.is_empty() {
        return Err("add a law to check".into());
    }
    Ok(cert)
}

fn declarations(mut lines: &[Line<'_>], checker: &Checker) -> Result<Certificate, String> {
    // Keep constructor indices explicit so patterns and case binders match Bean.
    let mut lean = String::from("set_option autoImplicit false\nset_option inductive.autoPromoteIndices false\n");
    if lines.iter().any(|l| l.text.starts_with("choose through ")) {
        lean.push_str("
private theorem «bean.through» {A : Sort _} {B : Sort _} {P : B → Prop} (f : A → B)
    (inner : ∃ a, P (f a)) : ∃ b, P b := by
  obtain ⟨a, h⟩ := inner
  exact ⟨f a, h⟩

");
    }
    if lines.iter().any(|l| l.text.starts_with("choose using ")) {
        lean.push_str("
private theorem «bean.choose» {A : Sort _} {B : Sort _} {P : B → Prop} (f : A → B)
    (all : ∀ a, P (f a)) (someA : Nonempty A) : ∃ b, P b := by
  obtain ⟨a⟩ := someA
  exact ⟨f a, all a⟩

");
    }
    let mut laws = Vec::new();
    while let Some((header, rest)) = lines.split_first() {
        let end = rest
            .iter()
            .position(|line| line.indent <= 2)
            .unwrap_or(rest.len());
        let (body, remaining) = rest.split_at(end);
        lines = remaining;
        let text = header.after(2, "")?;
        if let Some(name) = text.strip_prefix("universe ") {
            identifier(name)?;
            if !body.is_empty() {
                return Err("universe declarations only take a name".into());
            }
            lean.push_str(&format!("universe {name}"));
        } else if let Some(name) = text.strip_prefix("function ") {
            lean.push_str(&function(name, body, checker)?);
        } else if let Some(name) = text.strip_prefix("law ") {
            lean.push_str(&law(name, body, checker)?);
            laws.push(name.to_owned());
        } else {
            let (category, signature) = text.split_once(' ').ok_or("missing declaration name")?;
            let keyword = match category {
                "data" | "proposition" => "inductive",
                "coinductive" => "coinductive",
                _ => {
                    return Err(format!(
                    "line {}: expected universe, data, proposition, coinductive, function or law",
                    header.number
                ))
                }
            };
            if body.is_empty() || !signature.contains(':') {
                return Err(format!(
                    "line {}: give the type and at least one constructor",
                    header.number
                ));
            }
            if category != "data" && !signature.trim_end_matches(')').ends_with("Prop") {
                return Err("a proposition must end in Prop".into());
            }
            lean.push_str(&format!("{keyword} {} where", expression(signature)?));
            for line in body {
                lean.push_str(&format!("\n  | {}", expression(line.after(4, "")?)?));
            }
        }
        lean.push_str("\n\n");
    }
    Ok(Certificate {
        details: Vec::new(),
        lean,
        summary: format!(
            "{} {}",
            laws.len(),
            if laws.len() == 1 { "law" } else { "laws" }
        ),
        laws,
    })
}
