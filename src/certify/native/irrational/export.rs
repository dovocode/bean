//! Rebuild a two-input ratio proof by strong induction on the sum.
//! Both external checkers verify the remainder split and the decrease.
use super::*;

struct Ratio<'a> {
    inputs: [&'a str; 2],
    prime: u64,
    equation: String,
    operations: Vec<(&'static str, String, String)>,
}

impl Checker {
    fn ratio(&self, law: &str, steps: &[Line<'_>]) -> Option<Ratio<'_>> {
        let mut target = self.arithmetic_law(law, steps)?;
        let mut ctx = Context::default();
        let mut inputs = vec![];
        while let Bind(All, x, ty, body) = target {
            if **ty == name("Nat") {
                inputs.push(x.as_str());
            }
            ctx.0.push((x.clone(), *ty.clone()));
            target = body;
        }
        let [a, b] = inputs.try_into().ok()?;
        let Op('≠', lhs, rhs) = target else {
            return None;
        };
        let prime = obstruction(&ctx, ctx.0.len(), lhs, rhs)?;
        // External proofs enumerate the full square of remainders.
        if prime > 7 {
            return None;
        }
        let names = vec![(a.to_owned(), name("x")), (b.to_owned(), name("y"))];
        let mut operations = vec![];
        let mut side = |t| {
            modular::expression(
                &instantiate(t, &names),
                |x| Some(x.into()),
                &mut operations,
                prime,
            )
        };
        let equation = format!("{} = {}", side(lhs)?, side(rhs)?);
        operations.reverse();
        Some(Ratio {
            inputs: [a, b],
            prime,
            equation,
            operations,
        })
    }

    pub(in crate::certify) fn lean_ratio(&self, law: &str, steps: &[Line<'_>]) -> Option<String> {
        let Ratio {
            inputs: [first, second],
            prime: p,
            equation,
            operations,
        } = self.ratio(law, steps)?;
        let split = |x| {
            (0..p)
                .map(|i| format!("{x} % {p} = {i}"))
                .collect::<Vec<_>>()
                .join(" ∨ ")
        };
        let hx = split("x");
        let hy = split("y");
        let xs = vec!["hx"; p as usize].join(" | ");
        let ys = vec!["hy"; p as usize].join(" | ");
        let rewrites = operations
            .iter()
            .map(|(rule, a, b)| format!("Nat.{rule} {a} {b}"))
            .collect::<Vec<_>>()
            .join(", ");
        Some(format!("
  have beanZero : ∀ (n x y : Nat), x + y = n → {equation} → x = 0 ∧ y = 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x y h e
      by_cases hn : n = 0
      · omega
      have rem := congrArg (fun t : Nat => t % {p}) e
      rw [{rewrites}] at rem
      have hxy : x % {p} = 0 ∧ y % {p} = 0 := by
        have hx : {hx} := by omega
        have hy : {hy} := by omega
        rcases hx with {xs} <;> rcases hy with {ys} <;> simp only [hx, hy] at rem ⊢ <;> first | contradiction | decide
      obtain ⟨a, ha⟩ : ∃ a : Nat, x = {p}*a := ⟨x / {p}, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b : Nat, y = {p}*b := ⟨y / {p}, by omega⟩
      have := ih (a + b) (by omega) a b rfl (by subst x y; grind)
      omega
  intro beanEq
  have := beanZero ({first} + {second}) {first} {second} rfl beanEq
  omega"))
    }

    pub(in crate::certify::native) fn rocq_ratio(
        &self,
        law: &str,
        steps: &[Line<'_>],
    ) -> Option<String> {
        let Ratio {
            inputs: [first, second],
            prime: p,
            equation,
            operations,
        } = self.ratio(law, steps)?;
        let first = rocq::ident(first).ok()?;
        let second = rocq::ident(second).ok()?;
        let rewrites = operations
            .iter()
            .map(|(rule, a, b)| {
                let rule = if *rule == "add_mod" {
                    "add_mod"
                } else {
                    "mul_mod"
                };
                format!("(Nat.Div0.{rule} {a} {b} {p})")
            })
            .collect::<Vec<_>>()
            .join(", ");
        Some(format!(
            r"  assert (zero : forall (n x y : nat), x + y = n -> {equation} -> x = 0 /\ y = 0).
  {{ clear. induction n as [n ih] using lt_wf_ind.
    intros x y h e. destruct (Nat.eq_dec n 0) as [|hn]; [lia|].
    assert (hxy : x mod {p} = 0 /\ y mod {p} = 0).
    {{ apply (f_equal (fun t => t mod {p})) in e.
      rewrite {rewrites} in e.
      pose proof (Nat.mod_upper_bound x {p} ltac:(lia)).
      pose proof (Nat.mod_upper_bound y {p} ltac:(lia)).
      remember (x mod {p}) as a. remember (y mod {p}) as b.
      do {p} (destruct a as [|a]; [do {p} (destruct b as [|b]; [simpl in *; lia|]); lia |]); lia. }}
    pose proof (Nat.div_mod x {p} ltac:(lia)).
    pose proof (Nat.div_mod y {p} ltac:(lia)).
    remember (x / {p}) as a. remember (y / {p}) as b.
    assert (xa : x = {p}*a) by lia. assert (yb : y = {p}*b) by lia.
    rewrite xa, yb in e.
    specialize (ih (a+b) ltac:(lia) a b eq_refl ltac:(nia)). lia.
  }}
  repeat rewrite beanAdd_eq. intro e. specialize (zero ({first}+{second}) {first} {second} eq_refl e). lia.
"
        ))
    }
}
