Theorem add_zero : forall x : nat, exists y : nat, x + 0 = y.
Proof.
  intro x.
  exists x.
  induction x as [|x ih].
  - reflexivity.
  - simpl. rewrite ih. reflexivity.
Qed.

Theorem split : forall x : nat, exists a b : nat, a + b = x.
Proof.
  intro x.
  exists x, 0.
  induction x as [|x ih].
  - reflexivity.
  - simpl. rewrite ih. reflexivity.
Qed.
