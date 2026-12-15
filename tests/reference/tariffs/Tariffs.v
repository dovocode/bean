From Stdlib Require Import Arith Extraction ExtrOcamlNatInt.
From Corelib Require Import ssreflect.

(** The same receipt using two local fee schedules. *)
Inductive parcel := single (value : nat) | group (left right : parcel).
Fixpoint price p :=
  match p with
  | single n => n
  | group a b => price a + price b
  end.

Definition parcel_eq : forall a b : parcel, {a = b} + {a <> b}.
Proof. decide equality. apply Nat.eq_dec. Defined.

Module Type Rate.
  Parameter fee : nat.
End Rate.
Module Small <: Rate. Definition fee := 2. End Small.
Module Large <: Rate. Definition fee := 3. End Large.
Module Type Quote.
  Parameter total : parcel -> nat.
End Quote.
Module Make (R : Rate) : Quote.
  Definition hidden := R.fee.
  Definition total p := price p + hidden.
End Make.
Module A := Make Small.
Module B := Make Large.
Fail Check A.hidden.

Declare Scope first_scope.
Declare Scope second_scope.
Delimit Scope first_scope with first.
Delimit Scope second_scope with second.
Notation "'bill' p" := (A.total p) (at level 20) : first_scope.
Notation "'bill' p" := (B.total p) (at level 20) : second_scope.
Definition standard (p : parcel) := (bill p)%first.
Definition express (p : parcel) := (bill p)%second.

Section EqualFees.
  Variable offer : parcel -> nat.
  Hypothesis price_only : forall a b, price a = price b -> offer a = offer b.
  Theorem same : forall a b, price a = price b -> offer a = offer b.
  Proof. move=> a b /price_only. by []. Qed.
End EqualFees.

Class Active (p : parcel) := approved : True.
Section Demo.
  Local Instance available : Active (single 7) := I.
  Goal Active (single 7). Proof. typeclasses eauto. Qed.
End Demo.
Goal Active (single 7). Proof. Fail typeclasses eauto. exact I. Qed.

Set Ltac Profiling.
Goal price (group (single 5) (single 7)) = 12.
Proof. reflexivity. Qed.
Show Ltac Profile.
Unset Ltac Profiling.
Set Extraction Output Directory ".".
Extraction "quotes.ml" standard express same.
