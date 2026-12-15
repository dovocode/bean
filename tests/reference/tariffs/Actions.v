From Ltac2 Require Import Ltac2 Control Constr List Int.
Ltac2 choose () := first [ fail | exact 14 ].
Definition cost : nat. Proof. choose (). Defined.
Example cost_checked : cost = 14. Proof. reflexivity. Qed.
Print Assumptions cost_checked.
