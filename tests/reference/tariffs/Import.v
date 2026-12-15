Require Import Tariffs.
Fail Check A.hidden.
Check available.
Goal Active (single 7). Proof. Fail typeclasses eauto. exact I. Qed.
Goal forall p, (bill p)%first = A.total p. Proof. reflexivity. Qed.
Goal forall p, (bill p)%second = B.total p. Proof. reflexivity. Qed.
Print Assumptions same.
