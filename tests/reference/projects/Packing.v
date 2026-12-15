From HB Require Import structures.
From mathcomp Require Import all_ssreflect.
From elpi Require Import elpi.
Elpi Tactic pack.
Elpi Accumulate lp:{{
  solve (goal _ _ _ _ _ as G) GS :- refine {{ erefl }} G GS.
}}.
Lemma same_items (x : seq nat) : x == x.
Proof. by apply/eqP; elpi pack. Qed.
Print Assumptions same_items.
