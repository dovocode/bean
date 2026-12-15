----------------------------- MODULE Peterson -----------------------------
EXTENDS Integers

CONSTANT LeftYieldsTo
VARIABLES pc, turn

Init == /\ pc = <<"idle", "idle">>
        /\ turn = 1

Step(p) ==
  LET other == 3 - p IN
  CASE pc[p] = "idle" ->
         /\ pc' = [pc EXCEPT ![p] = "requesting"]
         /\ UNCHANGED turn
    [] pc[p] = "requesting" ->
         /\ turn' = IF p = 1 THEN LeftYieldsTo ELSE other
         /\ pc' = [pc EXCEPT ![p] = "waiting"]
    [] pc[p] = "waiting" ->
         /\ pc' = [pc EXCEPT ![p] = IF pc[other] = "idle" THEN "inside" ELSE "checking turn"]
         /\ UNCHANGED turn
    [] pc[p] = "checking turn" ->
         /\ pc' = [pc EXCEPT ![p] = IF turn = p THEN "inside" ELSE "waiting"]
         /\ UNCHANGED turn
    [] pc[p] = "inside" ->
         /\ pc' = [pc EXCEPT ![p] = "idle"]
         /\ UNCHANGED turn

Next == \E p \in 1..2 : Step(p)
MutualExclusion == ~(pc[1] = "inside" /\ pc[2] = "inside")
=============================================================================
