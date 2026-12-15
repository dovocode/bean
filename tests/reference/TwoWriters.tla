----------------------------- MODULE TwoWriters ---------------------------
EXTENDS Integers
VARIABLES first, second, total, a, b
A == INSTANCE Writer WITH pc <- first, observed <- a
B == INSTANCE Writer WITH pc <- second, observed <- b
Init == first = 1 /\ second = 1 /\ total = 0 /\ a = -1 /\ b = -1
First == A!Add /\ UNCHANGED <<second, b>>
Second == B!Add /\ UNCHANGED <<first, a>>
Next == First \/ Second
vars == <<first, second, total, a, b>>
Spec == Init /\ [][Next]_vars /\ WF_vars(First) /\ WF_vars(Second)
Finished == <>(first = 0 /\ second = 0 /\ total = 2 /\ a + b = 1)
===========================================================================
