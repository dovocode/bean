--------------------------- MODULE ReadersWriters ---------------------------
EXTENDS Naturals, FiniteSets
CONSTANTS Size, Mixed
VARIABLE role
Workers == 1..Size
Init == role = [i \in Workers |-> IF i = 1 THEN "ready" ELSE "idle"]

Write(i) == /\ role[i] = "ready"
            /\ role' = [role EXCEPT ![i] = "writing"]
Finish(i) == /\ role[i] = "writing"
             /\ role' = [role EXCEPT ![i] = "ready"]
Read(i,j) == /\ role[i] = "ready" /\ role[j] = "idle"
             /\ role' = [role EXCEPT ![i] = "reading",
                                     ![j] = IF Mixed THEN "writing" ELSE "reading"]
Return(i,j) == /\ role[i] = "reading" /\ role[j] = "reading"
               /\ role' = [role EXCEPT ![i] = "ready", ![j] = "idle"]

Next == \E i \in Workers :
          Write(i) \/ Finish(i) \/ (\E j \in Workers : i # j /\ (Read(i,j) \/ Return(i,j)))

Count(state) == Cardinality({i \in Workers : role[i] = state})
Safe == /\ Count("writing") <= 1
        /\ Count("reading") <= 2
        /\ Count("writing") = 0 \/ Count("reading") = 0
=============================================================================
