--------------------------- MODULE TeamProgress ----------------------------
EXTENDS Naturals
VARIABLE finished
Workers == 1..3
Init == finished = [w \in Workers |-> 0]
Finish(w) == /\ finished[w] = 0
             /\ finished' = [finished EXCEPT ![w] = 1]
Unfair == Init /\ [][\E w \in Workers: Finish(w)]_finished
Fair == Unfair /\ (\A w \in Workers: WF_finished(Finish(w)))
Progress == /\ \A w \in Workers: <>[](finished[w] = 1)
            /\ \E w \in Workers: <>[](finished[w] = 1)
Monotone == [][\A w \in Workers: finished'[w] >= finished[w]]_finished
=============================================================================
