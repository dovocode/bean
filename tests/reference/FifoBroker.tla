----------------------------- MODULE FifoBroker -----------------------------
EXTENDS Naturals, Sequences
VARIABLES jobs, accepting, lastServed
vars == <<jobs, accepting, lastServed>>

Init == /\ jobs = <<>>
        /\ accepting = 1
        /\ lastServed = "normal"

Enqueue(job) == /\ accepting = 1
                /\ Len(jobs) < 3
                /\ jobs' = Append(jobs, job)
                /\ UNCHANGED <<accepting, lastServed>>

Close == /\ accepting = 1
         /\ accepting' = 0
         /\ UNCHANGED <<jobs, lastServed>>

Process == /\ Len(jobs) > 0
           /\ lastServed' = Head(jobs)
           /\ jobs' = Tail(jobs)
           /\ UNCHANGED accepting

Next == Close \/ Process \/ \E job \in {"normal", "urgent"} : Enqueue(job)
Spec == Init /\ [][Next]_vars /\ WF_vars(Process)
Drains == [](accepting = 0 => <>[](jobs = <<>>))
=============================================================================
