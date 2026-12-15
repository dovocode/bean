----------------------------- MODULE Inbox -----------------------------
EXTENDS Naturals, Sequences
CONSTANT Capacity
VARIABLE jobs

Init == jobs = <<>>
Next == \/ /\ Len(jobs) < Capacity
           /\ \E x \in 1..2 : jobs' = Append(jobs, x)
        \/ /\ Len(jobs) > 0
           /\ jobs' = Tail(jobs)
========================================================================
