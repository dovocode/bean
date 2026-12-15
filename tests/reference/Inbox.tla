----------------------------- MODULE Inbox -----------------------------
EXTENDS Naturals, Sequences
VARIABLE jobs

Init == jobs = <<>>
Next == \/ /\ Len(jobs) < 2
           /\ \E x \in 1..2 : jobs' = Append(jobs, x)
        \/ /\ Len(jobs) > 0
           /\ jobs' = Tail(jobs)
========================================================================
