------------------------------ MODULE DrainJobs ------------------------------
EXTENDS Naturals
VARIABLES waiting, running
jobs == <<waiting, running>>

Init == waiting = 6 /\ running = 0
Start == /\ waiting > 0
         /\ waiting' = waiting - 1
         /\ running' = running + 1
Finish(n) == /\ running >= n
             /\ running' = running - n
             /\ UNCHANGED waiting

Unfair == Init /\ [][Start \/ Finish(1) \/ Finish(2)]_jobs /\ WF_jobs(Start)
Fair == Unfair /\ WF_jobs(Finish(1))
Done == <>[](waiting = 0 /\ running = 0)
=============================================================================
