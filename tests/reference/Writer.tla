----------------------------- MODULE Writer -------------------------------
EXTENDS Integers
VARIABLES pc, total, observed
Add == LET Previous == total
       IN /\ pc = 1
          /\ pc' = 0
          /\ observed' = Previous
          /\ total' = Previous + 1
===========================================================================
