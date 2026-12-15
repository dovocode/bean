----------------------------- MODULE Prices -----------------------------
EXTENDS Integers, TLC
VARIABLE done
Prices == [i \in 0..2 |-> IF i = 0 THEN 7 ELSE 5]
Rows == <<Prices, Prices>>
Updated == [Rows EXCEPT ![2][0] = @ + 10]
Forward == [Prices EXCEPT ![0] = 9, ![2] = 11]
Reverse == [Prices EXCEPT ![2] = 11, ![0] = 9]
Check == /\ DOMAIN Forward = 0..2
         /\ Forward = Reverse
         /\ Forward \in [0..2 -> 5..11]
         /\ Forward # Prices
         /\ Rows[2][0] = 7
         /\ Updated[1] = Rows[1]
         /\ Updated[2][1] = Rows[2][1]
         /\ Updated[2][2] = Rows[2][2]
Init == /\ done = FALSE
        /\ PrintT(<<Updated[2][0], Updated[1][0], Updated[2][1],
                     Forward[0], Forward[1], Forward[2]>>)
Next == done' = TRUE
===========================================================================
