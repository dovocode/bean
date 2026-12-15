------------------------------ MODULE Rotation ------------------------------
EXTENDS Naturals
VARIABLE phase
Tick == phase' = IF phase = 4 THEN 0 ELSE phase + 1
Unfair == phase = 0 /\ [][Tick]_phase
Fair == Unfair /\ WF_phase(Tick)
Returns == []<>(phase = 3)
=============================================================================
