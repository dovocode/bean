--------------------------- MODULE BookingWindow ---------------------------
EXTENDS Naturals
CONSTANT Limit
VARIABLES seats, filled
vars == <<seats, filled>>

Init == /\ seats = 0
        /\ filled = FALSE

Reserve == /\ seats < 2
           /\ seats' = seats + 1
           /\ filled' = (filled \/ seats' = 2)
Cancel == /\ seats = 2
          /\ seats' = seats - 1
          /\ UNCHANGED filled

Unfair == Init /\ [][Reserve \/ Cancel]_vars
Fair == Unfair /\ WF_vars(Reserve)

\* Remember the first full booking even after a later cancellation.
Progress == ([]<>(seats = 1) => []<>(seats = 2))
            /\ (<>[](seats = 2) \/ []<>(seats = 1))
UntilFull == <>filled /\ [](filled \/ seats <= Limit)
=============================================================================
