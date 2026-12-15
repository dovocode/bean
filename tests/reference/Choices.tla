----------------------------- MODULE Choices -----------------------------
VARIABLE door
Init == door \in {"shut", "open"}
choose == /\ door = "shut"
          /\ door' \in {"shut", "open"}
stay == /\ door = "shut"
        /\ door' = "shut"
reset == /\ door = "open"
         /\ door' = "shut"
Next == choose \/ stay \/ reset
========================================================================
