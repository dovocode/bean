----------------------------- MODULE Choices -----------------------------
VARIABLE door
Init == door \in {"shut", "open"}
choose(before, after) == /\ before = "shut"
                            /\ after \in {"shut", "open"}
reset(before, after) == /\ before = "open"
                           /\ after = "shut"
stay == /\ door = "shut"
        /\ door' = "shut"
Next == choose(door, door') \/ stay \/ reset(door, door')
Positions == {"shut", "open"}
Ready == /\ (door = "shut" =>
              /\ ~ENABLED reset(door, door')
              /\ \E mid, last \in Positions : choose(door, mid) /\ reset(mid, last))
         /\ (door = "open" =>
              /\ ~ENABLED choose(door, door')
              /\ \E mid, last \in Positions : reset(door, mid) /\ choose(mid, last))
========================================================================
