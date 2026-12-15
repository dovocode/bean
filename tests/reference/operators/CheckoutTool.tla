-------------------------- MODULE CheckoutTool --------------------------
EXTENDS Integers, TLC, Sequences, FiniteSets
VARIABLE bill
Charge(x) == x
RECURSIVE Total(_)
Total(items) == IF items = <<>> THEN 0 ELSE Head(items) + Total(Tail(items))
Add(x) == left::(x + 1)
Init == /\ bill = 0
        /\ Add(6)!left = 7
        /\ PrintT(SortSeq(<<3,1,2>>, LAMBDA a,b: a < b))
        /\ Assert(Cardinality(Permutations(1..3)) = 6, "permutations")
Next == /\ bill = 0
        /\ bill' = Charge(Total(<<1,2,3>>))
Cost == bill = 0 \/ bill = 12
=========================================================================
