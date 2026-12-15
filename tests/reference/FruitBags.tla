--------------------------- MODULE FruitBags ---------------------------
EXTENDS Bags, Naturals
VARIABLES basket, extras, delivery, leftovers, kinds, phase
Init == /\ basket = EmptyBag
        /\ extras = EmptyBag
        /\ delivery = EmptyBag
        /\ leftovers = EmptyBag
        /\ kinds = {}
        /\ phase = 0

Pick == /\ phase = 0
        /\ basket' = basket (+) SetToBag({"apple"})
        /\ extras' = extras (+) SetToBag({"pear"})
        /\ phase' = 1
        /\ UNCHANGED <<delivery, leftovers, kinds>>

PickAgain == /\ phase = 1
             /\ basket' = basket (+) SetToBag({"apple"})
             /\ phase' = 2
             /\ UNCHANGED <<extras, delivery, leftovers, kinds>>

Pack == /\ phase = 2
        /\ delivery' = BagUnion({basket, extras})
        /\ phase' = 3
        /\ UNCHANGED <<basket, extras, leftovers, kinds>>

SortFruit == /\ phase = 3
             /\ kinds' = BagToSet(delivery)
             /\ leftovers' = delivery (-) basket
             /\ phase' = 4
             /\ UNCHANGED <<basket, extras, delivery>>

Apple(f) == IF f = "pear" THEN "apple" ELSE f
Repack == /\ phase = 4
          /\ delivery' = BagOfAll(Apple, delivery)
          /\ extras' = SetToBag(kinds)
          /\ phase' = 5
          /\ UNCHANGED <<basket, leftovers, kinds>>

Next == Pick \/ PickAgain \/ Pack \/ SortFruit \/ Repack
Spec == Init /\ [][Next]_<<basket, extras, delivery, leftovers, kinds, phase>>
Counts == /\ (phase >= 2 => CopiesIn("apple", basket) = 2)
          /\ (phase >= 3 => basket \sqsubseteq delivery /\ BagCardinality(delivery) = 3)
          /\ (phase = 4 => BagIn("pear", leftovers) /\ ~BagIn("apple", leftovers))
          /\ (phase = 5 => CopiesIn("apple", delivery) = 3)
========================================================================
