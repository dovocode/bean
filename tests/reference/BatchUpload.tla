--------------------------- MODULE BatchUpload -----------------------------
EXTENDS Naturals
CONSTANT Size
VARIABLES photos, notes
vars == <<photos, notes>>
Init == /\ photos = 0
        /\ notes = 0
Photo == /\ photos < Size
         /\ photos' = photos + 1
         /\ UNCHANGED notes
Note == /\ notes < Size
        /\ notes' = notes + 1
        /\ UNCHANGED photos
Upload == /\ photos >= Size
          /\ notes >= Size
          /\ photos' = 0
          /\ notes' = 0
Unfair == Init /\ [][Photo \/ Note \/ Upload]_vars /\ WF_vars(Photo) /\ WF_vars(Note)
Fair == Unfair /\ WF_vars(Upload)
Progress == []<><<photos' < photos /\ notes' < notes>>_vars
=============================================================================
