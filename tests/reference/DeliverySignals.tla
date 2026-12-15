--------------------------- MODULE DeliverySignals ---------------------------
VARIABLES requested, sent, received

Init == /\ requested \in BOOLEAN
        /\ sent \in BOOLEAN
        /\ received \in BOOLEAN
Next == /\ requested' \in BOOLEAN
        /\ sent' \in BOOLEAN
        /\ received' \in BOOLEAN

Send == requested ~> sent
Deliver == sent ~> received
Response == requested ~> received
Recurrence == []<>requested => []<>received

Reliable == (Send /\ Deliver) => (Response /\ Recurrence)
Lossy == Send => (Response /\ Recurrence)
=============================================================================
