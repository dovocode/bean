--------------------------- MODULE RaftElection ---------------------------
EXTENDS Integers, FiniteSets

CONSTANT Nodes, MaxTerm

VARIABLES role, term, votedFor, votes

vars == <<role, term, votedFor, votes>>

Init ==
  /\ role = [n \in Nodes |-> "follower"]
  /\ term = [n \in Nodes |-> 0]
  /\ votedFor = [n \in Nodes |-> 0]
  /\ votes = [n \in Nodes |-> 0]

StartElection(n) ==
  /\ role[n] = "follower"
  /\ term[n] < MaxTerm
  /\ role' = [role EXCEPT ![n] = "candidate"]
  /\ term' = [term EXCEPT ![n] = @ + 1]
  /\ votedFor' = [votedFor EXCEPT ![n] = n]
  /\ votes' = [votes EXCEPT ![n] = 1]

GrantVote(voter, cand) ==
  /\ voter /= cand
  /\ role[cand] = "candidate"
  /\ (term[voter] < term[cand] \/ (term[voter] = term[cand] /\ votedFor[voter] = 0))
  /\ term' = [term EXCEPT ![voter] = term[cand]]
  /\ role' = [role EXCEPT ![voter] = "follower"]
  /\ votedFor' = [votedFor EXCEPT ![voter] = cand]
  /\ votes' = [votes EXCEPT ![voter] = 0, ![cand] = @ + 1]

WinElection(n) ==
  /\ role[n] = "candidate"
  /\ votes[n] * 2 > Cardinality(Nodes)
  /\ role' = [role EXCEPT ![n] = "leader"]
  /\ UNCHANGED <<term, votedFor, votes>>

StepDown(n, other) ==
  /\ n /= other
  /\ term[other] > term[n]
  /\ term' = [term EXCEPT ![n] = term[other]]
  /\ role' = [role EXCEPT ![n] = "follower"]
  /\ votedFor' = [votedFor EXCEPT ![n] = 0]
  /\ votes' = [votes EXCEPT ![n] = 0]

Next ==
  \/ \E n \in Nodes : StartElection(n) \/ WinElection(n)
  \/ \E a, b \in Nodes : GrantVote(a, b) \/ StepDown(a, b)

Spec == Init /\ [][Next]_vars

ElectionSafety ==
  \A a, b \in Nodes :
    (a /= b) => ~(role[a] = "leader" /\ role[b] = "leader" /\ term[a] = term[b])

QuorumJustification ==
  \A n \in Nodes : role[n] = "leader" => votes[n] * 2 > Cardinality(Nodes)

TermMonotonicity ==
  [][\A n \in Nodes : term'[n] >= term[n]]_vars
=============================================================================
