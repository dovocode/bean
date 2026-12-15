--------------------------- MODULE TwoPhaseCommit ---------------------------
EXTENDS FiniteSets

CONSTANT RM

VARIABLES tm, rmState

vars == <<tm, rmState>>

Init ==
  /\ tm = "init"
  /\ rmState = [r \in RM |-> "working"]

Prepare(r) ==
  /\ rmState[r] = "working"
  /\ rmState' = [rmState EXCEPT ![r] = "prepared"]
  /\ UNCHANGED tm

AbortLocally(r) ==
  /\ rmState[r] = "working"
  /\ rmState' = [rmState EXCEPT ![r] = "aborted"]
  /\ UNCHANGED tm

TMCommit ==
  /\ tm = "init"
  /\ \A r \in RM : rmState[r] = "prepared"
  /\ tm' = "committed"
  /\ UNCHANGED rmState

TMAbort ==
  /\ tm = "init"
  /\ \E r \in RM : rmState[r] = "aborted"
  /\ tm' = "aborted"
  /\ UNCHANGED rmState

DeliverCommit(r) ==
  /\ tm = "committed"
  /\ rmState[r] /= "committed"
  /\ rmState' = [rmState EXCEPT ![r] = "committed"]
  /\ UNCHANGED tm

DeliverAbort(r) ==
  /\ tm = "aborted"
  /\ rmState[r] /= "aborted"
  /\ rmState' = [rmState EXCEPT ![r] = "aborted"]
  /\ UNCHANGED tm

Next ==
  \/ TMCommit
  \/ TMAbort
  \/ \E r \in RM :
       \/ Prepare(r)
       \/ AbortLocally(r)
       \/ DeliverCommit(r)
       \/ DeliverAbort(r)

Spec ==
  /\ Init
  /\ [][Next]_vars
  /\ WF_vars(TMCommit)
  /\ WF_vars(TMAbort)
  /\ \A r \in RM :
       /\ WF_vars(Prepare(r))
       /\ WF_vars(DeliverCommit(r))
       /\ WF_vars(DeliverAbort(r))

Agreement ==
  ~(\E a, b \in RM : rmState[a] = "committed" /\ rmState[b] = "aborted")

Validity ==
  (tm = "committed") => (\A r \in RM : rmState[r] \in {"prepared", "committed"})

Termination ==
  /\ (tm = "committed") ~> (\A r \in RM : rmState[r] = "committed")
  /\ (tm = "aborted") ~> (\A r \in RM : rmState[r] = "aborted")
  /\ (\A r \in RM : rmState[r] = "prepared") ~> (tm = "committed")
=============================================================================
