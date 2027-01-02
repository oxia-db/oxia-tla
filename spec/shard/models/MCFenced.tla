------------------------------ MODULE MCFenced ------------------------------
(***************************************************************************)
(* The replicas of a new shard, up to the last term, with every step that  *)
(* they can take. The model plays ctl, and the clients as in               *)
(* MCReplication.                                                          *)
(***************************************************************************)
EXTENDS Fenced

CONSTANTS
    LastTerm,   \* ctl uses the terms up to this one
    NoLeader

VARIABLE meta \* what ctl stored: the term, and the leader that it named for it.
              \* ctl knows nothing else

vars == <<state, messages, meta>>

Init ==
    /\ state = [n \in Replicas |-> NotMember]
    /\ messages = {WriteMessage(value) : value \in Values}
    /\ meta = [term |-> 0, leader |-> NoLeader]

-----------------------------------------------------------------------------
(* The model plays ctl. It changes the meta and sends its calls in one     *)
(* step. One that stops between the two is the same as one whose calls are *)
(* lost.                                                                   *)

NextTerm == meta.term + 1

StartElection ==
    /\ NextTerm <= LastTerm
    /\ meta' = [term |-> NextTerm, leader |-> NoLeader]
    /\ messages' = messages \union {NewTermMessage(n, NextTerm) : n \in Replicas}
    /\ UNCHANGED state

\* Those of the ensemble, for the term of the meta and not for an earlier one. Any other
\* replica may be fenced and answer too, but it has no vote, and can't be chosen.
NewTermResponses ==
    {m \in messages : /\ m.type = "NewTermResponse"
                      /\ m.term = meta.term
                      /\ m.sender \in Ensemble}

NameLeaderFrom(responses) ==
    /\ meta.leader = NoLeader
    /\ IsEnough(responses)
    /\ \E candidate \in responses :
          /\ IsFittest(candidate, responses)
          /\ meta' = [meta EXCEPT !.leader = candidate.sender]
          /\ Send(BecomeLeaderMessage(candidate.sender, meta.term, Ensemble, {}))
    /\ UNCHANGED state

\* ctl chooses from some responses, as others may be lost
NameLeader == \E responses \in SUBSET NewTermResponses : NameLeaderFrom(responses)

-----------------------------------------------------------------------------

Next ==
    \/ StartElection
    \/ NameLeader
    \/ \E n \in Replicas : (ReplicaRuns(n) \/ Restart(n)) /\ UNCHANGED meta

SafetySpec == Init /\ [][Next]_vars

MessagesOK == messages \subseteq FollowerMessages \union LeaderMessages \union FencedMessages

-----------------------------------------------------------------------------
(* Fewer states                                                            *)

\* A replica can still take the message, or an invariant looks at it
IsStillNeeded(m) ==
    CASE m.type = "Append" ->
            \E n \in Replicas : state[n].term <= m.term
      [] m.type \in {"NewTerm", "BecomeLeader"} ->
            state[m.receiver].term <= m.term
      [] m.type = "Ack" ->
            \E n \in Leaders : /\ m.term = state[n].term
                               /\ state[n].quorum.acknowledged[m.sender] < m.offset
      [] m.type = "NewTermResponse" -> m \in NewTermResponses /\ meta.leader = NoLeader
      [] m.type = "BecomeLeaderResponse" -> FALSE  \* the ctl of this model doesn't use it
      [] OTHER -> TRUE

\* Two states are the same when they differ only in messages that nobody uses any more
View == <<state, meta, {m \in messages : IsStillNeeded(m)}, QuorumEntries>>

=============================================================================
