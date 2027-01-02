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

\* The replicas that count for a majority. A model may have others beside them
Ensemble == Replicas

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

IsEnough(responses) == IsMajority({m.sender : m \in responses}, Ensemble)

\* No other has a better last entry: the term counts first, then the offset
IsFittest(candidate, responses) ==
    \A other \in responses :
        \/ candidate.last_entry.term > other.last_entry.term
        \/ /\ candidate.last_entry.term = other.last_entry.term
           /\ candidate.last_entry.offset >= other.last_entry.offset

\* Each replica of the ensemble said that it supports the feature
IsConfirmed(feature, responses) ==
    \A n \in Ensemble : \E m \in responses : m.sender = n /\ feature \in m.supported

\* ctl may send any list of confirmed features, also an old or a wrong one, and another one
\* when it repeats the call. So all of them are sent, and the replica takes one
NameLeaderFrom(responses) ==
    /\ meta.leader = NoLeader
    /\ IsEnough(responses)
    /\ \E candidate \in responses :
          /\ IsFittest(candidate, responses)
          /\ candidate.features \subseteq candidate.supported
          /\ meta' = [meta EXCEPT !.leader = candidate.sender]
          /\ messages' = messages \union
                {BecomeLeaderMessage(candidate.sender, meta.term, Ensemble, features) :
                    features \in SUBSET {f \in Features : IsConfirmed(f, responses)}}
    /\ UNCHANGED state

\* ctl chooses from some responses, as others may be lost
NameLeader == \E responses \in SUBSET NewTermResponses : NameLeaderFrom(responses)

-----------------------------------------------------------------------------

\* What a replica does while it doesn't crash or stop to lead
ReplicaRuns(n) ==
    \/ HandleNewTerm(n)
    \/ HandleBecomeLeader(n)
    \/ HandleNewLeader(n)
    \/ HandleAppend(n)
    \/ /\ IsLeader(n)
       /\ \/ HandleWrite(n)
          \/ HandleAck(n)
          \/ \E offset \in 1..Len(Log(n)) :
                \/ SendEntry(n, offset)
                \/ AdvanceQuorumOffset(n, offset)
                \/ Answer(n, offset)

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
      [] OTHER -> TRUE

\* Two states are the same when they differ only in messages that nobody uses any more
View == <<state, meta, {m \in messages : IsStillNeeded(m)}, QuorumEntries>>

=============================================================================
