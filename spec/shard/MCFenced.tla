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

\* Those for the term of the meta, not for an earlier one
NewTermResponses == {m \in messages : m.type = "NewTermResponse" /\ m.term = meta.term}

IsEnough(responses) == IsMajority({m.sender : m \in responses}, Replicas)

\* The entry `a` is as good as `b`, or better: the term first, then the offset
IsAsGood(a, b) ==
    \/ a.term > b.term
    \/ a.term = b.term /\ a.offset >= b.offset

\* ctl chooses from some responses, as others may be lost
NameLeader ==
    /\ meta.leader = NoLeader
    /\ \E responses \in SUBSET NewTermResponses :
          /\ IsEnough(responses)
          /\ \E best \in responses :
                /\ \A other \in responses : IsAsGood(best.last_entry, other.last_entry)
                /\ meta' = [meta EXCEPT !.leader = best.sender]
                /\ Send(BecomeLeaderMessage(best.sender, meta.term, Replicas))
    /\ UNCHANGED state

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
IsUseful(m) ==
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
View == <<state, meta, {m \in messages : IsUseful(m)}, QuorumEntries>>

=============================================================================
