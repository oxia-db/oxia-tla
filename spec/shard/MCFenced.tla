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

VARIABLE record \* what ctl stored: the term, and the leader that it named for it.
                \* ctl knows nothing else

vars == <<state, messages, record>>

Init ==
    /\ state = [n \in Replicas |-> Fence(NotMember, 0)]
    /\ messages = {WriteMessage(value) : value \in Values}
    /\ record = [term |-> 0, leader |-> NoLeader]

-----------------------------------------------------------------------------
(* The model plays ctl. It changes the record and sends its calls in one   *)
(* step. One that stops between the two is the same as one whose calls are *)
(* lost.                                                                   *)

NextTerm == record.term + 1

StartElection ==
    /\ NextTerm <= LastTerm
    /\ record' = [term |-> NextTerm, leader |-> NoLeader]
    /\ messages' = messages \union {NewTermMessage(n, NextTerm) : n \in Replicas}
    /\ UNCHANGED state

\* The answers for the term of the record, not for an earlier one
Answers == {m \in messages : m.type = "NewTermResponse" /\ m.term = record.term}

IsEnough(answers) == IsMajority({m.sender : m \in answers}, Replicas)

\* The entry `a` is as good as `b`, or better: the term first, then the offset
IsAsGood(a, b) ==
    \/ a.term > b.term
    \/ a.term = b.term /\ a.offset >= b.offset

\* ctl chooses from some answers, as others may be lost
NameLeader ==
    /\ record.leader = NoLeader
    /\ \E answers \in SUBSET Answers :
          /\ IsEnough(answers)
          /\ \E best \in answers :
                /\ \A other \in answers : IsAsGood(best.last_entry, other.last_entry)
                /\ record' = [record EXCEPT !.leader = best.sender]
                /\ Send(BecomeLeaderMessage(best.sender, record.term, Replicas))
    /\ UNCHANGED state

-----------------------------------------------------------------------------

\* What a replica does while it doesn't crash or stop to lead
ReplicaRuns(n) ==
    \/ HandleNewTerm(n)
    \/ HandleBecomeLeader(n)
    \/ HandleAppendOfNewLeader(n)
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
    \/ \E n \in Replicas : (ReplicaRuns(n) \/ Restart(n)) /\ UNCHANGED record

SafetySpec == Init /\ [][Next]_vars

MessagesOK == messages \subseteq FollowerMessages \union LeaderMessages \union FencedMessages

-----------------------------------------------------------------------------
(* Fewer states                                                            *)

\* A replica can still take the message, or an invariant looks at it
IsUseful(m) ==
    CASE m.type = "Append" ->
            \E n \in Replicas : state[n] # NotMember /\ state[n].term <= m.term
      [] m.type \in {"NewTerm", "BecomeLeader"} ->
            state[m.receiver] # NotMember /\ state[m.receiver].term <= m.term
      [] m.type = "Ack" ->
            \E n \in Leaders : /\ IsSameTerm(n, m)
                               /\ state[n].quorum.acknowledged[m.sender] < m.offset
      [] m.type = "NewTermResponse" -> m \in Answers /\ record.leader = NoLeader
      [] OTHER -> TRUE

\* Two states are the same when they differ only in messages that nobody uses any more
View == <<state, record, {m \in messages : IsUseful(m)}, QuorumEntries>>

=============================================================================
