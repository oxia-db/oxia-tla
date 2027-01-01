----------------------------- MODULE LinearRead -----------------------------
(***************************************************************************)
(* A read returns the log of the leader up to its quorum offset. A leader  *)
(* can't know by itself that it still leads, so it asks.                   *)
(*                                                                         *)
(*   client            leader             followers                         *)
(*     |---- Read ------>|                     |                           *)
(*     |                 |----- Heartbeat ---->| still follows it in this  *)
(*     |                 |                     | term?                     *)
(*     |                 |<-HeartbeatResponse--|                           *)
(*     |                 | a majority answered |                           *)
(*     |<--ReadResponse--|                     |                           *)
(*                                                                         *)
(* A real server sends one heartbeat for all its shards to each server     *)
(* that has followers of them: at an interval, and at once when a read     *)
(* waits and no Append goes out. The answer to either serves all the reads *)
(* that came before it was SENT. An answer that only arrives after the     *)
(* read proves nothing: the follower may have gone to a newer term since.  *)
(* Here each read has a Heartbeat of its own, which covers all of that.    *)
(*                                                                         *)
(* Not here: whether what the clients see is linear (spec/client).         *)
(*                                                                         *)
(* System model: as in Leader.                                             *)
(***************************************************************************)
EXTENDS Leader

\* The read is an ID, which names it in the other messages
ReadMessage(read) == [type |-> "Read", read |-> read]

HeartbeatMessage(term, read) == [type |-> "Heartbeat", term |-> term, read |-> read]

HeartbeatResponseMessage(n, read) ==
    [type |-> "HeartbeatResponse", term |-> state[n].term, read |-> read, sender |-> n]

ReadResponseMessage(read, log) == [type |-> "ReadResponse", read |-> read, log |-> log]

-----------------------------------------------------------------------------

HandleRead(n) ==
    /\ IsLeader(n)
    /\ Receive(LAMBDA m :
          /\ m.type = "Read"
          /\ Send(HeartbeatMessage(state[n].term, m.read)))
    /\ UNCHANGED state

HandleHeartbeat(n) ==
    /\ n \in Followers
    /\ Receive(LAMBDA m :
          /\ m.type = "Heartbeat"
          /\ m.term = state[n].term
          /\ Send(HeartbeatResponseMessage(n, m.read)))
    /\ UNCHANGED state

(***************************************************************************)
(* A majority was still in the term of the leader after the read was sent. *)
(* So no later term had a majority before that, and no later leader had    *)
(* answered anything.                                                      *)
(*                                                                         *)
(* The answer to an earlier read doesn't count: the follower may have gone *)
(* to a newer term since. The leader keeps no count of its own. It looks   *)
(* at the responses in the channel, and one more never hurts.              *)
(***************************************************************************)
MajorityFollows(n, read) ==
    LET responses == {m \in messages : /\ m.type = "HeartbeatResponse"
                                       /\ m.term = state[n].term
                                       /\ m.read = read}
    IN IsMajorityOfEach({n} \union {m.sender : m \in responses},
                        state[n].quorum.ensembles)

(***************************************************************************)
(* A new leader has every write that was answered in its log, but its      *)
(* quorum offset may still be before them: a follower learns it late. Once *)
(* the quorum offset is at an entry of its own term, it is past all of     *)
(* them, as they come before its no-op (Fenced).                           *)
(***************************************************************************)
QuorumOffsetIsOfOwnTerm(n) == QuorumOffset(n) > 0 /\ IsOfOwnTerm(n, QuorumOffset(n))

AnswerRead(n) ==
    /\ IsLeader(n)
    /\ QuorumOffsetIsOfOwnTerm(n)
    /\ Receive(LAMBDA m :
          /\ m.type = "Read"
          /\ MajorityFollows(n, m.read)
          /\ Send(ReadResponseMessage(m.read, SubSeq(Log(n), 1, QuorumOffset(n)))))
    /\ UNCHANGED state

=============================================================================
