----------------------------- MODULE LinearRead -----------------------------
(***************************************************************************)
(* A read returns the log of the leader up to its quorum offset. A newer   *)
(* leader may have answered more by then, and a leader can't know that by  *)
(* itself. So it needs a lease: while it holds one, ctl names no other     *)
(* leader, and it answers each read at once.                               *)
(*                                                                         *)
(* The replication gives the lease. Each Append is a heartbeat, and its    *)
(* Ack says that the replica still follows the leader. The Acks of a       *)
(* majority are the lease.                                                 *)
(*                                                                         *)
(*   client            leader             followers                        *)
(*     |---- Write ----->|------ Append ------>|                           *)
(*     |                 |<------- Ack --------|                           *)
(*     |<-WriteResponse--| a majority: the     |                           *)
(*     |                 | write is safe, and  |                           *)
(*     |                 | it holds a lease    |                           *)
(*     |---- Read ------>|                     |                           *)
(*     |<--ReadResponse--| at once             |                           *)
(*     |                 |                     |                           *)
(*     |                 |--- blank Append --->| no write for a while      *)
(*     |                 |<------- Ack --------|                           *)
(*     |                 | the lease goes on   |                           *)
(*                                                                         *)
(* The leader sends a blank Append when it has sent none for a while, so   *)
(* it seldom runs out of its lease. If it does, it sends one as soon as a  *)
(* read comes, and the read waits for the Acks.                            *)
(*                                                                         *)
(* THE LEASE COUNTS FROM WHEN THE APPEND WAS SENT, and not from when the   *)
(* Acks came: they say nothing about the time since. It lasts for the time *)
(* Lease. A leader that is fenced or restarts leads no more, so its lease  *)
(* is gone.                                                                *)
(*                                                                         *)
(* CTL WAITS BEFORE IT NAMES A NEW LEADER, as an old one may still have    *)
(* its lease. Each replica remembers when it last sent an Ack, to any      *)
(* leader: its heartbeat checkpoint. It keeps it also while it leads       *)
(* itself. A NewTermResponse tells ctl how long ago that was. ctl adds the *)
(* time since the answer arrived, and names a leader once this is at least *)
(* Wait for each answer of a majority. Say r2 told 1 s, and its answer     *)
(* arrived 0.5 s ago: that makes 1.5 s.                                    *)
(*                                                                         *)
(* Any two majorities share a replica, so one that sent an Ack for the     *)
(* lease also told ctl, and then sends that leader no more. If it is the   *)
(* old leader itself, it is fenced, and its lease is gone. This covers     *)
(* each leader so far, not only the last one. If ctl restarts, it fences   *)
(* again, and the replicas still know their checkpoints.                   *)
(*                                                                         *)
(* NO TWO CLOCKS ARE COMPARED, as each may show another time. The leader,  *)
(* a replica and ctl only measure how long something took, each on its own *)
(* clock. The variable now stands for each of these. The time that an      *)
(* answer is on its way isn't counted, as nobody knows it: ctl only waits  *)
(* longer. What matters is how fast a clock runs, and the constants say    *)
(* how wrong that may be. Say that a leader counts 2 s for its lease, and  *)
(* ctl waits 3 s. Lease is how long the 2 s last on the slowest clock, and *)
(* Wait how long the 3 s last on the fastest one.                          *)
(*                                                                         *)
(* Not here: blank Appends of many shards in one message, and whether what *)
(* the clients see is linear (spec/client).                                *)
(*                                                                         *)
(* System model: as in Fenced, but not asynchronous: safety needs clocks   *)
(* that are good enough for Lease <= Wait. A message or a step can still   *)
(* take any time.                                                          *)
(***************************************************************************)
EXTENDS Fenced

CONSTANTS
    Lease,  \* the longest that a lease lasts, in real time
    Wait    \* the shortest that ctl waits after the latest checkpoint, in real time

ASSUME Lease \in Nat \ {0} /\ Wait \in Nat /\ Lease <= Wait

VARIABLE now  \* the real time, in ticks. Only Tick changes it

\* Replaces Time of Shard, in a model with leases: Time <- RealTime
RealTime == now

\* The read is an ID, which names it in the answer
ReadMessage(read) == [type |-> "Read", read |-> read]

ReadResponseMessage(read, log) == [type |-> "ReadResponse", read |-> read, log |-> log]

-----------------------------------------------------------------------------

\* A checkpoint of 0 is never, so ctl doesn't wait for that
StartTime == now = Wait

Tick ==
    /\ now' = now + 1
    /\ UNCHANGED <<state, messages>>

\* When ctl may name a leader from these NewTermResponses: no lease of an earlier leader
\* can last any more. It adds the time since each answer arrived, on its own clock
HasWaited(responses, arrival) ==
    \A m \in responses : m.heartbeat_elapsed + (now - arrival[m]) >= Wait

IsRecent(sent) == now - sent < Lease

\* A majority acknowledged an Append that was sent not long ago: the leader itself, and
\* those that sent such an Ack. The lease ends by itself, when time passes
HasLease(n) ==
    LET followers == {replica \in Replicas : IsRecent(state[n].quorum.sent[replica])}
    IN IsMajorityOfEach({n} \union followers, state[n].quorum.ensembles)

(***************************************************************************)
(* A new leader has every write that was answered in its log, but its      *)
(* quorum offset may still be before them: a follower learns it late. Once *)
(* the quorum offset is at an entry of its own term, it is past all of     *)
(* them, as they come before its no-op (Fenced).                           *)
(***************************************************************************)
QuorumOffsetIsOfOwnTerm(n) == QuorumOffset(n) > 0 /\ IsOfOwnTerm(n, QuorumOffset(n))

\* Without a lease the read waits in the channel. SendEntry, which may come at any time,
\* is also the blank Append that the leader then sends
AnswerRead(n) ==
    /\ IsLeader(n)
    /\ HasLease(n)
    /\ QuorumOffsetIsOfOwnTerm(n)
    /\ Receive(LAMBDA m :
          /\ m.type = "Read"
          /\ Send(ReadResponseMessage(m.read, SubSeq(Log(n), 1, QuorumOffset(n)))))
    /\ UNCHANGED <<state, now>>

=============================================================================
