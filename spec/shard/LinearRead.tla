----------------------------- MODULE LinearRead -----------------------------
(***************************************************************************)
(* A read returns the log of the leader up to its quorum offset. A newer   *)
(* leader may have answered more by then, and a leader can't know that by  *)
(* itself. So it asks with a heartbeat. The yes of a majority answers the  *)
(* read, and gives the leader a lease: for a while it answers each read at *)
(* once.                                                                   *)
(*                                                                         *)
(*   client            leader             followers                        *)
(*     |---- Read ------>| has no lease        |                           *)
(*     |                 |----- Heartbeat ---->| still follows it in this  *)
(*     |                 |<-HeartbeatResponse--| term: says yes            *)
(*     |<--ReadResponse--| a majority said yes |                           *)
(*     |---- Read ------>| has a lease         |                           *)
(*     |<--ReadResponse--|                     |                           *)
(*                                                                         *)
(* The leader also sends heartbeats at an interval, so that it seldom runs *)
(* out of its lease. The life of a lease:                                  *)
(*                                                                         *)
(*   none     a new leader has none until a majority says yes. A read      *)
(*            sends a heartbeat meanwhile                                  *)
(*   held     a majority said yes. It lasts for the time Lease from when   *)
(*            the heartbeat was SENT, and not from when the answers came   *)
(*   renewed  a majority said yes to a later heartbeat: it ends later      *)
(*   over     the time ran out. It is as with none, until a majority says  *)
(*            yes again                                                    *)
(*   gone     the replica was fenced, or restarted: it leads this term no  *)
(*            more                                                         *)
(*                                                                         *)
(* The lease is no variable: HasLease works it out from the answers and    *)
(* the time, so there is no state to keep right.                           *)
(*                                                                         *)
(* CTL WAITS BEFORE IT NAMES A NEW LEADER, as an old one may still have    *)
(* its lease. Each replica remembers when it last said yes, to any leader, *)
(* also while it leads itself. It tells ctl in its NewTermResponse. ctl    *)
(* waits from the latest time in the answers of a majority. Any two        *)
(* majorities share a replica, so one that said yes for the lease also     *)
(* told ctl, and then says yes to that leader no more. If it is the old    *)
(* leader itself, it is fenced, and its lease is gone. This covers each    *)
(* leader so far, not only the last one. If ctl restarts, it fences again, *)
(* and the replicas still know their times.                                *)
(*                                                                         *)
(* Time here is real time. A real replica only has a clock, which may run  *)
(* too slow or too fast, and shows another time than the others. So it     *)
(* tells ctl how long ago its last heartbeat was, and ctl counts that back *)
(* on its own clock from when the answer arrived. No two clocks are        *)
(* compared, only their speed matters, and a slow message only makes ctl   *)
(* wait longer. How wrong a clock may run is in the constants. Say that a  *)
(* leader counts 2 s for its lease, and ctl waits 3 s. Lease is how long   *)
(* the 2 s last on the slowest clock, and Wait how long the 3 s last on    *)
(* the fastest one.                                                        *)
(*                                                                         *)
(* Not here: one message with the heartbeats of many shards, and whether   *)
(* what the clients see is linear (spec/client).                           *)
(*                                                                         *)
(* System model: as in Fenced, but not asynchronous: safety needs clocks   *)
(* that are good enough for Lease <= Wait. A message or a step can still   *)
(* take any time.                                                          *)
(***************************************************************************)
EXTENDS Fenced

\* With both 0 there are no leases, and ctl doesn't wait: each read asks a majority
CONSTANTS
    Lease,  \* the longest that a lease lasts, in real time
    Wait    \* the shortest that ctl waits after the last heartbeat, in real time

ASSUME Lease \in Nat /\ Wait \in Nat /\ Lease <= Wait

VARIABLES
    now,            \* the real time, in ticks. Only Tick changes it
    last_heartbeat  \* [Replicas -> the time when it last said yes to one]. 0 is never:
                    \* now starts at Wait, so ctl doesn't wait for that

\* The read is an ID, which names it in the other messages
ReadMessage(read) == [type |-> "Read", read |-> read]

\* The reads that it is sent for: none if it is sent at the interval. A real one is for all
\* the reads that wait
HeartbeatMessage(term, reads, sent) ==
    [type |-> "Heartbeat", term |-> term, reads |-> reads, sent |-> sent]

\* A yes. It repeats what the heartbeat had
HeartbeatResponseMessage(n, reads, sent) ==
    [type |-> "HeartbeatResponse", term |-> state[n].term, reads |-> reads, sent |-> sent,
     sender |-> n]

ReadResponseMessage(read, log) == [type |-> "ReadResponse", read |-> read, log |-> log]

-----------------------------------------------------------------------------

StartTime ==
    /\ now = Wait
    /\ last_heartbeat = [n \in Replicas |-> 0]

Tick ==
    /\ now' = now + 1
    /\ UNCHANGED <<state, messages, last_heartbeat>>

\* At the interval, which is any time here
SendHeartbeat(n) ==
    /\ IsLeader(n)
    /\ Send(HeartbeatMessage(state[n].term, {}, now))
    /\ UNCHANGED <<state, now, last_heartbeat>>

HandleHeartbeat(n) ==
    /\ n \in Followers
    /\ Receive(LAMBDA m :
          /\ m.type = "Heartbeat"
          /\ m.term = state[n].term
          /\ Send(HeartbeatResponseMessage(n, m.reads, m.sent)))
    /\ last_heartbeat' = [last_heartbeat EXCEPT ![n] = now]
    /\ UNCHANGED <<state, now>>

\* What a NewTermResponse tells. It replaces LastHeartbeat of Fenced
TimeOfLastHeartbeat(n) == last_heartbeat[n]

\* The last heartbeat is only in memory, and it may have been just before the restart
LastHeartbeatAfterRestart(n) == now

RestartWithoutLastHeartbeat(n) ==
    /\ Restart(n)
    /\ last_heartbeat' = [last_heartbeat EXCEPT ![n] = LastHeartbeatAfterRestart(n)]
    /\ UNCHANGED now

\* When ctl may name a leader from these NewTermResponses: no lease of an earlier leader
\* can last any more
HasWaited(responses) == \A m \in responses : now - m.last_heartbeat >= Wait

-----------------------------------------------------------------------------

\* The leader itself, and those that said yes in its term to a heartbeat that counts. It
\* looks at the responses in the channel, and one more never hurts.
MajorityAnswered(n, Counts(_)) ==
    LET responses == {m \in messages : /\ m.type = "HeartbeatResponse"
                                       /\ m.term = state[n].term
                                       /\ Counts(m)}
    IN IsMajorityOfEach({n} \union {m.sender : m \in responses},
                        state[n].quorum.ensembles)

IsRecent(sent) == now - sent < Lease

HasLease(n) == MajorityAnswered(n, LAMBDA m : IsRecent(m.sent))

(***************************************************************************)
(* A majority was still in the term of the leader after the read was sent. *)
(* So no later term had a majority before that, and no later leader had    *)
(* answered anything. This needs no clock, so it holds however late the    *)
(* answers come.                                                           *)
(*                                                                         *)
(* A yes to a heartbeat that was sent before the read came doesn't count:  *)
(* the follower may have gone to a newer term since.                       *)
(***************************************************************************)
MajorityFollows(n, read) == MajorityAnswered(n, LAMBDA m : read \in m.reads)

(***************************************************************************)
(* A new leader has every write that was answered in its log, but its      *)
(* quorum offset may still be before them: a follower learns it late. Once *)
(* the quorum offset is at an entry of its own term, it is past all of     *)
(* them, as they come before its no-op (Fenced).                           *)
(***************************************************************************)
QuorumOffsetIsOfOwnTerm(n) == QuorumOffset(n) > 0 /\ IsOfOwnTerm(n, QuorumOffset(n))

HandleRead(n) ==
    /\ IsLeader(n)
    /\ ~HasLease(n)
    /\ Receive(LAMBDA m :
          /\ m.type = "Read"
          /\ Send(HeartbeatMessage(state[n].term, {m.read}, now)))
    /\ UNCHANGED <<state, now, last_heartbeat>>

AnswerRead(n) ==
    /\ IsLeader(n)
    /\ QuorumOffsetIsOfOwnTerm(n)
    /\ Receive(LAMBDA m :
          /\ m.type = "Read"
          /\ HasLease(n) \/ MajorityFollows(n, m.read)
          /\ Send(ReadResponseMessage(m.read, SubSeq(Log(n), 1, QuorumOffset(n)))))
    /\ UNCHANGED <<state, now, last_heartbeat>>

=============================================================================
