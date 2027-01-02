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
(* also while it leads itself. This is its heartbeat checkpoint. A         *)
(* NewTermResponse tells ctl how long ago that was. ctl adds the time      *)
(* since the answer arrived, and names a leader once this is at least Wait *)
(* for each answer of a majority. Say r2 told 1 s, and its answer arrived  *)
(* 0.5 s ago: that makes 1.5 s.                                            *)
(*                                                                         *)
(* Any two majorities share a replica, so one that said yes for the lease  *)
(* also told ctl, and then says yes to that leader no more. If it is the   *)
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
    Wait    \* the shortest that ctl waits after the latest checkpoint, in real time

ASSUME Lease \in Nat /\ Wait \in Nat /\ Lease <= Wait

VARIABLES
    now,                  \* the real time, in ticks. Only Tick changes it
    heartbeat_checkpoint  \* [Replicas -> the time when it last said yes to a heartbeat].
                          \* 0 is never: now starts at Wait, so ctl doesn't wait for that

\* The read is an ID, which names it in the other messages
ReadMessage(read) == [type |-> "Read", read |-> read]

(***************************************************************************)
(* The follower only looks at the term, and repeats the rest. A real       *)
(* heartbeat needs just the term and a number: the leader remembers when   *)
(* it sent that one, and which reads waited. A real Append is a heartbeat  *)
(* too, as if both were sent together. Then its Ack is a yes, and the      *)
(* follower remembers it as one.                                           *)
(*                                                                         *)
(* `reads` are the reads that it is sent for: none if it is sent at the    *)
(* interval. A real one is for all the reads that wait.                    *)
(***************************************************************************)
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
    /\ heartbeat_checkpoint = [n \in Replicas |-> 0]

Tick ==
    /\ now' = now + 1
    /\ UNCHANGED <<state, messages, heartbeat_checkpoint>>

\* At the interval, which is any time here
SendHeartbeat(n) ==
    /\ IsLeader(n)
    /\ Send(HeartbeatMessage(state[n].term, {}, now))
    /\ UNCHANGED <<state, now, heartbeat_checkpoint>>

HandleHeartbeat(n) ==
    /\ n \in Followers
    /\ Receive(LAMBDA m :
          /\ m.type = "Heartbeat"
          /\ m.term = state[n].term
          /\ Send(HeartbeatResponseMessage(n, m.reads, m.sent)))
    /\ heartbeat_checkpoint' = [heartbeat_checkpoint EXCEPT ![n] = now]
    /\ UNCHANGED <<state, now>>

\* What a NewTermResponse tells: how long ago, and not when, as ctl has another clock. It
\* replaces HeartbeatElapsed of Fenced
ElapsedSinceCheckpoint(n) == now - heartbeat_checkpoint[n]

\* The checkpoint is only in memory. The last yes may have been just before the restart
CheckpointAfterRestart(n) == now

RestartWithNewCheckpoint(n) ==
    /\ Restart(n)
    /\ heartbeat_checkpoint' = [heartbeat_checkpoint EXCEPT ![n] = CheckpointAfterRestart(n)]
    /\ UNCHANGED now

\* When ctl may name a leader from these NewTermResponses: no lease of an earlier leader
\* can last any more. It adds the time since each answer arrived, on its own clock
HasWaited(responses, arrival) ==
    \A m \in responses : m.heartbeat_elapsed + (now - arrival[m]) >= Wait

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
    /\ UNCHANGED <<state, now, heartbeat_checkpoint>>

AnswerRead(n) ==
    /\ IsLeader(n)
    /\ QuorumOffsetIsOfOwnTerm(n)
    /\ Receive(LAMBDA m :
          /\ m.type = "Read"
          /\ HasLease(n) \/ MajorityFollows(n, m.read)
          /\ Send(ReadResponseMessage(m.read, SubSeq(Log(n), 1, QuorumOffset(n)))))
    /\ UNCHANGED <<state, now, heartbeat_checkpoint>>

=============================================================================
