----------------------------- MODULE LinearRead -----------------------------
(***************************************************************************)
(* A read returns the log of the leader up to its quorum offset. A newer   *)
(* leader may have answered more by then, and a leader can't know that by  *)
(* itself. So it asks with a heartbeat. The yes of a majority answers the  *)
(* read, and gives the leader a lease: for a while it answers each read at *)
(* once.                                                                   *)
(*                                                                         *)
(*   client            leader             followers                         *)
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
(*   none     a new leader has none, and answers nobody until it waited    *)
(*   held     a majority said yes. It lasts for the time Lease from when   *)
(*            the heartbeat was SENT, and not from when the answers came   *)
(*   renewed  a majority said yes to a later heartbeat: it ends later      *)
(*   over     the time ran out. A read sends a heartbeat, as above, and    *)
(*            the yes of a majority gives a lease again                    *)
(*   gone     the replica was fenced, or restarted: it leads this term no  *)
(*            more                                                         *)
(*                                                                         *)
(* The lease is no variable: HasLease works it out from the answers and    *)
(* the time, so there is no state to keep right.                           *)
(*                                                                         *)
(* A NEW LEADER WAITS, as an old one may still have its lease. Each        *)
(* replica remembers when it last said yes, to any leader, also while it   *)
(* leads itself. It tells ctl in its NewTermResponse. ctl takes the latest *)
(* time from the answers of a majority, and the new leader waits from      *)
(* there. Any two majorities share a replica, so one that said yes for the *)
(* lease also told ctl, and then says yes to that leader no more. If it is *)
(* the old leader itself, it is fenced, and its lease is gone. This covers *)
(* each leader so far, not only the last one.                              *)
(*                                                                         *)
(* Time here is real time. A real replica only has a clock, which may run  *)
(* too slow or too fast, and shows another time than the others. So a real *)
(* message says how long ago the yes was. If it takes long to arrive, the  *)
(* leader only waits longer. How wrong a clock may run is in the           *)
(* constants. Say, as in TiKV, that a leader counts 9 s for its lease, and *)
(* a new one waits 10 s. Lease is how long the 9 s last on the slowest     *)
(* clock, and Wait how long the 10 s last on the fastest one.              *)
(*                                                                         *)
(* Not here: one message with the heartbeats of many shards, and whether   *)
(* what the clients see is linear (spec/client).                           *)
(*                                                                         *)
(* System model: as in Fenced, but not asynchronous: safety needs clocks   *)
(* that are good enough for Lease <= Wait. A message or a step can still   *)
(* take any time.                                                          *)
(***************************************************************************)
EXTENDS Fenced

\* With both 0 there are no leases, and nobody waits: each read asks a majority
CONSTANTS
    Lease,  \* the longest that a lease lasts, in real time
    Wait    \* the shortest that a new leader waits after the last yes, in real time

ASSUME Lease \in Nat /\ Wait \in Nat /\ Lease <= Wait

VARIABLES
    now,      \* the real time, in ticks. Only Tick changes it
    last_yes  \* [Replicas -> the time when it last said yes to a heartbeat]. 0 is never:
              \* now starts at Wait, so nobody waits for that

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
    /\ last_yes = [n \in Replicas |-> 0]

Tick ==
    /\ now' = now + 1
    /\ UNCHANGED <<state, messages, last_yes>>

\* At the interval, which is any time here
SendHeartbeat(n) ==
    /\ IsLeader(n)
    /\ Send(HeartbeatMessage(state[n].term, {}, now))
    /\ UNCHANGED <<state, now, last_yes>>

HandleHeartbeat(n) ==
    /\ n \in Followers
    /\ Receive(LAMBDA m :
          /\ m.type = "Heartbeat"
          /\ m.term = state[n].term
          /\ Send(HeartbeatResponseMessage(n, m.reads, m.sent)))
    /\ last_yes' = [last_yes EXCEPT ![n] = now]
    /\ UNCHANGED <<state, now>>

\* What a NewTermResponse tells. It replaces LastYes of Fenced
TimeOfLastYes(n) == last_yes[n]

\* The last yes is only in memory, and it may have been just before the restart
LastYesAfterRestart(n) == now

RestartWithoutLastYes(n) ==
    /\ Restart(n)
    /\ last_yes' = [last_yes EXCEPT ![n] = LastYesAfterRestart(n)]
    /\ UNCHANGED now

-----------------------------------------------------------------------------

\* The leader itself, and those that said yes in its term to a heartbeat that counts. It
\* looks at the responses in the channel, and one more never hurts.
MajoritySaidYes(n, Counts(_)) ==
    LET responses == {m \in messages : /\ m.type = "HeartbeatResponse"
                                       /\ m.term = state[n].term
                                       /\ Counts(m)}
    IN IsMajorityOfEach({n} \union {m.sender : m \in responses},
                        state[n].quorum.ensembles)

IsRecent(sent) == now - sent < Lease

HasLease(n) == MajoritySaidYes(n, LAMBDA m : IsRecent(m.sent))

(***************************************************************************)
(* A majority was still in the term of the leader after the read was sent. *)
(* So no later term had a majority before that, and no later leader had    *)
(* answered anything. This needs no clock, so it holds however late the    *)
(* answers come.                                                           *)
(*                                                                         *)
(* A yes to a heartbeat that was sent before the read came doesn't count:  *)
(* the follower may have gone to a newer term since.                       *)
(***************************************************************************)
MajorityFollows(n, read) == MajoritySaidYes(n, LAMBDA m : read \in m.reads)

\* The leader looks at the BecomeLeader that made it the leader
HasWaited(n) ==
    \E m \in messages :
        /\ m.type = "BecomeLeader"
        /\ m.receiver = n
        /\ m.term = state[n].term
        /\ now - m.last_yes >= Wait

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
    /\ UNCHANGED <<state, now, last_yes>>

\* A read has to wait too, also one that asks a majority. Else the new leader could return
\* a write, and the old one could then answer a later read without it.
AnswerRead(n) ==
    /\ IsLeader(n)
    /\ HasWaited(n)
    /\ QuorumOffsetIsOfOwnTerm(n)
    /\ Receive(LAMBDA m :
          /\ m.type = "Read"
          /\ HasLease(n) \/ MajorityFollows(n, m.read)
          /\ Send(ReadResponseMessage(m.read, SubSeq(Log(n), 1, QuorumOffset(n)))))
    /\ UNCHANGED <<state, now, last_yes>>

AnswerWrite(n, offset) ==
    /\ HasWaited(n)
    /\ Answer(n, offset)
    /\ UNCHANGED <<now, last_yes>>

=============================================================================
