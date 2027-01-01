------------------------------- MODULE Lease -------------------------------
(***************************************************************************)
(* While a leader holds a lease, it answers a read at once, without asking *)
(* anybody. The lease says that no newer leader has answered anything yet. *)
(*                                                                         *)
(*   old leader   sends a heartbeat                                        *)
(*                |--------- Lease -------->| has to ask again             *)
(*                                                                         *)
(*   follower        says yes      is fenced, and tells when that was      *)
(*                   |--------------- Wait ------------->|                 *)
(*                                                                         *)
(*   new leader                        leads, and        | answers writes  *)
(*                                     replicates        | and reads       *)
(*                                                                         *)
(* The leader sends a heartbeat at an interval. Once a majority said yes,  *)
(* it holds the lease, counted from when it SENT the heartbeat.            *)
(*                                                                         *)
(* Each replica remembers when it last said yes, to any leader, also while *)
(* it leads itself. It tells ctl in its NewTermResponse. ctl takes the     *)
(* latest time from the answers of a majority, and the new leader waits    *)
(* from there. Any two majorities share a replica, so one that said yes    *)
(* for the lease also told ctl, and after that it says yes to that leader  *)
(* no more. If it is the old leader itself, then it is fenced, and its     *)
(* lease is gone. This covers each leader so far, not only the last one.   *)
(*                                                                         *)
(* The time is only in memory. A replica that restarted doesn't know it    *)
(* any more, so it takes the time of its restart.                          *)
(*                                                                         *)
(* Without a lease, e.g. as it just ran out, a read waits for a heartbeat  *)
(* of its own (LinearRead).                                                *)
(*                                                                         *)
(* Time here is real time. A real replica only has a clock, which may run  *)
(* too slow or too fast, and shows another time than the others. So a real *)
(* message says how long ago the yes was. If it takes long to arrive, the  *)
(* leader only waits longer. How wrong a clock may run is in the           *)
(* constants. Say, as in TiKV, that a leader counts 9 s for its lease, and *)
(* a new one waits 10 s. Lease is how long the 9 s last on the slowest     *)
(* clock, and Wait how long the 10 s last on the fastest one.              *)
(*                                                                         *)
(* Not here: one message with the heartbeats of many shards.               *)
(*                                                                         *)
(* System model: as in Fenced, but not asynchronous: safety needs clocks   *)
(* that are good enough for Lease <= Wait. A message or a step can still   *)
(* take any time.                                                          *)
(***************************************************************************)
EXTENDS Fenced, LinearRead

CONSTANTS
    Lease,  \* the longest that a lease lasts, in real time
    Wait    \* the shortest that a new leader waits after the last yes, in real time

ASSUME Lease \in Nat /\ Wait \in Nat /\ Lease <= Wait

VARIABLES
    now,      \* the real time, in ticks. Only Tick changes it
    last_yes  \* [Replicas -> the time when it last said yes to a heartbeat]. 0 is never:
              \* now starts at Wait, so nobody waits for that

StartTime ==
    /\ now = Wait
    /\ last_yes = [n \in Replicas |-> 0]

Tick ==
    /\ now' = now + 1
    /\ UNCHANGED <<state, messages, last_yes>>

-----------------------------------------------------------------------------

\* The Heartbeat of LinearRead, named by the time when it is sent and not by a read
SendHeartbeat(n) ==
    /\ IsLeader(n)
    /\ Send(HeartbeatMessage(state[n].term, now))
    /\ UNCHANGED state

SayYes(n) ==
    /\ HandleHeartbeat(n)
    /\ last_yes' = [last_yes EXCEPT ![n] = now]

\* What a NewTermResponse tells (LastYes in Fenced)
TimeOfLastYes(n) == last_yes[n]

\* It may have said yes just before
LastYesAfterRestart(n) == now

RestartWithoutLastYes(n) ==
    /\ Restart(n)
    /\ last_yes' = [last_yes EXCEPT ![n] = LastYesAfterRestart(n)]

-----------------------------------------------------------------------------

IsRecent(sent) == now - sent < Lease

HasLease(n) == \E sent \in 0..now : IsRecent(sent) /\ MajorityFollows(n, sent)

\* The leader looks at the BecomeLeader that made it the leader
HasWaited(n) ==
    \E m \in messages :
        /\ m.type = "BecomeLeader"
        /\ m.receiver = n
        /\ m.term = state[n].term
        /\ now - m.last_yes >= Wait

AnswerWrite(n, offset) == HasWaited(n) /\ Answer(n, offset)

\* As AnswerRead, but the lease stands for the answers of a majority
AnswerReadAtOnce(n) ==
    /\ IsLeader(n)
    /\ QuorumOffsetIsOfOwnTerm(n)
    /\ HasLease(n)
    /\ Receive(LAMBDA m :
          /\ m.type = "Read"
          /\ Send(ReadResponseMessage(m.read, SubSeq(Log(n), 1, QuorumOffset(n)))))
    /\ UNCHANGED state

AnswerReadEitherWay(n) == AnswerRead(n) \/ AnswerReadAtOnce(n)

\* A read has to wait too, also one that asks a majority. Else the new leader could return
\* a write, and the old one could then answer a later read without it.
AnswerReadAfterWait(n) == HasWaited(n) /\ AnswerReadEitherWay(n)

=============================================================================
