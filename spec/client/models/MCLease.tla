------------------------------ MODULE MCLease ------------------------------
(***************************************************************************)
(* A write and reads over a change of the leader, with leases. The old     *)
(* leader may still hold one, and take a read:                             *)
(*                                                                         *)
(*   offset  1     2     3                                                 *)
(*   r1      NoOp              still leads term 1, and never got x         *)
(*   r2      NoOp  NoOp  x     leads term 2                                *)
(*                                                                         *)
(* r2 must not lead while r1 has its lease: it could show x to a client,   *)
(* by the answer to the write or to a read. So one read is sent after the  *)
(* write was answered, and another one after a first read. The model ends  *)
(* with the answer to either.                                              *)
(*                                                                         *)
(* It starts when all follow r1. MCRead has the start before that. The     *)
(* steps are those of MCFencedThreeTerms, which has fewer states. Each     *)
(* part of its argument was checked again, as time matters here:           *)
(*                                                                         *)
(*   - A tick takes leases away, so it may come at any time. Before it, a  *)
(*     step that only adds still comes at once: a lease counts from the    *)
(*     time in the heartbeat, and not from when it is answered.            *)
(*   - To say yes doesn't only add, whatever the heartbeat was sent for:   *)
(*     the next leader waits longer. So it may come at any time, or never. *)
(*     Another yes of the same replica before the next tick only adds.     *)
(*   - ctl names a leader as soon as it has waited. One named later is as  *)
(*     one that takes its BecomeLeader later. One more answer meanwhile    *)
(*     can only matter if that replica is named, and ctl can also name it  *)
(*     from a majority without one of the others.                          *)
(*   - A restart matters also when no entry is lost, as the replica        *)
(*     doesn't know its checkpoint any more. So a follower that said yes   *)
(*     may restart, and then elect the new leader.                         *)
(*                                                                         *)
(* An answer to a read may come at any time, or never (MCRead). A wait of  *)
(* ctl only makes an election later, so MCWrite still holds.               *)
(***************************************************************************)
EXTENDS MCFencedThreeTerms, Read, TLC

CONSTANTS
    OldLeader,  \* leads term 1. Any replica could, but they are all alike
    FirstRead, AfterRead, AfterWrite,
    LastTick

\* What ctl has in memory: when each of the NewTermResponses arrived, on its own clock
VARIABLE arrived

AfterEither ==
    [read \in {FirstRead, AfterRead, AfterWrite} |->
        CASE read = FirstRead  -> {}
          [] read = AfterRead  -> {FirstRead}
          [] read = AfterWrite -> Values]

\* Once the first read was answered, only the one after it is looked at: a behavior without
\* that answer has the one after the write
IsLookedAt(read) == read = AfterRead \/ Responses(FirstRead) = {}

\* A heartbeat, or a yes to one, does all that the other does. With three replicas one yes
\* is enough, whoever said it
DoesAllOf(m, other) ==
    /\ m.term = other.term
    /\ m.sent >= other.sent
    /\ \A read \in other.reads : IsLookedAt(read) => read \in m.reads

\* It gives no lease any more and is for no read, or another one does more. A heartbeat is
\* also over with a yes that does all that its own would: another yes would only make the
\* next leader wait longer.
IsOver(m) ==
    CASE m.type \in {"Heartbeat", "HeartbeatResponse"} ->
            \/ ~IsRecent(m.sent) /\ \A read \in m.reads : ~IsLookedAt(read)
            \/ \E other \in messages :
                  \/ /\ other.type = m.type
                     /\ DoesAllOf(other, m) /\ ~DoesAllOf(m, other)
                  \/ /\ m.type = "Heartbeat" /\ other.type = "HeartbeatResponse"
                     /\ DoesAllOf(other, m)
      [] m.type = "Read" -> ~IsLookedAt(m.read)
      [] m.type = "WriteResponse" -> Responses(FirstRead) # {}
      [] OTHER -> FALSE

\* ctl named the last leader, so nobody asks for a checkpoint any more
IsLastNamed == meta.term = LastTerm /\ meta.leader # NoLeader

\* Replaces EagerView, so that each step of Adds changes it. None of them answers ctl
LeaseView ==
    <<now, state, meta, IF IsLastNamed THEN <<>> ELSE heartbeat_checkpoint,
      {m \in messages : /\ m.type # "NewTermResponse"
                        /\ IsStillNeeded(m) /\ ~IsOutdated(m) /\ ~IsOver(m)}>>

\* With what ctl makes of the answers. A fenced replica may answer again later, and then
\* tells a longer time, which makes no difference
LeaseViewWithAnswers ==
    LET answers == {m \in NewTermResponses : IsStillNeeded(m)}
    IN <<LeaseView, {[m EXCEPT !.heartbeat_elapsed = arrived[m] - @] : m \in answers}>>

SendsNew == \E m \in messages' \ messages : ~IsOver(m)

AddsMessage ==
    /\ \/ /\ \E value \in Values : Send(WriteMessage(value))
          /\ UNCHANGED <<state, now, heartbeat_checkpoint>>
       \/ \E read \in DOMAIN AnsweredBefore : SendRead(read)
       \/ \E n \in Replicas :
             \/ HandleRead(n)
             \/ SendHeartbeat(n)
             \/ HandleHeartbeat(n) /\ (IsLastNamed \/ UNCHANGED heartbeat_checkpoint)
    /\ UNCHANGED meta
    /\ SendsNew

\* A client takes one answer to a read, whichever it is, so there is no second one.
\* Every log starts with the no-op of term 1, so a first read that returns only that shows
\* nothing.
AnswersOnce ==
    /\ \E n \in Replicas : AnswerRead(n)
    /\ \A read \in DOMAIN AnsweredBefore : Cardinality(Responses(read)') <= 1
    /\ \A m \in Responses(FirstRead)' : Len(m.log) > 1
    /\ UNCHANGED meta

AnswersHeartbeat(n) ==
    /\ ~IsLastNamed
    /\ HandleHeartbeat(n)
    /\ SendsNew
    /\ UNCHANGED meta

Restarts(n) ==
    /\ RestartWithNewCheckpoint(n)
    /\ (n \in Followers /\ heartbeat_checkpoint[n] # 0) \/ Log(n)' # Log(n)
    /\ QuorumOffset(n)' = QuorumOffset(n)
    /\ UNCHANGED meta

\* An answer arrives at once: one that arrives later only makes ctl wait longer
ArrivalTime == now

NotesArrivals ==
    arrived' = [m \in NewTermResponses' |->
                   IF m \in NewTermResponses THEN arrived[m] ELSE ArrivalTime]

NamesLeader ==
    /\ \E responses \in SUBSET NewTermResponses :
          /\ HasWaited(responses, arrived)
          /\ NameLeaderFrom(responses)
    /\ UNCHANGED <<now, heartbeat_checkpoint>>

LeaseNext ==
    LET same == UNCHANGED <<now, heartbeat_checkpoint>>
        adding == {n \in Replicas : ENABLED (same /\ Adds(n))}
    IN /\ Responses(AfterRead) \union Responses(AfterWrite) = {}
       /\ IF ENABLED AddsMessage THEN AddsMessage
          ELSE IF adding # {} THEN \E n \in {CHOOSE n \in adding : TRUE} : same /\ Adds(n)
          ELSE IF meta.leader # NoLeader /\ meta.term < LastTerm THEN StartElection /\ same
          ELSE IF ENABLED NamesLeader THEN NamesLeader
          ELSE \/ now < LastTick /\ Tick /\ UNCHANGED meta
               \/ AnswersOnce
               \/ \E n \in Replicas :
                    \* A restart also changes heartbeat_checkpoint, so it is in Restarts
                    \/ Chooses(n) /\ ~Restart(n) /\ same
                    \/ AnswersHeartbeat(n)
                    \/ Restarts(n)
       /\ NotesArrivals

WithNoOp == [WithEntry(Fence(NotMember, 1), NoOp) EXCEPT !.storage.quorum_offset = 1]

\* The old leader leads term 1, and the others follow it
AllFollow ==
    /\ state = [n \in Replicas |->
           IF n = OldLeader THEN Lead(WithNoOp, {Ensemble}) ELSE Follow(WithNoOp)]
    /\ messages = {}
    /\ meta = [term |-> 1, leader |-> OldLeader]
    /\ StartTime
    /\ arrived = [m \in {} |-> 0]

LeaseSpec == AllFollow /\ [][LeaseNext]_<<vars, now, heartbeat_checkpoint, arrived>>

\* The others are alike at the start
OthersAreAlike == Permutations(Replicas \ {OldLeader})

=============================================================================
