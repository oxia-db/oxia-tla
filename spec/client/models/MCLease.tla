------------------------------ MODULE MCLease ------------------------------
(***************************************************************************)
(* A write and reads over a change of the leader, with leases. The old     *)
(* leader may still hold one, and take a read:                             *)
(*                                                                         *)
(*   offset  1     2     3                                                 *)
(*   r1      NoOp              still leads term 1, and never got x         *)
(*   r2      NoOp  NoOp  x     leads term 2                                *)
(*                                                                         *)
(* r2 must not show x to a client while r1 has its lease, whether by the   *)
(* answer to the write or to a read. So one read is sent after the write   *)
(* was answered, and another one after a first read. The model ends with   *)
(* the answer to either.                                                   *)
(*                                                                         *)
(* It starts when all follow r1. MCRead has the start before that. The     *)
(* steps are those of MCFencedThreeTerms, which has fewer states. Each     *)
(* part of its argument was checked again, as time matters here:           *)
(*                                                                         *)
(*   - A tick takes leases away, so it may come at any time. Before it, a  *)
(*     step that only adds still comes at once: a lease counts from the    *)
(*     time in the heartbeat, and not from when it is answered.            *)
(*   - To say yes doesn't only add: the next leader waits longer. So it    *)
(*     may come at any time, or never.                                     *)
(*   - To say yes for a read does come at once. It gives no lease here, so *)
(*     the model doesn't even record it. A real replica does, and the next *)
(*     leader then only waits longer.                                      *)
(*   - An answer to a write comes at once, but after the wait.             *)
(*   - ctl still goes on as soon as it can. A replica may take a NewTerm   *)
(*     much later, and one more answer only makes the wait longer.         *)
(*   - A restart matters also when no entry is lost, as the replica        *)
(*     doesn't know its last yes any more. So a follower that said yes may *)
(*     restart, and then elect the new leader.                             *)
(*                                                                         *)
(* An answer to a read may come at any time, or never (MCRead). A wait     *)
(* only makes the answer to a write later, so MCWrite still holds.         *)
(***************************************************************************)
EXTENDS MCFencedThreeTerms, Read, Lease, TLC

CONSTANTS
    OldLeader,  \* leads term 1. Any replica could, but they are all alike
    FirstRead, AfterRead, AfterWrite,
    LastTick

AfterEither ==
    [read \in {FirstRead, AfterRead, AfterWrite} |->
        CASE read = FirstRead  -> {}
          [] read = AfterRead  -> {FirstRead}
          [] read = AfterWrite -> Values]

\* A heartbeat is named by a read, or by the time when it was sent
IsForRead(m) == m.read \in DOMAIN AnsweredBefore

\* A follower said yes to a heartbeat that was sent then, or later. With three replicas one
\* is enough for the lease, so another yes would only make the next leader wait longer
HasYesSince(term, sent) ==
    \E m \in messages :
        /\ m.type = "HeartbeatResponse"
        /\ m.term = term
        /\ ~IsForRead(m)
        /\ m.read >= sent

\* It gives no lease any more, or is for an operation that isn't looked at any more. Once
\* the first read was answered, only the one after it is: a behavior without that answer
\* has the one after the write
IsOver(m) ==
    CASE m.type = "Heartbeat" /\ ~IsForRead(m) ->
            ~IsRecent(m.read) \/ HasYesSince(m.term, m.read)
      [] m.type = "HeartbeatResponse" /\ ~IsForRead(m) ->
            ~IsRecent(m.read) \/ HasYesSince(m.term, m.read + 1)
      [] m.type \in {"Read", "Heartbeat", "HeartbeatResponse"} /\ IsForRead(m) ->
            Responses(FirstRead) # {} /\ m.read # AfterRead
      [] m.type = "WriteResponse" -> Responses(FirstRead) # {}
      [] OTHER -> FALSE

\* ctl named the last leader, so nobody asks for a last yes any more
IsLastNamed == meta.term = LastTerm /\ meta.leader # NoLeader

\* Replaces EagerView, so that each step of Adds changes it
LeaseView ==
    <<now, state, meta, IF IsLastNamed THEN <<>> ELSE last_yes,
      {m \in messages : IsStillNeeded(m) /\ ~IsOutdated(m) /\ ~IsOver(m)}>>

NewMessages == messages' \ messages

AnswersHeartbeatInUse ==
    \E m \in NewMessages : ~IsForRead(m) /\ ~IsOver(HeartbeatMessage(m.term, m.read))

AddsMessage ==
    /\ \/ \E value \in Values : Send(WriteMessage(value)) /\ UNCHANGED state
       \/ \E read \in DOMAIN AnsweredBefore : SendRead(read)
       \/ \E n \in Replicas :
             \/ HandleRead(n)
             \/ SendHeartbeat(n)
             \/ HandleHeartbeat(n) /\ \/ \A m \in NewMessages : IsForRead(m)
                                      \/ IsLastNamed /\ AnswersHeartbeatInUse
    /\ UNCHANGED <<meta, now, last_yes>>
    /\ \E m \in NewMessages : ~IsOver(m)

\* A client takes one answer to a read, whichever it is, so there is no second one.
\* Every log starts with the no-op of term 1, so a first read that returns only that shows
\* nothing.
AnswersOnce ==
    /\ \E n \in Replicas : AnswerReadAfterWait(n)
    /\ \A read \in DOMAIN AnsweredBefore : Cardinality(Responses(read)') <= 1
    /\ \A m \in Responses(FirstRead)' : Len(m.log) > 1
    /\ UNCHANGED <<meta, now, last_yes>>

SaysYes(n) ==
    /\ ~IsLastNamed
    /\ SayYes(n)
    /\ AnswersHeartbeatInUse
    /\ UNCHANGED <<meta, now>>

Restarts(n) ==
    /\ RestartWithoutLastYes(n)
    /\ (n \in Followers /\ last_yes[n] # 0) \/ Log(n)' # Log(n)
    /\ QuorumOffset(n)' = QuorumOffset(n)
    /\ UNCHANGED <<meta, now>>

LeaseNext ==
    LET same == UNCHANGED <<now, last_yes>>
        adding == {n \in Replicas : ENABLED (same /\ Adds(n))}
    IN /\ Responses(AfterRead) \union Responses(AfterWrite) = {}
       /\ IF ENABLED AddsMessage THEN AddsMessage
          ELSE IF adding # {} THEN \E n \in {CHOOSE n \in adding : TRUE} : same /\ Adds(n)
          ELSE IF meta.leader # NoLeader /\ meta.term < LastTerm THEN StartElection /\ same
          ELSE IF meta.leader = NoLeader /\ IsEnough(NewTermResponses) THEN NameLeader /\ same
          ELSE \/ now < LastTick /\ Tick /\ UNCHANGED meta
               \/ AnswersOnce
               \/ \E n \in Replicas : (Chooses(n) /\ same) \/ SaysYes(n) \/ Restarts(n)

WithNoOp == [WithEntry(Fence(NotMember, 1), NoOp) EXCEPT !.storage.quorum_offset = 1]

\* The old leader leads term 1, and the others follow it
AllFollow ==
    /\ state = [n \in Replicas |->
           IF n = OldLeader THEN Lead(WithNoOp, {Ensemble}) ELSE Follow(WithNoOp)]
    /\ messages = {BecomeLeaderMessage(OldLeader, 1, Ensemble, 0)}
    /\ meta = [term |-> 1, leader |-> OldLeader]
    /\ StartTime

LeaseSpec == AllFollow /\ [][LeaseNext]_<<vars, now, last_yes>>

\* The others are alike at the start
OthersAreAlike == Permutations(Replicas \ {OldLeader})

=============================================================================
