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
(* It starts when all follow r1. The steps are those of                    *)
(* MCFencedThreeTerms, which has fewer states. Each part of its argument   *)
(* was looked at again, as time matters here:                              *)
(*                                                                         *)
(*   - A Read only adds a message, so it comes at once. Its answer shows   *)
(*     how far the quorum offset was, so it may come at any time or never. *)
(*   - A tick takes leases away, so it may come at any time. Before it, a  *)
(*     step that only adds still comes at once: a lease counts from the    *)
(*     time in the Append, and not from when the Ack comes.                *)
(*   - An Ack doesn't only add: the next leader waits longer. So it may    *)
(*     come at any time, or never. Another Ack of the same replica before  *)
(*     the next tick only adds.                                            *)
(*   - ctl names a leader as soon as it has waited. One named later is as  *)
(*     one that takes its BecomeLeader later. One more answer meanwhile    *)
(*     can only matter if that replica is named, and ctl can also name it  *)
(*     from a majority without one of the others.                          *)
(*   - A restart matters also when no entry is lost, as the replica        *)
(*     doesn't know its checkpoint any more. So a follower that sent an    *)
(*     Ack may restart, and then elect the new leader.                     *)
(*                                                                         *)
(* A wait of ctl only makes an election later, so MCWrite still holds.     *)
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

\* Once the first read was answered, only the one after it counts here: a behavior without
\* that answer has the one after the write
IsLookedAt(read) == read = AfterRead \/ Responses(FirstRead) = {}

\* ctl named the last leader, so nobody asks for a checkpoint any more
IsLastNamed == meta.term = LastTerm /\ meta.leader # NoLeader

-----------------------------------------------------------------------------
(* Fewer states                                                            *)

\* When an Append was sent matters only as long as it gives a lease
RecentOrNever(sent) == IF IsRecent(sent) THEN sent ELSE 0

StateView ==
    [n \in Replicas |->
        LET s == [state[n] EXCEPT !.heartbeat_checkpoint = IF IsLastNamed THEN 0 ELSE @]
        IN IF IsLeader(n)
           THEN [s EXCEPT !.quorum.sent = [m \in Replicas |-> RecentOrNever(@[m])]]
           ELSE s]

\* The other Append has the same entry, and tells at least as much
TellsAllOf(other, m) ==
    /\ other.type = "Append"
    /\ other.quorum_offset >= m.quorum_offset
    /\ RecentOrNever(other.sent) >= RecentOrNever(m.sent)
    /\ [other EXCEPT !.quorum_offset = m.quorum_offset, !.sent = m.sent] = m

\* Nobody uses the message, or another one does more
IsOver(m) ==
    CASE m.type = "Append" ->
            \/ ~IsStillNeeded(m)
            \/ \E other \in messages : TellsAllOf(other, m) /\ ~TellsAllOf(m, other)
      [] m.type = "Ack" ->
            \A n \in Leaders :
                m.term = state[n].term =>
                    /\ m.offset <= state[n].quorum.acknowledged[m.sender]
                    /\ RecentOrNever(m.sent) <= state[n].quorum.sent[m.sender]
      [] m.type = "Read" -> ~IsLookedAt(m.read)
      [] m.type = "WriteResponse" -> Responses(FirstRead) # {}
      [] OTHER -> ~IsStillNeeded(m)

MessageView(m) ==
    IF m.type \in {"Append", "Ack"} THEN [m EXCEPT !.sent = RecentOrNever(@)] ELSE m

\* Replaces EagerView, so that each step of Adds changes it. None of them answers ctl
LeaseView ==
    <<now, StateView, meta,
      {MessageView(m) : m \in {m \in messages : m.type # "NewTermResponse" /\ ~IsOver(m)}}>>

\* With what ctl makes of the answers. A fenced replica may answer again later, and then
\* tells a longer time, which makes no difference
LeaseViewWithAnswers ==
    LET answers == {m \in NewTermResponses : IsStillNeeded(m)}
    IN <<LeaseView, {[m EXCEPT !.heartbeat_elapsed = arrived[m] - @] : m \in answers}>>

-----------------------------------------------------------------------------

ClientSends ==
    /\ \/ \E value \in Values : Send(WriteMessage(value)) /\ UNCHANGED <<state, now>>
       \/ \E read \in DOMAIN AnsweredBefore : SendRead(read)
    /\ UNCHANGED meta
    /\ \E m \in messages' \ messages : ~IsOver(m)

\* A step of Adds, where an Ack doesn't make the next leader wait longer
AddsOnly(n) ==
    /\ UNCHANGED now
    /\ Adds(n)
    /\ IsLastNamed \/ CheckpointOf(state[n])' = CheckpointOf(state[n])

\* A client takes one answer to a read, whichever it is, so there is no second one.
\* Every log starts with the no-op of term 1, so a first read that returns only that shows
\* nothing.
AnswersOnce ==
    /\ \E n \in Replicas : AnswerRead(n)
    /\ \A read \in DOMAIN AnsweredBefore : Cardinality(Responses(read)') <= 1
    /\ \A m \in Responses(FirstRead)' : Len(m.log) > 1
    /\ UNCHANGED meta

\* It forgets its checkpoint. Chooses has the restart that loses an entry
ForgetsCheckpoint(n) ==
    /\ ~IsLastNamed
    /\ n \in Followers
    /\ CheckpointOf(state[n]) # 0
    /\ Restart(n)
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
    /\ UNCHANGED now

LeaseNext ==
    LET adding == {n \in Replicas : ENABLED AddsOnly(n)}
    IN /\ Responses(AfterRead) \union Responses(AfterWrite) = {}
       /\ IF ENABLED ClientSends THEN ClientSends
          ELSE IF adding # {} THEN \E n \in {CHOOSE n \in adding : TRUE} : AddsOnly(n)
          ELSE IF meta.leader # NoLeader /\ meta.term < LastTerm
               THEN StartElection /\ UNCHANGED now
          ELSE IF ENABLED NamesLeader THEN NamesLeader
          ELSE \/ now < LastTick /\ Tick /\ UNCHANGED meta
               \/ AnswersOnce
               \/ \E n \in Replicas :
                    (Chooses(n) \/ ForgetsCheckpoint(n)) /\ UNCHANGED now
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

LeaseSpec == AllFollow /\ [][LeaseNext]_<<vars, now, arrived>>

\* The others are alike at the start
OthersAreAlike == Permutations(Replicas \ {OldLeader})

=============================================================================
