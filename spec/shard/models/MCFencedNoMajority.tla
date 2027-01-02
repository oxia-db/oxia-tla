------------------------- MODULE MCFencedNoMajority -------------------------
(***************************************************************************)
(* A shard that lost a majority of its ensemble gets no leader any more.   *)
(* It locks down, rather than lose a write.                                *)
(*                                                                         *)
(* Say r1 led term 1, and r1 and r2 have x. Both are gone. r3 is left, and *)
(* doesn't know whether it misses a write: it does. r4 is new and empty.   *)
(* If the answers of r3 and r4 were enough, r3 would lead without x. r4    *)
(* isn't in the ensemble, so only r3 counts, and one of three is no        *)
(* majority.                                                               *)
(*                                                                         *)
(* This is about each election that starts after the loss. In one that was *)
(* running, an answer that a replica gave before it was lost still counts. *)
(* It was true, so a leader elected with it has every entry up to a quorum *)
(* offset (MCFencedLostDisk).                                              *)
(*                                                                         *)
(* What is gone takes no step. Its disk may be lost, or it may only be     *)
(* down: an election sees no difference, as no answer comes. If it comes   *)
(* back with its disk, it isn't lost any more. That isn't here.            *)
(***************************************************************************)
EXTENDS MCFenced

CONSTANTS
    Survivor,   \* the only replica of the ensemble that is left
    Newcomer,   \* a replica outside the ensemble, without storage at first
    OldValue    \* a write of term 1, which a majority had. Any other value is a write
                \* that no replica has yet

\* The ensemble
Members == Replicas \ {Newcomer}

ASSUME
    /\ Survivor \in Members
    /\ ~IsMajority({Survivor}, Members)
    /\ OldValue \in Values

OldLog == <<[term |-> 1, offset |-> 1, value |-> NoOp, features |-> {}],
            [term |-> 1, offset |-> 2, value |-> OldValue, features |-> {}]>>

\* Fenced in term 1, with the old log up to an offset
WithOldLog(offset) ==
    [AsFenced(NotMember, 1) EXCEPT !.storage.log = SubSeq(OldLog, 1, offset)]

\* What was sent in term 1, and may still come. The Acks count for a survivor that leads
OldMessages(leader) ==
    {WriteMessage(value) : value \in Values}
    \union {NewTermMessage(n, 1) : n \in Members}
    \union [type: {"NewTermResponse"}, term: {1}, sender: Members,
            last_entry: {BeforeFirst}, lease_elapsed: {0},
            supported: {{}}, features: {{}}]
    \union {BecomeLeaderMessage(leader, 1, Members, {})}
    \union {AppendMessage(1, OldLog, offset, quorum_offset) :
               offset \in 1..Len(OldLog), quorum_offset \in 0..Len(OldLog)}
    \union [type: {"Ack"}, term: {1}, sender: Members \ {Survivor},
            offset: 1..Len(OldLog), stamp: {0}]

(***************************************************************************)
(* Any replica of the ensemble led term 1. The survivor has any part of    *)
(* the leader's log. It may also be the leader itself: it then has all of  *)
(* it, and goes on to lead term 1 until a newer term fences it.            *)
(***************************************************************************)
MajorityIsLost ==
    \E leader \in Members, held \in 0..Len(OldLog) :
        /\ leader = Survivor => held = Len(OldLog)
        /\ state = [n \in Replicas |->
               CASE n = Newcomer -> NotMember
                 [] n = leader   -> [AsLeader(WithOldLog(Len(OldLog)), {Members}) EXCEPT
                                        !.storage.quorum_offset = Len(OldLog)]
                 [] OTHER        -> AsFollower(WithOldLog(
                                        IF n = Survivor THEN held ELSE Len(OldLog)))]
        /\ messages = OldMessages(leader)
        /\ meta = [term |-> 1, leader |-> leader]

NoMajorityNext ==
    \/ StartElection
    \/ NameLeader
    \/ \E n \in {Survivor, Newcomer} : (ReplicaRuns(n) \/ Restart(n)) /\ UNCHANGED meta

NoMajoritySpec == MajorityIsLost /\ [][NoMajorityNext]_vars

-----------------------------------------------------------------------------
(* What must always hold *)

\* ctl names no leader after term 1, and no replica leads such a term
NoNewLeader ==
    /\ meta.term > 1 => meta.leader = NoLeader
    /\ \A n \in Leaders : state[n].term = 1

\* The old leader may still answer the old write, which a majority had. It may append a
\* new one, and the newcomer may take it, but no majority has it: nobody answers it.
NoNewWriteIsAnswered ==
    \A m \in messages : m.type = "WriteResponse" => m.value = OldValue

=============================================================================
