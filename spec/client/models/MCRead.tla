------------------------------- MODULE MCRead -------------------------------
(***************************************************************************)
(* A write and two reads over a change of the leader, without leases, so   *)
(* no time passes and each read asks a majority. The first read may        *)
(* come at any time, also while the write has no answer yet. The second is *)
(* sent after both were answered. The old leader may still lead, and take  *)
(* it:                                                                     *)
(*                                                                         *)
(*   offset  1     2     3                                                 *)
(*   r1      NoOp              still leads term 1, and never got x         *)
(*   r2      NoOp  NoOp  x     leads term 2, and answered x                *)
(*                                                                         *)
(* The steps are those of MCFencedThreeTerms, which has fewer states. Its  *)
(* argument holds with reads too:                                          *)
(*                                                                         *)
(*   - A Read, a Heartbeat and its response only add a message, and no     *)
(*     step needs one to be missing. So they come at once.                 *)
(*   - A ReadResponse shows how far the quorum offset was, so it does      *)
(*     matter when it comes. It may come at any time, or never.            *)
(*   - That model hides that a follower may have a lower quorum offset. A  *)
(*     read never returns it: the leader first moves its own.              *)
(*   - EagerView keeps every message of a read.                            *)
(***************************************************************************)
EXTENDS MCFencedThreeTerms, Read, TLC

CONSTANTS
    OldLeader,  \* leads term 1. Any replica could, but they are all alike
    FirstRead, SecondRead

SecondAfterAll ==
    [read \in {FirstRead, SecondRead} |->
        IF read = FirstRead THEN {} ELSE {FirstRead} \union Values]

AddsMessage ==
    /\ \/ \E value \in Values : Send(WriteMessage(value)) /\ UNCHANGED state
       \/ \E read \in DOMAIN AnsweredBefore : SendRead(read)
       \/ \E n \in Replicas : HandleRead(n) \/ HandleHeartbeat(n)
    /\ messages' # messages
    /\ UNCHANGED meta

\* A client takes one answer to a read, whichever it is, so there is no second one
AnswersOnce ==
    /\ \E n \in Replicas : AnswerRead(n)
    /\ \A read \in DOMAIN AnsweredBefore : Cardinality(Responses(read)') <= 1
    /\ UNCHANGED meta

\* The invariant needs no answer after the one to the second read, so the model ends there
ReadNext ==
    /\ Responses(SecondRead) = {}
    /\ UNCHANGED <<now, heartbeat_checkpoint>>
    /\ IF ENABLED AddsMessage THEN AddsMessage ELSE EagerNext \/ AnswersOnce

ReadSpec ==
    /\ TermOneStarts(OldLeader)
    /\ StartTime
    /\ [][ReadNext]_<<vars, now, heartbeat_checkpoint>>

\* The others are alike at the start. EagerNext picks one of them, but any would do
OthersAreAlike == Permutations(Replicas \ {OldLeader})

=============================================================================
