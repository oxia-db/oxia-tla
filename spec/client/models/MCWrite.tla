------------------------------ MODULE MCWrite ------------------------------
(***************************************************************************)
(* Two writes, one after the other, over a change of the leader. The old   *)
(* leader may still lead, and take the second write:                       *)
(*                                                                         *)
(*   offset  1     2     3                                                 *)
(*   r1      NoOp  y           still leads term 1, and never got x         *)
(*   r2      NoOp  NoOp  x     leads term 2, and answered x                *)
(*                                                                         *)
(* y was sent after x was answered, but r1 has it at a lower offset. So r1 *)
(* must never answer it.                                                   *)
(*                                                                         *)
(* The steps are those of MCFencedThreeTerms, which has fewer states. Its  *)
(* argument holds with a client too. A Write only adds a message, and no   *)
(* step needs it to be missing. So it is sent at once: a leader can still  *)
(* take it much later. An answer comes at once too, so no write is sent    *)
(* later than it could be.                                                 *)
(***************************************************************************)
EXTENDS MCFencedThreeTerms, Write

CONSTANTS
    OldLeader,  \* leads term 1. Any replica could, but they are all alike
    First, Second

FirstThenSecond == <<First, Second>>

\* The election of term 1 is over. The others join term 1 with an Append of its leader, or
\* go to term 2 without it
TermOneStarts ==
    /\ state = [n \in Replicas |->
           IF n = OldLeader
           THEN Lead(WithEntry(Fence(NotMember, 1), NoOp), {Replicas})
           ELSE NotMember]
    /\ messages = {}
    /\ meta = [term |-> 1, leader |-> OldLeader]

SendNew ==
    /\ \E i \in DOMAIN Writes : SendWrite(i)
    /\ messages' # messages
    /\ UNCHANGED meta

WriteNext == IF ENABLED SendNew THEN SendNew ELSE EagerNext

WriteSpec == TermOneStarts /\ [][WriteNext]_vars

=============================================================================
