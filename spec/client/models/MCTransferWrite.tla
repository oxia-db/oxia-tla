-------------------------- MODULE MCTransferWrite --------------------------
(***************************************************************************)
(* A write before a transfer and one after it, while ctl may elect:        *)
(*                                                                         *)
(*   offset  1     2  3         4     5                                    *)
(*   r1      NoOp  x  Transfer              leads term 2, and handed over  *)
(*   r2      NoOp  x  Transfer  NoOp  y     leads term 3                   *)
(*                                                                         *)
(* r1 may answer x, or r2, or the leader that ctl elects for term 4. y is  *)
(* sent once x was answered.                                               *)
(*                                                                         *)
(* It starts when r1 has handed over, and nobody else has x or the last    *)
(* entry. Nothing is lost by that: r1 hands over alone, and the others get *)
(* x before that entry in any case. If r1 is fenced before it hands over,  *)
(* it is as in MCWrite. If it has both writes, they come as x alone does.  *)
(***************************************************************************)
EXTENDS MCWrite, MCTransfer

LogWithFirst == Append(StartLog, [term |-> Stride, offset |-> 2, value |-> First])

Same == UNCHANGED <<now, heartbeat_checkpoint>>

TransferWriteSpec ==
    /\ AllFollowWith(OldLeader, WithTransfer(LogWithFirst))
    /\ [][IF ENABLED SendNew THEN SendNew /\ Same ELSE EagerNextWithTransfer
         ]_<<vars, now, heartbeat_checkpoint>>

=============================================================================
