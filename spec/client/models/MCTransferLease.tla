-------------------------- MODULE MCTransferLease --------------------------
(***************************************************************************)
(* Two reads over a transfer, with leases. The old leader may still have   *)
(* one when it hands over, and take the second read:                       *)
(*                                                                         *)
(*   offset  1     2         3                                             *)
(*   r1      NoOp  Transfer        led term 2, and may have a lease        *)
(*   r2      NoOp  Transfer  NoOp  leads term 3 without a wait, and        *)
(*                                 answered the first read                 *)
(*                                                                         *)
(* No write is needed: the no-op of r2 shows an answer that is too old.    *)
(* The steps are those of MCLease and MCTransfer, and their arguments hold *)
(* together: a transfer doesn't look at the time or at a read, and a read  *)
(* only looks at a transfer in Serves. More heartbeats and reads before it *)
(* only add.                                                               *)
(***************************************************************************)
EXTENDS MCLease, MCTransfer

SecondAfterFirst ==
    [read \in {FirstRead, AfterRead} |-> IF read = FirstRead THEN {} ELSE {FirstRead}]

TransferLeaseNext ==
    \/ LeaseNext /\ ~RestartsAtTheEnd
    \/ /\ Responses(AfterRead) = {}
       /\ ~ENABLED AddsMessage
       /\ \A n \in Replicas : ~ENABLED (UNCHANGED <<now, heartbeat_checkpoint>> /\ Adds(n))
       /\ Transfers
       /\ UNCHANGED arrived

StartsWith(log) ==
    /\ AllFollowWith(OldLeader, log)
    /\ arrived = [m \in {} |-> 0]

TransferLeaseSpec ==
    StartsWith(StartLog) /\ [][TransferLeaseNext]_<<vars, now, heartbeat_checkpoint, arrived>>

=============================================================================
