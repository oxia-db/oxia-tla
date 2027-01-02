---------------------- MODULE MCTransferLeaseElection ----------------------
(***************************************************************************)
(* MCTransferLease with an election, which has to wait for the lease of    *)
(* the new leader.                                                         *)
(*                                                                         *)
(* It starts when the old leader has just handed over, and nobody else has *)
(* the entry. What came before can't break more than this: the old leader  *)
(* answers no read any more, and a yes that it got only makes ctl wait     *)
(* longer. If it never hands over, it is as in MCLease.                    *)
(***************************************************************************)
EXTENDS MCTransferLease

TransferLeaseElectionSpec ==
    /\ StartsWith(WithTransfer(StartLog))
    /\ [][TransferLeaseNext]_<<vars, now, heartbeat_checkpoint, arrived>>

=============================================================================
