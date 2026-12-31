------------------------- MODULE MCFencedLostDisk -------------------------
(***************************************************************************)
(* Any replica may lose its disk, at any time. It is gone for good. The    *)
(* new one that takes its place gets the messages for it, so it has the    *)
(* same name here. It isn't created, and nothing creates it.               *)
(*                                                                         *)
(* Without a loss, an empty log can't do harm: no majority counted on that *)
(* replica. So only this model shows why a new one must not answer.        *)
(***************************************************************************)
EXTENDS MCFencedThreeTerms

LoseDisk(n) ==
    /\ state' = [state EXCEPT ![n] = NotMember]
    /\ UNCHANGED <<messages, record>>

LostDiskNext == EagerNext \/ \E n \in Replicas : LoseDisk(n)

LostDiskSpec == Init /\ [][LostDiskNext]_vars

=============================================================================
