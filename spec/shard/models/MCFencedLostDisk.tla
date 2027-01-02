------------------------- MODULE MCFencedLostDisk -------------------------
(***************************************************************************)
(* Any replica may lose its disk, at any time. It is gone for good, and    *)
(* takes no message any more: it stays in a term after the last one. Who   *)
(* takes its place has another name, and isn't here.                       *)
(***************************************************************************)
EXTENDS MCFencedThreeTerms

LoseDisk(n) ==
    /\ state' = [state EXCEPT ![n] = AsFenced(NotMember, LastTerm + 1)]
    /\ UNCHANGED <<messages, meta>>

LostDiskNext == EagerNext \/ \E n \in Replicas : LoseDisk(n)

LostDiskSpec == Init /\ [][LostDiskNext]_vars

=============================================================================
