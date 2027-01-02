---- MODULE MutantTransferClosesEarly ----
\* The old leader closes once a majority has the last entry of its term
EXTENDS MCTransferProgress
MajorityHasTransfer ==
    /\ IsLeader(OldLeader)
    /\ EndsWithTransfer(Log(OldLeader))
    /\ QuorumOffset(OldLeader) = Len(Log(OldLeader))
====
