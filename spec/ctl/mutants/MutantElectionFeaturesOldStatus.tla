---- MODULE MutantElectionFeaturesOldStatus ----
\* ctl writes to meta what an old status tells, and drops what it knew
EXTENDS MCElectionFeatures
KeepLast(c, m, features) ==
    /\ meta.term = m.term
    /\ meta' = [meta EXCEPT !.leader = m.sender, !.features = features]
    /\ ctl' = [ctl EXCEPT ![c] = Idle(m.term)]
====
