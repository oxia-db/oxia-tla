---- MODULE MutantElectionLeaderAnyway ----
\* ctl writes its leader to meta, also when meta has a newer term by then
EXTENDS MCElection
KeepAnyway(c, m) ==
    /\ meta' = [meta EXCEPT !.leader = m.sender]
    /\ ctl' = [ctl EXCEPT ![c] = Idle(m.term)]
====
