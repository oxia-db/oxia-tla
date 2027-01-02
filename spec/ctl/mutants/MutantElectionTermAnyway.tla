---- MODULE MutantElectionTermAnyway ----
\* ctl writes its term to meta, also when meta has another one by then
EXTENDS MCElection
NewTermAnyway(c) ==
    /\ meta' = [meta EXCEPT !.term = ctl[c].term + 1, !.leader = NoLeader]
    /\ ctl' = [ctl EXCEPT ![c] = Electing(ctl[c].term + 1)]
    /\ UNCHANGED <<state, messages, now>>
====
