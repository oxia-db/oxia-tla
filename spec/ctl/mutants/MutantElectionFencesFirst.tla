---- MODULE MutantElectionFencesFirst ----
\* ctl fences the replicas in the next term before it writes that term to meta
EXTENDS MCElection
FenceNext(c) ==
    /\ ctl[c].term < LastTerm
    /\ messages' = messages \union {NewTermMessage(n, ctl[c].term + 1) : n \in Ensemble}
    /\ UNCHANGED <<meta, ctl, state, now>>
====
