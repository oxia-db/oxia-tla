---- MODULE MutantElectionGoesOn ----
\* A ctl that restarted goes on with the election of the term in meta, and picks again
EXTENDS MCElection
GoOn(c) ==
    /\ ctl' = [ctl EXCEPT ![c] = Electing(meta.term)]
    /\ UNCHANGED <<meta, state, messages, now>>
====
