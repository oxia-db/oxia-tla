---- MODULE MutantLeaderOneEnsemble ----
\* While the members change, a majority of one ensemble is enough
EXTENDS MCLeader
EitherEnsemble(n, offset) ==
    \E ensemble \in state[n].quorum.ensembles :
        IsMajority(KnownHolders(n, offset), ensemble)
====
