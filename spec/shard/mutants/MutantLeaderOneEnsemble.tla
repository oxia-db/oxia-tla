---- MODULE MutantLeaderOneEnsemble ----
\* While the members change, a majority of one ensemble is enough
EXTENDS MCReplication
EitherEnsemble(n, offset) ==
    LET holders == {n} \union {ds \in DataServers : state[n].quorum.acknowledged[ds] >= offset}
    IN \E ensemble \in state[n].quorum.ensembles : IsMajority(holders, ensemble)
====
