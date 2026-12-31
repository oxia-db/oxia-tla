---- MODULE MutantLeaderOneEnsemble ----
\* While the members change, a majority of one ensemble is enough
EXTENDS MCReplication
EitherEnsemble(n, offset) ==
    LET holders == {n} \union {replica \in Replicas : state[n].quorum.acknowledged[replica] >= offset}
    IN \E ensemble \in state[n].quorum.ensembles : IsMajority(holders, ensemble)
====
