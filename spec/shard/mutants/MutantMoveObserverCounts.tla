---- MODULE MutantMoveObserverCounts ----
\* The leader counts any two replicas, also the one that observes
EXTENDS MCMove
AnyTwoHave(n, offset) ==
    \E other \in Replicas \ {n} : state[n].quorum.acknowledged[other] >= offset
====
