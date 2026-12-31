---- MODULE MutantLeaderWaitForAll ----
\* It waits for every replica, also one that is down
EXTENDS MCReplication
EveryoneHasIt(n, offset) ==
    \A replica \in Replicas \ {n} : state[n].quorum.acknowledged[replica] >= offset
====
