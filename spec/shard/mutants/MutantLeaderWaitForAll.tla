---- MODULE MutantLeaderWaitForAll ----
\* It waits for every data server, also one that is down
EXTENDS MCLeader
EveryoneHasIt(n, offset) ==
    \A ds \in DataServers \ {n} : state[n].quorum.acknowledged[ds] >= offset
====
