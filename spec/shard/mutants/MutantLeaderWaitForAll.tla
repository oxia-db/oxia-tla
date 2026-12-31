---- MODULE MutantLeaderWaitForAll ----
\* It waits for every data server, also one that is down
EXTENDS MCLeader
EveryoneHasIt(n, offset) == KnownHolders(n, offset) = DataServers
====
