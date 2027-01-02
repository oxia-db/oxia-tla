---- MODULE MutantReadEarlierHeartbeat ----
\* The leader counts the answers to the Heartbeat of an earlier read
EXTENDS MCRead
MajorityFollowedOnce(n, read) == MajoritySaidYes(n, LAMBDA m : TRUE)
====
