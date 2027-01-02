---- MODULE MutantElectionNeverAsks ----
\* ctl never asks who leads: after a restart it waits forever, while the shard has a leader
EXTENDS MCElectionProgress
NeverAsks(c) == FALSE
====
