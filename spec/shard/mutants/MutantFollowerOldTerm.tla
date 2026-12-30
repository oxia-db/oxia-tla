---- MODULE MutantFollowerOldTerm ----
\* It takes entries of the leader of an earlier term
EXTENDS MCFollower
AnyTerm(n, m) == m.term <= state[n].term
====
