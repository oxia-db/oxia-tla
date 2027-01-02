---- MODULE MutantElectionNoWait ----
\* ctl picks a leader without waiting
EXTENDS MCElectionLease
NeverWaits(responses, arrival) == TRUE
====
