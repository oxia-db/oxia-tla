---- MODULE MutantLeaseNoWait ----
\* ctl names a new leader without waiting
EXTENDS MCLease
NeverWaits(responses, arrival) == TRUE
====
