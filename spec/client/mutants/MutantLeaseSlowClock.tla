---- MODULE MutantLeaseSlowClock ----
\* The clock of the leader is so slow that a lease lasts longer than the wait
EXTENDS MCLease
LastsLonger(stamp) == now - stamp <= Wait
====
