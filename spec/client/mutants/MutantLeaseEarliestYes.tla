---- MODULE MutantLeaseEarliestYes ----
\* ctl gives the new leader the earliest last yes
EXTENDS MCLease
Earliest(times) == CHOOSE time \in times : \A other \in times : time <= other
====
