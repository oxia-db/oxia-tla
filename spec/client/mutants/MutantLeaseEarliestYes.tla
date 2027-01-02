---- MODULE MutantLeaseEarliestYes ----
\* ctl waits from the earliest last yes, not from the latest
EXTENDS MCLease
WaitsFromEarliest(responses) == \E m \in responses : now - m.last_yes >= Wait
====
