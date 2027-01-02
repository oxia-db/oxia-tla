---- MODULE MutantLeaseEarliestHeartbeat ----
\* ctl waits from the earliest last heartbeat, not from the latest
EXTENDS MCLease
WaitsFromEarliest(responses) == \E m \in responses : now - m.last_heartbeat >= Wait
====
