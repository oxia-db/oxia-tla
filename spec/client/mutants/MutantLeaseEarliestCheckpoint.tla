---- MODULE MutantLeaseEarliestCheckpoint ----
\* ctl waits from the earliest checkpoint, not from the latest
EXTENDS MCLease
WaitsFromEarliest(responses) == \E m \in responses : now - m.heartbeat_checkpoint >= Wait
====
