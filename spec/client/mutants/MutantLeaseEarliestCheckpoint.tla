---- MODULE MutantLeaseEarliestCheckpoint ----
\* ctl waits from the earliest checkpoint, not from the latest
EXTENDS MCLease
WaitsFromEarliest(responses, arrival) ==
    \E m \in responses : m.heartbeat_elapsed + (now - arrival[m]) >= Wait
====
