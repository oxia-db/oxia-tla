---- MODULE MutantLeaseEarliestStamp ----
\* ctl waits from the earliest lease stamp, not from the latest
EXTENDS MCLease
WaitsFromEarliest(responses, arrival) ==
    \E m \in responses : m.lease_elapsed + (now - arrival[m]) >= Wait
====
