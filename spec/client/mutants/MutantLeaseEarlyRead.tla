---- MODULE MutantLeaseEarlyRead ----
\* The new leader doesn't wait before it answers a read
EXTENDS MCLease
NeverWaits(n) == TRUE
====
