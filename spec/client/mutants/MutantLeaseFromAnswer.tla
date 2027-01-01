---- MODULE MutantLeaseFromAnswer ----
\* The leader counts the lease from when the answers come
EXTENDS MCLease
\* An answer may come at any time, so also just now
HasJustCome(sent) == TRUE
====
