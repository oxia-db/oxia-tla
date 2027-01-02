---- MODULE MutantReadEarlyOffset ----
\* The leader answers before its quorum offset is at an entry of its own term
EXTENDS MCLease
AnyOffset(n) == TRUE
====
