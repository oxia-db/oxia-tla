---- MODULE MutantFollowerKeepsConflict ----
\* It acknowledges an entry, but has a different one in its place
EXTENDS MCFollower
Never(log, m) == FALSE
====
