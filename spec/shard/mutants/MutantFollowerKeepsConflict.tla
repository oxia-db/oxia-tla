---- MODULE MutantFollowerKeepsConflict ----
\* It acknowledges an entry, but has a different one in its place
EXTENDS MCFollower
HasAnyEntry(log, m) == Len(log) >= m.entry.offset
====
