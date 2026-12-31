---- MODULE MutantFollowerOffsetOnly ----
\* It cuts and appends without checking the term of the entry before
EXTENDS MCFollower
OffsetIsEnough(log, m) == Len(log) >= m.entry.offset - 1
====
