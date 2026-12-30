---- MODULE MutantFollowerOffsetOnly ----
\* It cuts and appends without checking the term of the entry before
EXTENDS MCFollower
OffsetIsEnough(log, m) == m.previous <= Len(log)
====
