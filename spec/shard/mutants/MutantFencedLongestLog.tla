---- MODULE MutantFencedLongestLog ----
\* ctl chooses the longest log, whatever its last term
EXTENDS MCFencedEager
IsAsLong(a, b) == a.offset >= b.offset
====
