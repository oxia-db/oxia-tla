---- MODULE MutantFencedLongestLog ----
\* ctl chooses the longest log, whatever its last term
EXTENDS MCFencedThreeTerms
IsAsLong(a, b) == a.offset >= b.offset
====
