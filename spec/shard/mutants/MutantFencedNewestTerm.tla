---- MODULE MutantFencedNewestTerm ----
\* ctl chooses the newest last term, whatever its offset
EXTENDS MCFencedEager
IsAsNew(a, b) == a.term >= b.term
====
