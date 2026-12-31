---- MODULE MutantFencedNewestTerm ----
\* ctl chooses the newest last term, whatever its offset
EXTENDS MCFencedThreeTerms
IsAsNew(a, b) == a.term >= b.term
====
