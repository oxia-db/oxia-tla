---- MODULE MutantFencedTermTwice ----
\* ctl uses a term twice
EXTENDS MCFenced
SameTerm == Max(1, record.term)
====
