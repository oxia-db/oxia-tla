---- MODULE MutantLeaderAppendsAgain ----
\* It appends a write again when its message comes again
EXTENDS MCReplication
NeverLooks(log, m) == FALSE
====
