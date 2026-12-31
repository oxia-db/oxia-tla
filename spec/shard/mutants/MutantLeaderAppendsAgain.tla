---- MODULE MutantLeaderAppendsAgain ----
\* It appends a write again when its message comes again
EXTENDS MCLeader
NeverLooks(log, m) == FALSE
====
