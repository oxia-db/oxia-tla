---- MODULE MutantFollowerGap ----
\* It takes an entry without the one before it, and puts it at the end of its log
EXTENDS MCFollower
Anything(log, m) == TRUE
PutAtEnd(log, m) == IF HasEntry(log, m) THEN log ELSE Append(log, m.entry)
====
