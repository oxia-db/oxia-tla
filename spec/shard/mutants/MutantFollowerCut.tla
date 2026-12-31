---- MODULE MutantFollowerCut ----
\* It cuts whatever is longer, also after an entry that comes late
EXTENDS MCFollower
AlwaysCut(log, m) == Append(SubSeq(log, 1, m.previous.offset), m.entry)
====
