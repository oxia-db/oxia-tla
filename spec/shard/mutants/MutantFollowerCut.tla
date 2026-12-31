---- MODULE MutantFollowerCut ----
\* It cuts whatever is longer, also after an entry that comes late
EXTENDS MCFollower
CutAfter(log, m) == Append(SubSeq(log, 1, m.entry.offset - 1), m.entry)
====
