---- MODULE MutantFollowerCut ----
\* It cuts whatever is longer, also after an entry that comes late
EXTENDS MCFollower
CutAfter(log, m) ==
    IF m.entry = NoEntry THEN log
    ELSE Append(SubSeq(log, 1, m.previous), m.entry)
====
