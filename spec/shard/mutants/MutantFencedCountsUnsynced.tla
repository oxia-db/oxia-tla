---- MODULE MutantFencedCountsUnsynced ----
\* A leader counts itself for an entry that its disk doesn't have yet
EXTENDS MCFencedThreeTerms
FromNoOp(n) ==
    IF IsLeader(n)
    THEN {offset \in 1..Len(Log(n)) : Log(n)[offset].term = state[n].term}
    ELSE {Len(Log(n))}
====
