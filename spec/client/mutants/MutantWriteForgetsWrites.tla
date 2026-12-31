---- MODULE MutantWriteForgetsWrites ----
\* A new leader only knows the writes that it appended itself. The last entry of a leader
\* is of its own term
EXTENDS MCWrite
AppendedInItsTerm(log, m) ==
    \E i \in 1..Len(log) : log[i].value = m.value /\ log[i].term = log[Len(log)].term
====
