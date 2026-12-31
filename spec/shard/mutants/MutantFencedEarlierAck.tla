---- MODULE MutantFencedEarlierAck ----
\* A leader counts an Ack for an earlier term
EXTENDS MCFencedFigureEight
OrEarlierAck(n, m) ==
    IF m.type = "Ack" THEN m.term <= state[n].term ELSE m.term = state[n].term
====
