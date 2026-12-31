---- MODULE MutantFencedEarlierAck ----
\* A leader counts an Ack for an earlier term
EXTENDS MCFencedFigureEight
CountEarlierAck(n) ==
    /\ IsLeader(n)
    /\ Receive(LAMBDA m :
          /\ m.type = "Ack"
          /\ m.term <= state[n].term
          /\ state' = [state EXCEPT ![n].quorum.acknowledged[m.sender] = Max(@, m.offset)])
    /\ UNCHANGED messages
====
