---- MODULE MutantTransferKeepsReading ----
\* A leader that handed over still answers reads by its lease
EXTENDS MCTransferLease
AnswerByLease(n) ==
    /\ IsLeader(n)
    /\ QuorumOffsetIsOfOwnTerm(n)
    /\ Receive(LAMBDA m :
          /\ m.type = "Read"
          /\ HasLease(n)
          /\ Send(ReadResponseMessage(m.read, SubSeq(Log(n), 1, QuorumOffset(n)))))
    /\ UNCHANGED <<state, now, heartbeat_checkpoint>>
====
