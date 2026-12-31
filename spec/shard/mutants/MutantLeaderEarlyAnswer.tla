---- MODULE MutantLeaderEarlyAnswer ----
\* It answers a write as soon as it has the entry itself
EXTENDS MCReplication
AnswerAtOnce(n, offset) ==
    /\ IsLeader(n)
    /\ offset \in 1..Len(Log(n))
    /\ Send(WriteResponseMessage(Log(n)[offset]))
    /\ UNCHANGED state
====
