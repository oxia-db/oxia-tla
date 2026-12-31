---- MODULE MutantLeaderStopsSending ----
\* It stops sending an entry once every replica acknowledged it
EXTENDS MCReplication
SendUnacknowledged(n, offset) ==
    /\ IsLeader(n)
    /\ offset \in 1..Len(Log(n))
    /\ \E replica \in Replicas \ {n} : state[n].quorum.acknowledged[replica] < offset
    /\ Send(AppendMessage(state[n].term, Log(n), offset, QuorumOffset(n)))
    /\ UNCHANGED state
====
