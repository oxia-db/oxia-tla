---- MODULE MutantLeaderStopsSending ----
\* It stops sending an entry once every data server acknowledged it
EXTENDS MCReplication
SendUnacknowledged(n, offset) ==
    /\ IsLeader(n)
    /\ offset \in 1..Len(Log(n))
    /\ \E ds \in DataServers \ {n} : state[n].quorum.acknowledged[ds] < offset
    /\ Send(AppendMessage(state[n].term, Log(n), offset, QuorumOffset(n)))
    /\ UNCHANGED state
====
