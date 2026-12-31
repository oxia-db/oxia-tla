---- MODULE MutantLeaderStopsSending ----
\* It stops sending an entry once every data server acknowledged it
EXTENDS MCLeader
SendUnacknowledged(n, offset) ==
    /\ IsLeader(n)
    /\ offset \in 1..Len(Log(n))
    /\ KnownHolders(n, offset) # DataServers
    /\ Send(AppendMessage(state[n].term, Log(n), offset, QuorumOffset(n)))
    /\ UNCHANGED state
====
