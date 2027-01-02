---- MODULE MutantMoveLeaseOldVoters ----
\* The leader keeps a lease that it has from the voters before the swap
EXTENDS MCMoveLease
HasOldLease(n) ==
    LET responses == {m \in messages : /\ m.type = "HeartbeatResponse"
                                       /\ m.term = state[n].term
                                       /\ IsRecent(m.sent)}
    IN IsMajority({n} \union {m.sender : m \in responses}, Replicas \ {New})
\* Fewer states: only the old replica says yes before ctl names the new leader, and neither it
\* nor the old leader hears of term 2
OnlyThisCase ==
    /\ IsLastNamed \/ \A n \in Replicas \ {Old} : last_heartbeat[n] = 0
    /\ \A n \in {OldLeader, Old} : state[n].term = 1
====
