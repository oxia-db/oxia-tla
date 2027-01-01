---- MODULE MutantReadEarlierHeartbeat ----
\* The leader counts the answers to the Heartbeat of an earlier read
EXTENDS MCRead
MajorityFollowedOnce(n, read) ==
    LET responses == {m \in messages : /\ m.type = "HeartbeatResponse"
                                       /\ m.term = state[n].term}
    IN IsMajorityOfEach({n} \union {m.sender : m \in responses},
                        state[n].quorum.ensembles)
====
