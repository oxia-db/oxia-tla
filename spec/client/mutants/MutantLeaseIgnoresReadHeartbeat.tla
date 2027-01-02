---- MODULE MutantLeaseIgnoresReadHeartbeat ----
\* A replica doesn't remember its yes to a heartbeat that was sent for a read
EXTENDS MCLease
RemembersIntervalOnly(n) ==
    /\ n \in Followers
    /\ Receive(LAMBDA m :
          /\ m.type = "Heartbeat"
          /\ m.term = state[n].term
          /\ Send(HeartbeatResponseMessage(n, m.reads, m.sent))
          /\ last_heartbeat' = IF m.reads # {} THEN last_heartbeat
                               ELSE [last_heartbeat EXCEPT ![n] = now])
    /\ UNCHANGED <<state, now>>
====
