---- MODULE MutantLeaseIgnoresReadHeartbeat ----
\* A replica doesn't remember its yes to a heartbeat that was sent for a read
EXTENDS MCLease
RemembersIntervalOnly(n) ==
    /\ n \in Followers
    /\ Receive(LAMBDA m :
          /\ m.type = "Heartbeat"
          /\ m.term = state[n].term
          /\ Send(HeartbeatResponseMessage(n, m.reads, m.sent))
          /\ heartbeat_checkpoint' = IF m.reads # {} THEN heartbeat_checkpoint
                                     ELSE [heartbeat_checkpoint EXCEPT ![n] = now])
    /\ UNCHANGED <<state, now>>
====
