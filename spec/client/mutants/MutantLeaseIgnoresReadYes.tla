---- MODULE MutantLeaseIgnoresReadYes ----
\* A replica doesn't remember its yes to a heartbeat that was sent for a read
EXTENDS MCLease
RemembersIntervalOnly(n) ==
    /\ n \in Followers
    /\ Receive(LAMBDA m :
          /\ m.type = "Heartbeat"
          /\ m.term = state[n].term
          /\ Send(HeartbeatResponseMessage(n, m.reads, m.sent))
          /\ last_yes' = IF m.reads = {} THEN [last_yes EXCEPT ![n] = now] ELSE last_yes)
    /\ UNCHANGED <<state, now>>
====
