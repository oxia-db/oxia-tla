---- MODULE MutantLeaseIgnoresEntries ----
\* A replica remembers its Ack only when the Append was a blank one
EXTENDS MCLease
\* One with an entry that it has already stands for a blank one
RememberBlankOnly(n) ==
    /\ n \in Followers
    /\ Receive(LAMBDA m :
          /\ m.type = "Append"
          /\ m.term = state[n].term
          /\ HasPrevious(Log(n), m)
          /\ state' = [state EXCEPT ![n].storage = UpdatedStorage(@, m),
                                    ![n].heartbeat_checkpoint =
                                        IF HasEntry(Log(n), m) THEN Time ELSE @]
          /\ Send(AckMessage(n, m)))
====
