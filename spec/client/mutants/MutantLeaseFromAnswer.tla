---- MODULE MutantLeaseFromAnswer ----
\* The leader counts the lease from when the Acks come
EXTENDS MCLease
CountFromAck(n) ==
    /\ IsLeader(n)
    /\ Receive(LAMBDA m :
          /\ m.type = "Ack"
          /\ m.term = state[n].term
          /\ state' = [state EXCEPT ![n].quorum.acknowledged[m.sender] = Max(@, m.offset),
                                    ![n].quorum.stamp[m.sender] = now])
    /\ UNCHANGED messages
====
