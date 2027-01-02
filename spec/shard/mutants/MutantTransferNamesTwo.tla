---- MODULE MutantTransferNamesTwo ----
\* A leader hands over again, to another replica, e.g. as the first one doesn't answer
EXTENDS MCTransfer
HandsOverAgain(n) ==
    /\ IsLeader(n)
    /\ state[n].term = Stride
    /\ \E to \in Replicas \ {n} :
          /\ \A i \in 2..Len(Log(n)) : Log(n)[i].to # to
          /\ state' = [state EXCEPT ![n].storage.log =
                          Append(@, TransferEntry(state[n], to))]
    /\ UNCHANGED <<messages, now, heartbeat_checkpoint>>
====
