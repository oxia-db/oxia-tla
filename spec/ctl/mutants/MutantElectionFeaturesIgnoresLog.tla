---- MODULE MutantElectionFeaturesIgnoresLog ----
\* A replica looks only at the features of the entry, and not at what is on by its log
EXTENDS MCElectionFeatures
LookAtEntry(n) ==
    /\ n \in Followers
    /\ Receive(LAMBDA m :
          /\ m.type = "Append"
          /\ m.term = state[n].term
          /\ HasPrevious(Log(n), m)
          /\ Supports(n, m.entry.features)
          /\ state' = [state EXCEPT ![n].storage = UpdatedStorage(@, m),
                                    ![n].lease_stamp = Time]
          /\ Send(AckMessage(n, m)))
====
