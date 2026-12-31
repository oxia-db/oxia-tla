---- MODULE MutantFollowerOldTerm ----
\* It takes entries of the leader of an earlier term
EXTENDS MCFollower
AppendOfAnyTerm(n) ==
    /\ n \in Followers
    /\ Receive(LAMBDA m :
          /\ m.type = "Append"
          /\ m.term <= state[n].term
          /\ HasPrevious(Log(n), m)
          /\ state' = [state EXCEPT ![n].storage = UpdatedStorage(@, m)]
          /\ Send(AckMessage(n, m.entry.offset)))
====
