---- MODULE MutantFencedLeadsTwice ----
\* A replica leads a term again, after it lost an entry of that term that it sent
EXTENDS MCFencedThreeTerms
LeadAgain(n) ==
    /\ state[n].role = "Fenced"
    /\ Receive(LAMBDA m :
          /\ m.type = "BecomeLeader"
          /\ m.receiver = n
          /\ m.term = state[n].term
          /\ state' = [state EXCEPT ![n] = AsLeader(WithEntry(@, NoOp, {}), {m.ensemble})]
          /\ Send(BecomeLeaderResponseMessage(n, m.term)))
====
