---- MODULE MutantMoveLeaderForgetsSwap ----
\* A new leader takes the voters of ctl, and not the swap in its log
EXTENDS MCMove
LeadWithStored(n) ==
    /\ state[n].role = "Fenced"
    /\ Receive(LAMBDA m :
          /\ m.type = "BecomeLeader"
          /\ m.receiver = n
          /\ m.term = state[n].term
          /\ LastOf(Log(n)).term < state[n].term
          /\ state' = [state EXCEPT ![n] = Lead(WithEntry(@, NoOp), {m.ensemble})])
    /\ UNCHANGED messages
\* Fewer states: the first leader also leads term 2
OnlyThisCase == \A n \in Leaders \ {FirstLeader} : state[n].term = LastTerm
====
