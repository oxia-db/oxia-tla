---- MODULE MutantFencedNoNoOp ----
\* A leader starts without a no-op: a write of an earlier term waits forever
EXTENDS MCFencedProgress
LeadWithoutNoOp(n) ==
    /\ state[n].role = "Fenced"
    /\ Receive(LAMBDA m :
          /\ m.type = "BecomeLeader"
          /\ m.receiver = n
          /\ IsSameTerm(n, m)
          /\ LastOf(Log(n)).term < state[n].term
          /\ state' = [state EXCEPT ![n] = Lead(@, {m.ensemble})])
    /\ UNCHANGED messages
====
