---- MODULE MutantTransferKeepsWriting ----
\* A leader that handed over still takes writes
EXTENDS MCTransferWrite
TakesWrite(n) ==
    /\ IsLeader(n)
    /\ Receive(LAMBDA m :
          /\ m.type = "Write"
          /\ ~HasWrite(Log(n), m)
          /\ state' = [state EXCEPT ![n] = WithEntry(@, m.value)])
    /\ UNCHANGED messages
====
