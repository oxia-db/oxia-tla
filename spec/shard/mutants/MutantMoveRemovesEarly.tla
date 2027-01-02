---- MODULE MutantMoveRemovesEarly ----
\* ctl removes the old replica once the swap is done, before it stored the voters
EXTENDS MCMove
IsSwapDone(n) == n = Old /\ \E m \in messages : m.type = "ReplaceResponse"
====
