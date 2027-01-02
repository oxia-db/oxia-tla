---- MODULE MutantFencedKeepsLeading ----
\* A leader answers a NewTerm, but goes on in its earlier term
EXTENDS MCFencedThreeTerms
AnswerAsLeader(n) ==
    Receive(LAMBDA m :
        /\ m.type = "NewTerm"
        /\ m.receiver = n
        /\ \/ m.term > state[n].term
           \/ m.term = state[n].term /\ state[n].role = "Fenced"
        /\ IF IsLeader(n)
           THEN UNCHANGED state
           ELSE state' = [state EXCEPT ![n] = AsFenced(@, m.term)]
        /\ Send(NewTermResponseMessage(n, m.term)))
====
