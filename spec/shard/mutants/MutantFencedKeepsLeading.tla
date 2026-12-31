---- MODULE MutantFencedKeepsLeading ----
\* A leader answers a NewTerm, but goes on in its earlier term
EXTENDS MCFencedEager
AnswerAsLeader(n) ==
    Receive(LAMBDA m :
        /\ m.type = "NewTerm"
        /\ m.receiver = n
        /\ CanJoinTerm(n, m)
        /\ IF IsLeader(n)
           THEN UNCHANGED state
           ELSE state' = [state EXCEPT ![n] = Fence(@, m.term)]
        /\ Send(NewTermResponseMessage(n, m.term)))
====
