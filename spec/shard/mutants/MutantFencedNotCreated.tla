---- MODULE MutantFencedNotCreated ----
\* A replica that isn't created answers a NewTerm, with an empty log
EXTENDS MCFencedLostDisk
AnswerAnyway(n) ==
    Receive(LAMBDA m :
        /\ m.type = "NewTerm"
        /\ m.receiver = n
        /\ state[n] = NotMember \/ CanJoinTerm(n, m)
        /\ state' = [state EXCEPT ![n] = Fence(@, m.term)]
        /\ Send(NewTermResponseMessage(n, m.term)))
====
