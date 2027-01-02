---- MODULE MutantFencedKeepsFollowing ----
\* A follower answers a NewTerm, but goes on in its earlier term
EXTENDS MCFencedThreeTerms
AnswerAsFollower(n) ==
    Receive(LAMBDA m :
        /\ m.type = "NewTerm"
        /\ m.receiver = n
        /\ \/ m.term > state[n].term
           \/ m.term = state[n].term /\ state[n].role = "Fenced"
        /\ IF state[n].role = "Follower"
           THEN UNCHANGED state
           ELSE state' = [state EXCEPT ![n] = AsFenced(@, m.term)]
        /\ Send(NewTermResponseMessage(n, m.term)))
====
