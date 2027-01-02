------------------------ MODULE MCFencedFigureEight ------------------------
(***************************************************************************)
(* Figure 8 of the Raft paper (IsOfOwnTerm), from the end of its term 2 on *)
(* to term 4. All four terms with a write have too many states.            *)
(***************************************************************************)
EXTENDS MCFencedThreeTerms

CONSTANTS
    First,      \* led term 1, and appended the write. No other replica got it
    Second,     \* leads term 2, elected with the third replica
    Value       \* the write

E(term, offset, value) ==
    [term |-> term, offset |-> offset, value |-> value, features |-> {}]

FirstLog == <<E(1, 1, NoOp), E(1, 2, Value)>>
SecondLog == <<E(2, 1, NoOp)>>

LeaderOf(term, log) ==
    AsLeader([AsFenced(NotMember, term) EXCEPT !.storage.log = log], {Replicas})

\* What the leader has sent
Appends(term, log) == {AppendMessage(term, log, offset, 0) : offset \in 1..Len(log)}

AfterTermTwo ==
    /\ state = [n \in Replicas |->
                   CASE n = First  -> LeaderOf(1, FirstLog)
                     [] n = Second -> LeaderOf(2, SecondLog)
                     [] OTHER      -> AsFenced(NotMember, 2)]
    /\ messages = Appends(1, FirstLog) \union Appends(2, SecondLog)
    /\ meta = [term |-> 2, leader |-> Second]

FigureEightSpec == AfterTermTwo /\ [][EagerNext]_vars

=============================================================================
