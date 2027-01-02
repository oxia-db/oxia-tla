---- MODULE MutantMoveIgnoresSwap ----
\* ctl asks only the voters that it stored, also when an answer has the swap
EXTENDS MCMove
IsEnoughOfStored(responses) == IsMajority({m.sender : m \in responses}, Voters)
\* Fewer states: the old leader and the new replica don't hear of term 2
OnlyThisCase == \A n \in {FirstLeader, New} : state[n].term = 1
====
