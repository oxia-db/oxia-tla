---- MODULE MutantMoveOnlyAfter ----
\* The swap needs only a majority of the voters after it
EXTENDS MCMove
OnlyAfter(ensembles, swap) == {AfterSwap(e, swap) : e \in ensembles}
====
