---- MODULE MutantFencedCountsNewcomer ----
\* ctl counts the answer of a replica outside the ensemble
EXTENDS MCFencedNoMajority
ResponsesOfAll == {m \in messages : m.type = "NewTermResponse" /\ m.term = meta.term}
CountsAll(responses) ==
    2 * Cardinality({m.sender : m \in responses}) > Cardinality(Ensemble)
====
