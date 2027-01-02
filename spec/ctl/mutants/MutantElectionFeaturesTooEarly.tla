---- MODULE MutantElectionFeaturesTooEarly ----
\* The leader tells the features of its whole log, and not only up to its quorum offset
EXTENDS MCElectionFeatures
TellWholeLog(n) ==
    [type |-> "GetStatusResponse", term |-> state[n].term, sender |-> n,
     role |-> state[n].role, features |-> FeaturesOn(Log(n))]
====
