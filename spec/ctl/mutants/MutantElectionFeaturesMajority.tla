---- MODULE MutantElectionFeaturesMajority ----
\* ctl turns a feature on once a majority supports it, and not all
EXTENDS MCElectionFeatures
IsConfirmedByMajority(feature, responses) ==
    IsMajority({m.sender : m \in {m \in responses : feature \in m.supported}}, Ensemble)
====
