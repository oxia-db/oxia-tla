---- MODULE MutantElectionFeaturesNotInLog ----
\* Only the leader knows the features, from ctl: the entry that it sends has none
EXTENDS MCElectionFeatures
SendWithoutFeatures(n, offset) ==
    /\ IsLeader(n)
    /\ offset \in 1..Len(Log(n))
    /\ LET append == AppendMessage(state[n].term, Log(n), offset, QuorumOffset(n))
       IN Send([append EXCEPT !.entry.features = {}])
    /\ UNCHANGED state
====
