---- MODULE MutantElectionFeaturesSent ----
\* ctl writes to meta what it sent, and not what the leader told
EXTENDS MCElectionFeatures
KeepSent(c, m, features) ==
    /\ meta.term = m.term
    /\ \E sent \in messages :
          /\ sent.type = "BecomeLeader"
          /\ sent.term = m.term
          /\ meta' = [meta EXCEPT !.leader = m.sender, !.features = @ \union sent.features]
    /\ ctl' = [ctl EXCEPT ![c] = Idle(m.term)]
====
