------------------------- MODULE MCElectionFeatures -------------------------
(***************************************************************************)
(* One feature, one ctl, and replicas that restart with a newer or an      *)
(* older version at any time. Every step is there, as in MCElection.       *)
(*                                                                         *)
(* It starts after the first election, to have fewer states. All replicas  *)
(* answered, and one of them leads term 1, with the feature or without it. *)
(* Nobody else has its no-op yet, and ctl doesn't know that it leads.      *)
(***************************************************************************)
EXTENDS MCElection

OneFeature == {"f"}

OneLeads ==
    \E leader \in Replicas, features \in SUBSET Features :
        /\ state = [n \in Replicas |->
               LET fenced == AsFenced(NotMember, 1)
               IN IF n = leader
                  THEN AsLeader(WithEntry(fenced, NoOp, features), {Ensemble})
                  ELSE fenced]
        /\ messages = {GetStatusMessage(n) : n \in Ensemble}
               \union {WriteMessage(value) : value \in Values}
               \union {BecomeLeaderMessage(leader, 1, Ensemble, features),
                       BecomeLeaderResponseMessage(leader, 1)}
        /\ StartTime
        /\ meta = [term |-> 1, leader |-> NoLeader, features |-> {}]
        /\ ctl = [c \in Ctls |-> Picked(1)]

FeaturesSpec == OneLeads /\ [][Next]_vars

=============================================================================
