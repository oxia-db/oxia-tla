----------------------------- MODULE MCFeatures -----------------------------
(***************************************************************************)
(* One feature, which ctl turns on in any term, and replicas that restart  *)
(* with a newer or an older version at any time.                           *)
(*                                                                         *)
(* The steps are those of MCFencedThreeTerms, which has fewer states. This *)
(* is different here:                                                      *)
(*                                                                         *)
(*   - ctl may wait for more answers than a majority, as it needs all of   *)
(*     them to turn the feature on.                                        *)
(*   - A restart matters also when no entry is lost, as it may change what *)
(*     the replica supports.                                               *)
(*   - An election may end without a leader, as the one with the best last *)
(*     entry may not support what is on. ctl would then start the next     *)
(*     term. Here it doesn't, as this is the same as one term less.        *)
(*                                                                         *)
(* A step that only adds still comes at once. A replica that takes it now  *)
(* supports what is on, and after a restart it may not any more.           *)
(***************************************************************************)
EXTENDS MCFencedThreeTerms

OneFeature == {"f"}

ChangesVersion(n) ==
    /\ UNCHANGED meta
    /\ Restart(n)
    /\ Log(n)' = Log(n)
    /\ QuorumOffset(n)' = QuorumOffset(n)
    /\ state[n]'.supported # state[n].supported

FeaturesNext ==
    LET adding == {n \in Replicas : ENABLED Adds(n)}
    IN CASE adding # {} -> \E n \in {CHOOSE n \in adding : TRUE} : Adds(n)
         [] adding = {} /\ IsElectionOver /\ meta.term < LastTerm -> StartElection
         [] OTHER -> \/ NameLeader
                     \/ \E n \in Replicas : Chooses(n) \/ ChangesVersion(n)

FeaturesSpec == Init /\ [][FeaturesNext]_vars

-----------------------------------------------------------------------------
(* What must always hold *)

\* Each replica of the ensemble said in this fence that it supports what ctl sends
SentIsConfirmed ==
    [][\A m \in messages' \ messages : m.type = "BecomeLeader" =>
          \A n \in Ensemble, feature \in m.features :
              \E answer \in NewTermResponses :
                  answer.sender = n /\ feature \in answer.supported]_vars

=============================================================================
