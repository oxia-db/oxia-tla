--------------------------- MODULE MCReplication ---------------------------
(***************************************************************************)
(* A leader and its followers, in one term, from the start. The model      *)
(* plays ctl, and the clients: their writes are in the channel from the    *)
(* start, and a write that isn't sent is one that isn't taken.             *)
(***************************************************************************)
EXTENDS Leader

CONSTANTS
    TheLeader,  \* the leader of the only term
    Ensembles,  \* its ensemble, or two while its members change
    Healthy     \* the replicas that keep running. Any other may stop at any time

ASSUME
    \A ensemble \in Ensembles : TheLeader \in ensemble /\ IsMajority(Healthy, ensemble)

vars == <<state, messages>>

Init ==
    /\ state = [n \in Replicas |->
                   LET fenced == AsFenced(NotMember, 1)
                   IN IF n = TheLeader
                      THEN AsLeader(fenced, Ensembles)
                      ELSE AsFollower(fenced)]
    /\ messages = {WriteMessage(value) : value \in Values}

\* A log has each value once at most
Offsets == 1..Cardinality(Values)

LeaderSteps ==
    \/ HandleAck(TheLeader)
    \/ \E offset \in Offsets :
          \/ SendEntry(TheLeader, offset)
          \/ AdvanceQuorumOffset(TheLeader, offset)
          \/ Answer(TheLeader, offset)

Next ==
    \/ HandleWrite(TheLeader)
    \/ LeaderSteps
    \/ \E follower \in Followers : HandleAppend(follower)

SafetySpec == Init /\ [][Next]_vars

(***************************************************************************)
(* The healthy replicas keep taking steps, while one of them changes       *)
(* something. One condition for all of them is enough: each step adds a    *)
(* message, or takes a log or an offset further, and there is an end to    *)
(* that, so no step can hold back another forever. HandleWrite isn't among *)
(* them: a Write may be lost.                                              *)
(***************************************************************************)
Fairness == WF_vars(LeaderSteps \/ \E n \in Healthy : HandleAppend(n))

Spec == SafetySpec /\ Fairness

-----------------------------------------------------------------------------

MessagesOK == messages \subseteq FollowerMessages \union LeaderMessages

\* Every write that the leader appended is answered, while a majority runs. A Write that
\* no leader takes is for its client to send again.
WritesAreAnswered ==
    \A offset \in Offsets :
        (Len(Log(TheLeader)) >= offset) ~>
            (\E m \in messages : m.type = "WriteResponse" /\ m.offset = offset)

\* The healthy replicas get the quorum offset of the leader, also when no write
\* follows. With WritesAreAnswered, this is the termination of the broadcast.
QuorumOffsetIsLearned ==
    \A offset \in Offsets :
        (QuorumOffset(TheLeader) >= offset) ~>
            (\A n \in Healthy : QuorumOffset(n) >= offset)

=============================================================================
