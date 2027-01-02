-------------------------- MODULE MCFencedProgress --------------------------
(***************************************************************************)
(* One more election, while a majority keeps running: a write is answered. *)
(* Term 1 ends anywhere: each follower has any part of the log of its      *)
(* leader. The third replica is down from then on, and it may be the       *)
(* old leader.                                                             *)
(***************************************************************************)
EXTENDS MCFenced

CONSTANTS
    Value,      \* the only write. The old leader has it or not
    Healthy     \* the replicas that keep running, just enough for a majority

ASSUME
    /\ Values = {Value}
    /\ LastTerm = 2
    /\ IsMajority(Healthy, Replicas)

E(offset, value) ==
    [term |-> 1, offset |-> offset, value |-> value, features |-> {}]

OldLogs == {<<E(1, NoOp)>>, <<E(1, NoOp), E(2, Value)>>}

EndOfTermOne ==
    \E old \in Replicas, log \in OldLogs :
        /\ \E lengths \in [Replicas -> 0..Len(log)] :
              /\ lengths[old] = Len(log)
              /\ state = [n \in Replicas |->
                     LET fenced == [AsFenced(NotMember, 1) EXCEPT
                                       !.storage.log = SubSeq(log, 1, lengths[n])]
                     IN IF n = old
                        THEN AsLeader(fenced, {Replicas})
                        ELSE AsFollower(fenced)]
        /\ messages = {WriteMessage(Value)}
               \union {AppendMessage(1, log, offset, 0) : offset \in 1..Len(log)}
        /\ meta = [term |-> 1, leader |-> old]

\* No Restart: a leader that stops again and again answers nothing
HealthyNext ==
    \/ StartElection
    \/ NameLeader
    \/ \E n \in Healthy : ReplicaRuns(n) /\ UNCHANGED meta

\* One condition is enough, as in MCReplication: each step adds a message, or takes a
\* term, a log or an offset further, and there is an end to that
ProgressSpec == EndOfTermOne /\ [][HealthyNext]_vars /\ WF_vars(HealthyNext)

\* Also when the write is an entry of the earlier term
WriteIsAnswered == <>(\E m \in messages : m.type = "WriteResponse" /\ m.value = Value)

=============================================================================
