------------------------- MODULE MCTransferProgress -------------------------
(***************************************************************************)
(* A transfer ends with the new leader, without an election. The old one   *)
(* closes as soon as it may, and what it sent is lost then: nobody sends   *)
(* it again. The two others keep running.                                  *)
(***************************************************************************)
EXTENDS MCFenced, Transfer

CONSTANTS OldLeader, NextLeader

ASSUME IsMajority(Replicas \ {OldLeader}, Ensemble)

StartLog == <<[term |-> Stride, offset |-> 1, value |-> NoOp]>>

\* The others don't have the no-op yet
TransferStarts ==
    /\ state = [n \in Replicas |->
           LET fenced == Fence(NotMember, Stride)
           IN IF n = OldLeader
              THEN Lead([fenced EXCEPT !.storage.log = StartLog], {Ensemble})
              ELSE Follow(fenced)]
    /\ messages = {TransferMessage(OldLeader, Stride, NextLeader)}
    /\ meta = [term |-> Stride, leader |-> OldLeader]
    /\ StartTime

MayClose == \E m \in messages : m.type = "TransferResponse"

HasClosed == state[OldLeader] = NotMember

Close ==
    /\ state' = [state EXCEPT ![OldLeader] = NotMember]
    /\ messages' = {m \in messages : ~(m.type = "Append" /\ m.term = Stride)}

ProgressNext ==
    /\ UNCHANGED <<meta, now, heartbeat_checkpoint>>
    /\ IF MayClose /\ ~HasClosed
       THEN Close
       ELSE \E n \in Replicas :
               /\ n = OldLeader => ~HasClosed
               /\ ReplicaRuns(n) \/ HandleTransfer(n) \/ TakeOver(n)

allvars == <<vars, now, heartbeat_checkpoint>>

\* One condition is enough, as in MCReplication: each step adds a message, or takes a
\* term, a log or an offset further, and there is an end to that
ProgressSpec == TransferStarts /\ [][ProgressNext]_allvars /\ WF_allvars(ProgressNext)

\* It leads, and a majority has its no-op. So it answers writes and reads
NextLeaderServes == <>(Serves(NextLeader) /\ QuorumOffsetIsOfOwnTerm(NextLeader))

=============================================================================
