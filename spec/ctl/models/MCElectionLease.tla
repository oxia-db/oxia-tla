-------------------------- MODULE MCElectionLease --------------------------
(***************************************************************************)
(* The leases while two ctls elect: no two replicas hold one at the same   *)
(* time. It starts when all follow the leader of term 1, and both ctls     *)
(* know that.                                                              *)
(*                                                                         *)
(* A lease needs only the stamps of the Acks. So these steps of a replica  *)
(* are left out: its quorum offset, as no lease looks at it, and its       *)
(* answer to GetStatus, which only sets a ctl back as its restart does.    *)
(* MCElection has them.                                                    *)
(***************************************************************************)
EXTENDS MCElection

CONSTANTS
    OldLeader,  \* leads term 1. Any replica could, but they are all alike
    LastTick

ASSUME Lease = Wait  \* LeaseView needs it

AllFollow ==
    /\ state = [n \in Replicas |->
           LET fenced == WithEntry(AsFenced(NotMember, 1), NoOp, {})
           IN IF n = OldLeader THEN AsLeader(fenced, {Ensemble}) ELSE AsFollower(fenced)]
    /\ messages = {GetStatusMessage(n) : n \in Ensemble}
    /\ StartTime
    /\ meta = [term |-> 1, leader |-> OldLeader, features |-> {}]
    /\ ctl = [c \in Ctls |-> Idle(1)]

ReplicaStep(n) ==
    \/ HandleNewTerm(n)
    \/ HandleBecomeLeader(n)
    \/ HandleNewLeader(n)
    \/ HandleAppend(n)
    \/ HandleAck(n)
    \/ \E offset \in 1..Len(Log(n)) : SendEntry(n, offset)
    \/ Restart(n)

LeaseNext ==
    \/ now < LastTick /\ Tick /\ UNCHANGED <<meta, ctl>>
    \/ CtlNext
    \/ \E n \in Replicas : ReplicaStep(n) /\ UNCHANGED <<now, meta, ctl>>

LeaseSpec == AllFollow /\ [][LeaseNext]_vars

-----------------------------------------------------------------------------
(* Fewer states                                                            *)

\* A stamp matters only as long as it gives a lease, or lets ctl wait
RecentOrNever(stamp) == IF IsRecent(stamp) THEN stamp ELSE 0

StateView ==
    [n \in Replicas |->
        LET s == [state[n] EXCEPT !.lease_stamp = RecentOrNever(@)]
        IN IF IsLeader(n)
           THEN [s EXCEPT !.quorum = [m \in Replicas |-> RecentOrNever(@.stamp[m])]]
           ELSE s]

\* What ctl makes of an answer: the lease stamp of the replica, or a later time
AnswerView(c, m) ==
    [m EXCEPT !.lease_elapsed = RecentOrNever(ctl[c].arrived[m] - @)]

CtlView ==
    [c \in Ctls |->
        IF ctl[c].phase = "Electing"
        THEN [ctl[c] EXCEPT !.arrived = {AnswerView(c, m) : m \in DOMAIN @}]
        ELSE ctl[c]]

\* A leader still counts the Ack for its lease, whatever its offset
AcksView ==
    {[m EXCEPT !.offset = 0] : m \in {m \in messages :
        /\ m.type = "Ack"
        /\ IsRecent(m.stamp)
        /\ \E n \in Leaders : /\ m.term = state[n].term
                              /\ state[n].quorum.stamp[m.sender] < m.stamp}}

\* An old Append still lets a replica join its term
OthersView ==
    {IF m.type = "Append" THEN [m EXCEPT !.stamp = RecentOrNever(@)] ELSE m :
        m \in {m \in messages : m.type # "Ack" /\ IsStillNeeded(m)}}

LeaseView == <<now, StateView, meta, CtlView, AcksView, OthersView>>

OthersAreAlike == Permutations(Replicas \ {OldLeader}) \union Permutations(Ctls)

=============================================================================
