------------------------- MODULE MCElectionProgress -------------------------
(***************************************************************************)
(* One ctl and a majority keep running: in the end, meta has a leader that *)
(* leads. It starts in term 1, where a ctl may have stopped before it      *)
(* wrote the leader to meta. The old leader still leads, or it restarted   *)
(* and is fenced, or it is down.                                           *)
(*                                                                         *)
(* How ctl finds out that a leader is lost isn't in Election. So here it   *)
(* takes a new term only when no healthy replica leads the one in meta.    *)
(*                                                                         *)
(* The replication is left out: no election waits for it. No restart, as   *)
(* one that comes again and again leaves no leader.                        *)
(***************************************************************************)
EXTENDS MCElection

CONSTANT Healthy  \* the replicas that keep running, just enough for a majority

ASSUME IsMajority(Healthy, Ensemble)

Leads(n) == IsLeader(n) /\ state[n].term = meta.term

TermOneStarted ==
    \E old \in Replicas :
        LET fenced == WithEntry(AsFenced(NotMember, 1), NoOp, {})
        IN /\ \E role \in {fenced, AsLeader(fenced, {Ensemble})} :
                 state = [n \in Replicas |-> IF n = old THEN role ELSE NotMember]
           /\ \E leader \in {old, NoLeader} :
                 meta = [term |-> 1, leader |-> leader, features |-> {}]
           /\ messages = {}
           /\ StartTime
           /\ ctl = [c \in Ctls |-> Idle(1)]

CtlStep(c) ==
    /\ CtlRuns(c)
    /\ meta'.term # meta.term => \A n \in Healthy : ~Leads(n)

ElectionStep(n) == HandleNewTerm(n) \/ HandleBecomeLeader(n) \/ HandleGetStatus(n)

HealthyNext ==
    \/ \E c \in Ctls : CtlStep(c)
    \/ \E n \in Healthy : ElectionStep(n) /\ UNCHANGED <<now, meta, ctl>>

\* One condition is enough, as in MCReplication: each step adds a message, or takes meta, a
\* ctl or a replica further, and there is an end to that
ProgressSpec == TermOneStarted /\ [][HealthyNext]_vars /\ WF_vars(HealthyNext)

\* It isn't enough that meta has a leader: that one may be down
LeaderIsKnown == \E n \in Healthy : meta.leader = n /\ Leads(n)

LeaderStaysKnown == <>[]LeaderIsKnown

=============================================================================
