----------------------------- MODULE MCElection -----------------------------
(***************************************************************************)
(* Two ctls and the replicas of a new shard, up to the last term, with     *)
(* every step that they can take. Any of them may restart at any time. No  *)
(* time passes here, so ctl doesn't wait (MCElectionLease).                *)
(***************************************************************************)
EXTENDS Election, TLC

CONSTANT LastTerm  \* ctl uses the terms up to this one

vars == <<state, messages, now, meta, ctl>>

\* The calls of GetStatus may come at any time, so they are there from the start
Init ==
    /\ state = [n \in Replicas |-> NotMember]
    /\ messages = {GetStatusMessage(n) : n \in Ensemble}
    /\ StartTime
    /\ meta = [term |-> 0, leader |-> NoLeader, features |-> {}]
    /\ ctl = [c \in Ctls |-> Idle(0)]

\* Replaces HasWaited
NeedsNoWait(responses, arrival) == TRUE

-----------------------------------------------------------------------------

\* What a ctl does while it doesn't crash
CtlRuns(c) ==
    \/ ctl[c].term < LastTerm /\ NewTerm(c)
    \/ Fence(c)
    \/ HandleNewTermResponse(c)
    \/ PickLeader(c)
    \/ HandleBecomeLeaderResponse(c)
    \/ GetStatus(c)
    \/ HandleGetStatusResponse(c)

CtlNext == \E c \in Ctls : CtlRuns(c) \/ RestartCtl(c)

Next ==
    \/ CtlNext
    \/ \E n \in Replicas : (ReplicaRuns(n) \/ Restart(n)) /\ UNCHANGED <<now, meta, ctl>>

ElectionSpec == Init /\ [][Next]_vars

MessagesOK == messages \subseteq FollowerMessages \union LeaderMessages \union FencedMessages

-----------------------------------------------------------------------------
(* Fewer states                                                            *)

\* Somebody can still take the message, or an invariant looks at it. ctl takes one
\* NewTermResponse of each replica, and another one may tell of another version
IsStillNeeded(m) ==
    CASE m.type = "Append" ->
            \E n \in Replicas : state[n].term <= m.term
      [] m.type \in {"NewTerm", "BecomeLeader"} ->
            state[m.receiver].term <= m.term
      [] m.type = "Ack" ->
            \E n \in Leaders : /\ m.term = state[n].term
                               /\ state[n].quorum.acknowledged[m.sender] < m.offset
      [] m.type = "NewTermResponse" ->
            \E c \in Ctls :
                /\ ctl[c].phase = "Electing" /\ ctl[c].term = m.term
                /\ \A other \in DOMAIN ctl[c].arrived : other.sender # m.sender
      [] m.type = "BecomeLeaderResponse" ->
            m.term = meta.term
      [] m.type = "GetStatusResponse" ->
            /\ m.role = "Leader" /\ m.term = meta.term
            /\ meta.leader = NoLeader \/ m.features # meta.features
      [] OTHER -> TRUE

View == <<state, meta, ctl, {m \in messages : IsStillNeeded(m)}, QuorumEntries>>

AllAreAlike == Permutations(Replicas) \union Permutations(Ctls)

=============================================================================
