------------------------- MODULE MCFencedThreeTerms -------------------------
(***************************************************************************)
(* MCFenced with fewer states, for more terms and for writes. Each step is *)
(* one of its Next, but not each order of the steps is tried. For safety   *)
(* only.                                                                   *)
(*                                                                         *)
(*   - A step that only adds comes at once, before any other (Adds). No    *)
(*     step needs a message to be missing, or the quorum offset of a       *)
(*     follower to be low. So a state with more of these can do all that   *)
(*     the one with less can.                                              *)
(*   - A step that only takes away is left out: to be fenced when the      *)
(*     answer isn't used, and a restart that loses no entry.               *)
(*   - ctl goes on as soon as it can. A late answer isn't needed, and an   *)
(*     old leader isn't stopped by a new term, only by a message of it.    *)
(*                                                                         *)
(* MCFenced has what is left out here, for two terms.                      *)
(***************************************************************************)
EXTENDS MCFenced

\* The channel has the same Append with a higher quorum offset, which tells more
IsOutdated(m) ==
    /\ m.type = "Append"
    /\ \E other \in messages :
          /\ other.type = "Append"
          /\ other.quorum_offset > m.quorum_offset
          /\ other = [m EXCEPT !.quorum_offset = other.quorum_offset]

EagerView ==
    <<state, meta, {m \in messages : IsStillNeeded(m) /\ ~IsOutdated(m)}, QuorumEntries>>

\* A name of its own, as the leader may have to wait first (MCLease)
AnswerWhenAllowed(n, offset) == Answer(n, offset)

\* A step that only adds, and changes something. The quorum offset of a leader waits for a
\* choice when it goes to a write: the leader could lose the write until then. It can't
\* lose its no-op.
Adds(n) ==
    /\ UNCHANGED meta
    /\ \/ /\ IsLeader(n)
          /\ \/ HandleAck(n)
             \/ \E offset \in 1..Len(Log(n)) :
                   \/ SendEntry(n, offset)
                   \/ AnswerWhenAllowed(n, offset)
                   \/ Log(n)[offset].value = NoOp /\ AdvanceQuorumOffset(n, offset)
       \* It has the entry, so it only learns the quorum offset and sends an Ack
       \/ HandleAppend(n) /\ Log(n)' = Log(n)
       \* It is fenced in this term, and isn't the one that may lead it
       \/ meta.leader # n /\ HandleNewLeader(n) /\ state[n]'.term = state[n].term
    /\ EagerView' # EagerView

Chooses(n) ==
    /\ UNCHANGED meta
    /\ \/ meta.leader = NoLeader /\ HandleNewTerm(n) /\ NewTermResponses' # NewTermResponses
       \/ HandleBecomeLeader(n)
       \/ HandleNewLeader(n)
       \/ HandleAppend(n)
       \/ IsLeader(n) /\ HandleWrite(n)
       \/ IsLeader(n) /\ \E offset \in 1..Len(Log(n)) : AdvanceQuorumOffset(n, offset)

LosesEntry(n) ==
    /\ UNCHANGED meta
    /\ Restart(n) /\ Log(n)' # Log(n) /\ QuorumOffset(n)' = QuorumOffset(n)

IsElectionOver == meta.term = 0 \/ meta.leader # NoLeader

EagerNext ==
    LET adding == {n \in Replicas : ENABLED Adds(n)}
    IN CASE adding # {} -> \E n \in {CHOOSE n \in adding : TRUE} : Adds(n)
         [] adding = {} /\ IsElectionOver /\ meta.term < LastTerm -> StartElection
         [] adding = {} /\ ~IsElectionOver /\ IsEnough(NewTermResponses) -> NameLeader
         [] OTHER -> \E n \in Replicas : Chooses(n) \/ LosesEntry(n)

EagerSpec == Init /\ [][EagerNext]_vars

\* A start for models of two terms: the election of term 1 is over. The others join term 1
\* with an Append of its leader, or go to term 2 without it
TermOneStarts(leader) ==
    /\ state = [n \in Replicas |->
           IF n = leader
           THEN Lead(WithEntry(Fence(NotMember, 1), NoOp), {Replicas})
           ELSE NotMember]
    /\ messages = {BecomeLeaderMessage(leader, 1, Replicas, 0)}
    /\ meta = [term |-> 1, leader |-> leader]

=============================================================================
