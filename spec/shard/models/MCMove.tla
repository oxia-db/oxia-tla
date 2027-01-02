------------------------------- MODULE MCMove -------------------------------
(***************************************************************************)
(* A shard moves from one replica to another, while ctl elects at any      *)
(* moment, and learns late who votes. It starts in term 1, with a leader   *)
(* that stays in the shard, and the new replica fenced in that term.       *)
(*                                                                         *)
(* The steps are those of MCFencedThreeTerms, which has fewer states. For  *)
(* the move:                                                               *)
(*                                                                         *)
(*   - To finish a swap only adds, so it comes at once: the leader needs   *)
(*     the voters before the swap no more, and answers ctl.                *)
(*   - Only an election reads the voters in the meta, so ctl stores them   *)
(*     while one runs, or never.                                           *)
(*   - The model ends once a replica is removed. It takes no step any      *)
(*     more, and the others could do the same while it only keeps silent.  *)
(*   - The last leader appends nothing after its no-op: no later leader    *)
(*     could lose it.                                                      *)
(***************************************************************************)
EXTENDS MCFencedThreeTerms, Move

CONSTANTS
    FirstLeader,    \* leads term 1
    Old, New        \* New takes the place of Old

\* The meta also has the voters. ctl knows both replicas of the move from the start, so a
\* NewTerm goes to all four
Voters == meta.voters

\* All answers for the term of the meta. That of the observer doesn't count, unless one of them
\* has the swap: then it votes, also if its own log doesn't have the swap yet
ResponsesOfVoters ==
    LET responses == {m \in messages : m.type = "NewTermResponse" /\ m.term = meta.term}
    IN {m \in responses :
           m.sender \in UNION WithSwaps(Voters, UNION {other.swaps : other \in responses})}

IsEnoughOfEach(responses) ==
    IsMajorityOfEach({m.sender : m \in responses},
                     WithSwaps(Voters, UNION {m.swaps : m \in responses}))

\* The answer may come late, also from an earlier term
StoreVoters ==
    /\ Receive(LAMBDA m :
          /\ m.type = "ReplaceResponse"
          /\ meta' = [meta EXCEPT !.voters = AfterSwap(@, m.swap)])
    /\ UNCHANGED <<state, messages>>

\* As with a lost disk (MCFencedLostDisk)
Removed == Fence(NotMember, LastTerm + 1)

IsRemovable(n) == n = Old /\ n \notin Voters

Remove(n) ==
    /\ IsRemovable(n)
    /\ state' = [state EXCEPT ![n] = Removed]
    /\ UNCHANGED <<messages, meta>>

\* Another answer to ctl changes nothing
Finishes(n) ==
    /\ FinishSwap(n)
    /\ UNCHANGED meta
    /\ EagerView' # EagerView

Moves ==
    \/ ~IsElectionOver /\ StoreVoters
    \/ \E n \in Replicas :
          \/ Remove(n)
          \/ HandleReplace(n) /\ UNCHANGED meta

AppendsNoOpOnly ==
    \A n \in Replicas :
        IsLeader(n) /\ state[n].term = LastTerm => Len(Log(n)') <= Len(Log(n))

MoveNext ==
    /\ \A n \in Replicas : state[n] # Removed
    /\ IF \E n \in Replicas : ENABLED Adds(n) THEN EagerNext
       ELSE IF \E n \in Replicas : ENABLED Finishes(n) THEN \E n \in Replicas : Finishes(n)
       ELSE EagerNext \/ Moves
    /\ AppendsNoOpOnly

WithFirstNoOp == [WithEntry(Fence(NotMember, 1), NoOp) EXCEPT !.storage.quorum_offset = 1]

\* Term 1, where the voters have the no-op. A Replace is in the channel from the start, for
\* each term, as a Write is
StartsWith(leader, new) ==
    /\ state = [n \in Replicas |->
           CASE n = FirstLeader -> leader
             [] n = New         -> new
             [] OTHER           -> Follow(WithFirstNoOp)]
    /\ messages = {WriteMessage(value) : value \in Values}
                  \union {ReplaceMessage(term, Old, New) : term \in 1..LastTerm}
    /\ meta = [term |-> 1, leader |-> FirstLeader, voters |-> Replicas \ {New}]

\* The new replica was just fenced, and has no entry
MoveSpec ==
    /\ StartsWith(Lead(WithFirstNoOp, {Replicas \ {New}}), Fence(NotMember, 1))
    /\ [][MoveNext]_vars

\* A later start: the new replica has caught up, and the leader has just appended the swap
SwapIsAppended ==
    LET swap == Swap(Old, New)
    IN StartsWith(Lead(WithEntry(WithFirstNoOp, swap),
                       NeededForSwap({Replicas \ {New}}, swap)),
                  Follow(WithFirstNoOp))

SwapSpec == SwapIsAppended /\ [][MoveNext]_vars

-----------------------------------------------------------------------------
(* What must always hold *)

MoveMessagesOK ==
    messages \subseteq FollowerMessages \union LeaderMessages \union FencedMessages
                       \union MoveMessages

\* If one replica is down, an election still has a majority of the voters that ctl asks
OneMayBeDown ==
    \A down \in Replicas :
        IsMajority({n \in Replicas : state[n] # Removed} \ {down}, Voters)

=============================================================================
