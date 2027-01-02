-------------------------------- MODULE Move --------------------------------
(***************************************************************************)
(* A shard moves to another replica while it serves: no election, and the  *)
(* same leader in the same term. Say r4 takes the place of r3:             *)
(*                                                                         *)
(*   ctl                 r1, leads         r2, r3, r4                      *)
(*     | stores the move   |                  |                            *)
(*     |------ NewTerm (the current term) --->| r4 makes its storage       *)
(*     |---- Replace ----->|                  |                            *)
(*     |                   |----- Append ---->| r4 catches up              *)
(*     |                   | appends the swap |                            *)
(*     |                   |----- Append ---->|                            *)
(*     |                   |<----- Ack -------|                            *)
(*     |                   | a majority before the swap has it, and one    *)
(*     |                   | after it                                      *)
(*     |<-ReplaceResponse--|                  |                            *)
(*     | stores the voters, and then removes r3                            *)
(*                                                                         *)
(* THE LOG DECIDES WHO VOTES. The voters are the ensemble: the replicas    *)
(* that count for a majority. An observer has the same log, but doesn't    *)
(* count. The shard has three voters and one observer all the time: r4     *)
(* observes before the swap, and r3 after it.                              *)
(*                                                                         *)
(* CTL MAY KNOW IT LATE, so an election may ask the old voters. Say r1     *)
(* and r4 have x, which came after the swap, and ctl has the answers of r2 *)
(* and r3. They are a majority of the old voters, which had to have the    *)
(* swap too: one of the two tells it to ctl. So ctl also waits for a       *)
(* majority of the new voters, and r1 or r4 has x.                         *)
(*                                                                         *)
(* This is what ctl has to do, beside what Fenced says:                    *)
(*                                                                         *)
(*   - it stores r4 before it calls it, and then always fences all four;   *)
(*   - it needs a majority of the voters that it stored, and if an answer  *)
(*     has a swap, also one of the voters after it (WithSwaps). r4 counts  *)
(*     for that even if its own log doesn't have the swap yet;             *)
(*   - it removes r3 only once it has stored the new voters. Else r3 may   *)
(*     be missing in an election that asks the old ones;                   *)
(*   - it makes one move at a time, and the next one after that;           *)
(*   - it never uses the name of a removed replica again. What is left of  *)
(*     the old one is as a lost disk (Shard).                              *)
(*                                                                         *)
(* Not here: ctl itself (spec/ctl). The models play it. Nor a move         *)
(* together with a transfer of the leader, e.g. as r3 leads.               *)
(*                                                                         *)
(* System model: as in Fenced. Progress also needs a majority of the       *)
(* voters before the swap and one after it, until ctl has stored them.     *)
(***************************************************************************)
EXTENDS Fenced

ReplaceMessage(term, old, new) ==
    [type |-> "Replace", term |-> term, old |-> old, new |-> new]

\* The swap can't be lost any more
ReplaceResponseMessage(term, swap) ==
    [type |-> "ReplaceResponse", term |-> term, swap |-> swap]

MoveMessages ==
    [type: {"Replace"}, term: Nat, old: Replicas, new: Replicas]
    \union
    [type: {"ReplaceResponse"}, term: Nat, swap: Swaps]

-----------------------------------------------------------------------------

\* The voters before the swap, and those after it
NeededForSwap(ensembles, swap) == UNION {WithSwaps(e, {swap}) : e \in ensembles}

(***************************************************************************)
(* From the swap on, the leader needs a majority of the voters before it   *)
(* and one of those after it. ctl calls again until it has the answer, so  *)
(* the log may have the swap already, also from an earlier leader.         *)
(*                                                                         *)
(* A real leader waits until the new replica has caught up. Else a         *)
(* majority may have to wait for it, if another replica is down. That is   *)
(* only for progress, so here the leader may do it at any time.            *)
(***************************************************************************)
HandleReplace(n) ==
    /\ IsLeader(n)
    /\ Receive(LAMBDA m :
          LET swap == Swap(m.old, m.new)
          IN /\ m.type = "Replace"
             /\ m.term = state[n].term
             /\ swap \notin SwapsIn(Log(n))
             /\ state' = [state EXCEPT ![n] =
                   [WithEntry(@, swap) EXCEPT
                       !.quorum.ensembles = NeededForSwap(@, swap)]])
    /\ UNCHANGED messages

\* The swap is up to the quorum offset, so each later leader has it, and the voters before it
\* aren't needed any more. This doesn't wait for ctl. A new leader answers too
FinishSwap(n) ==
    /\ IsLeader(n)
    /\ \E swap \in SwapsIn(SubSeq(Log(n), 1, QuorumOffset(n))) :
          /\ state' = [state EXCEPT ![n].quorum.ensembles = {AfterSwap(e, swap) : e \in @}]
          /\ Send(ReplaceResponseMessage(state[n].term, swap))

=============================================================================
