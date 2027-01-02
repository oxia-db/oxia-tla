------------------------------ MODULE Transfer ------------------------------
(***************************************************************************)
(* The leader hands its shard over to another replica, e.g. before it      *)
(* shuts down. Nobody is fenced, and nobody waits for a lease.             *)
(*                                                                         *)
(*   ctl             r1, leads term 8            r2, follows it            *)
(*     |-- Transfer -->| stops to serve, and       |                       *)
(*     |               | appends "r2 leads next"   |                       *)
(*     |               |--------- Append --------->| appends it, and then  *)
(*     |               |                           | its own no-op: leads  *)
(*     |               |                           | term 9                *)
(*     |<------------ TransferResponse ------------|                       *)
(*     | r1 may close  |<---- Append(term 9) ------|                       *)
(*     |               | follows r2                |                       *)
(*                                                                         *)
(* THE ENTRY IS THE LAST ONE OF ITS TERM. r1 appends it in the same step   *)
(* in which it stops to take writes and to answer reads. This gives two    *)
(* things:                                                                 *)
(*                                                                         *)
(*   - r2 has all that r1 ever had, once it has the entry. So it needs no  *)
(*     majority for the entry, and nobody has to tell it of one.           *)
(*   - The lease of r1 doesn't count any more, before anybody can lead     *)
(*     after it. The leases of the leaders before r1 were over when ctl    *)
(*     named r1, or those leaders handed over too.                         *)
(*                                                                         *)
(* r1 still replicates, and answers the writes before the entry. It sends  *)
(* no heartbeat: each yes would make ctl wait longer if r2 fails. A real   *)
(* Append is a heartbeat too, and still does that. It only costs time.     *)
(*                                                                         *)
(* THERE IS NO WAY BACK. r2 may take over at any time later, so r1 never   *)
(* serves again in its term, and never names another replica. If r2 is     *)
(* down, ctl elects a leader (Fenced), and waits as always.                *)
(*                                                                         *)
(* r2 ANSWERS CTL, NOT R1. r1 may know that a majority has the entry while *)
(* r2 misses it. If r1 closed then, nobody could give it to r2.            *)
(*                                                                         *)
(* THE TERMS. ctl elects only in multiples of Stride, and a transfer goes  *)
(* to the next term, which must not be one of them. So a term has one      *)
(* leader, also when ctl elects at the same time, and ctl's term is the    *)
(* higher one. After Stride - 1 transfers in a row, r1 refuses the next    *)
(* one, and ctl has to elect.                                              *)
(*                                                                         *)
(* Not here: what ctl does with the answer, when it gives up and elects,   *)
(* and which replica it chooses (spec/ctl). It never chooses the leader    *)
(* itself. Nor that r2 first catches up, so that the pause is short.       *)
(*                                                                         *)
(* System model: as in LinearRead. Progress also needs r1 to run until r2  *)
(* leads. Without that, it needs an election.                              *)
(***************************************************************************)
EXTENDS LinearRead

CONSTANT Stride  \* between two terms of ctl

ASSUME Stride \in Nat \ {0}

\* The term is the one that the receiver leads
TransferMessage(n, term, to) ==
    [type |-> "Transfer", term |-> term, receiver |-> n, to |-> to]

\* The sender leads the term, which began with a transfer
TransferResponseMessage(n, term) ==
    [type |-> "TransferResponse", term |-> term, sender |-> n]

TransferMessages ==
    [type: {"Transfer"}, term: Nat, receiver: Replicas, to: Replicas]
    \union
    [type: {"TransferResponse"}, term: Nat, sender: Replicas]

-----------------------------------------------------------------------------

IsTermOfCtl(term) == term % Stride = 0

\* A follower doesn't know the ensembles, so the entry has them. A real one also has the
\* time of the lease, which ctl gave to the leader.
TransferEntry(s, to) ==
    [term |-> s.term, offset |-> Len(s.storage.log) + 1, value |-> TransferValue,
     to |-> to, ensembles |-> s.quorum.ensembles]

\* A real one also answers when it refuses, so that ctl elects at once
HandleTransfer(n) ==
    /\ Serves(n)
    /\ ~IsTermOfCtl(state[n].term + 1)
    /\ Receive(LAMBDA m :
          /\ m.type = "Transfer"
          /\ m.receiver = n
          /\ m.term = state[n].term
          /\ state' = [state EXCEPT ![n].storage.log =
                          Append(@, TransferEntry(state[n], m.to))])
    /\ UNCHANGED <<messages, now, heartbeat_checkpoint>>

(***************************************************************************)
(* An entry of an earlier term doesn't count. Say r2 gets the entry of     *)
(* term 8, but ctl fences it for term 16 before it takes over, and elects  *)
(* r3. r2 then follows r3, and its last entry is still the old one. If it  *)
(* led term 17 now, it would miss what r3 wrote.                           *)
(***************************************************************************)
IsOfThisTerm(n, entry) == entry.term = state[n].term

\* It starts as in HandleBecomeLeader, with the new term and the no-op on disk before it
\* sends anything. A real one also answers again when ctl asks.
TakeOver(n) ==
    /\ n \in Followers
    /\ EndsWithTransfer(Log(n))
    /\ LET last == Log(n)[Len(Log(n))]
           term == state[n].term + 1
       IN /\ last.to = n
          /\ IsOfThisTerm(n, last)
          /\ state' = [state EXCEPT ![n] =
                          Lead(WithEntry(Fence(@, term), NoOp), last.ensembles)]
          /\ Send(TransferResponseMessage(n, term))
    /\ UNCHANGED <<now, heartbeat_checkpoint>>

-----------------------------------------------------------------------------
(* What must always hold *)

NothingAfterTransfer ==
    \A n \in Replicas : \A i \in 1..(Len(Log(n)) - 1) :
        Log(n)[i].value = TransferValue => Log(n)[i + 1].term > Log(n)[i].term

=============================================================================
