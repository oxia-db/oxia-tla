---------------------------- MODULE MCMoveLease ----------------------------
(***************************************************************************)
(* Reads with leases, while the shard moves and a new leader is elected.   *)
(* The old leader may have its lease from voters that the next election    *)
(* doesn't ask any more:                                                   *)
(*                                                                         *)
(*   r1 leads, and r3 says yes: r1 has a lease                             *)
(*   r4 takes the place of r3. r2 and r4 have the swap, and ctl stores it  *)
(*   ctl elects with r2 and r4, which never said yes, so it doesn't wait   *)
(*   r2 leads, and answers a read. A later read may still go to r1         *)
(*                                                                         *)
(* So a lease needs the voters that count now: with the swap, the yes of   *)
(* r3 isn't enough any more.                                               *)
(*                                                                         *)
(* The steps are those of MCLease, and the move adds its own at any time.  *)
(* No replica is removed: one that is gone only does nothing.              *)
(***************************************************************************)
EXTENDS MCLease, MCMove

\* As in MCLease, but here it matters who said yes
IsOverFromEach(m) ==
    CASE m.type \in {"Heartbeat", "HeartbeatResponse"} ->
            \/ ~IsRecent(m.sent) /\ \A read \in m.reads : ~IsLookedAt(read)
            \/ \E other \in messages :
                  /\ other.type = m.type
                  /\ m.type = "HeartbeatResponse" => other.sender = m.sender
                  /\ DoesAllOf(other, m) /\ ~DoesAllOf(m, other)
      [] m.type = "Read" -> ~IsLookedAt(m.read)
      [] OTHER -> FALSE

\* No read is sent after the write, as there is none
AfterFirst == [read \in {FirstRead, AfterRead} |-> IF read = FirstRead THEN {} ELSE {FirstRead}]

\* A restart only takes away here: the replica leads and follows no more, and ctl waits longer.
\* That the last heartbeat is lost is in MCLease
NoRestart(n) == FALSE

\* As in MCMove, with the time
MoveLeaseNext ==
    LET same == UNCHANGED <<now, last_heartbeat>>
        isAdding == \/ ENABLED AddsMessage
                    \/ \E n \in Replicas : ENABLED (same /\ Adds(n))
        finishing == {n \in Replicas : ENABLED (same /\ Finishes(n))}
    IN /\ Responses(AfterRead) = {}
       /\ IF isAdding THEN LeaseNext
          ELSE IF finishing # {} THEN \E n \in finishing : same /\ Finishes(n)
          ELSE LeaseNext \/ (same /\ ~IsElectionOver /\ StoreVoters)

\* All four have the no-op and follow the old leader, which has just appended the swap. An
\* election before that is one of MCLease. A yes from before it may still come now, as a
\* message doesn't say which voters the leader needed then
MoveLeaseSpec ==
    /\ SwapIsAppended
    /\ StartTime
    /\ [][MoveLeaseNext]_<<vars, now, last_heartbeat>>

=============================================================================
