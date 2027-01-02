------------------------------- MODULE Leader -------------------------------
(***************************************************************************)
(* The leader of a term replicates its log to a majority, and answers a    *)
(* write once a majority has it.                                           *)
(*                                                                         *)
(*   client            leader             followers                        *)
(*     |---- Write ----->| appends it         |                            *)
(*     |                 |----- Append ------>| appends it                 *)
(*     |                 |<------ Ack --------|                            *)
(*     |                 | a majority has it                               *)
(*     |<--WriteResponse-|                    |                            *)
(*     |                 |----- Append ------>| learns that a majority has *)
(*     |                 |                    | it: the quorum offset      *)
(*                                                                         *)
(* Not here: how a replica becomes the leader (Fenced), and whether what   *)
(* the clients see is linear (spec/client).                                *)
(*                                                                         *)
(* System model: asynchronous, so a message or a step can take any time.   *)
(* Safety holds with any number of replicas that stop. Progress needs      *)
(* a fair receive, a leader that keeps running, and a majority of each     *)
(* ensemble that keeps running too.                                        *)
(*                                                                         *)
(* In Raynal's terms, replication is a total order broadcast: a Write      *)
(* broadcasts a value, and a replica delivers it once its quorum           *)
(* offset is there.                                                        *)
(***************************************************************************)
EXTENDS Follower, FiniteSets

WriteMessage(value) == [type |-> "Write", value |-> value]

\* The answer to a Write: a majority has the entry with its value
WriteResponseMessage(entry) ==
    [type |-> "WriteResponse", value |-> entry.value, offset |-> entry.offset]

LeaderMessages ==
    [type: {"Write"}, value: Values]
    \union
    [type: {"WriteResponse"}, value: Values, offset: Nat \ {0}]

(***************************************************************************)
(* The ensemble is the replicas that count for a majority. ctl decides it, *)
(* and gives it to the leader. Any two majorities of it share a replica:   *)
(* with {r1, r2, r3}, what r1 and r2 have is known to one of any two that  *)
(* elect the next leader.                                                  *)
(*                                                                         *)
(* A leader has two ensembles while the members change, and then needs a   *)
(* majority of each.                                                       *)
(***************************************************************************)
IsMajority(replicas, ensemble) ==
    2 * Cardinality(replicas \intersect ensemble) > Cardinality(ensemble)

IsMajorityOfEach(replicas, ensembles) ==
    \A ensemble \in ensembles : IsMajority(replicas, ensemble)

\* The swaps of two replicas in the log (Move). A real replica keeps the last one apart, as
\* its log is trimmed
SwapsIn(log) == {log[i].value : i \in 1..Len(log)} \intersect Swaps

\* One that was made before changes nothing: a name that left never comes back (Shard)
AfterSwap(ensemble, swap) ==
    IF swap.old \in ensemble THEN (ensemble \ {swap.old}) \union {swap.new} ELSE ensemble

\* A majority of each is needed: before the swaps, and after them
WithSwaps(ensemble, swaps) == {ensemble} \union {AfterSwap(ensemble, swap) : swap \in swaps}

-----------------------------------------------------------------------------

IsLeader(n) == state[n].role = "Leader"

\* The state with one more entry in its log, at the end and of its term
WithEntry(s, value) ==
    [s EXCEPT !.storage.log =
        Append(@, [term |-> s.term, offset |-> Len(@) + 1, value |-> value])]

\* The log has an entry for the write of the message already
HasWrite(log, m) == \E i \in 1..Len(log) : log[i].value = m.value

(***************************************************************************)
(* The leader appends a write once, also when its message comes again.     *)
(* Say a client writes x = 1, and then x = 2, and both are answered. A     *)
(* late copy of the first message would set x back to 1. An entry keeps    *)
(* the ID of its write, so the next leader finds it in its log too.        *)
(***************************************************************************)
HandleWrite(n) ==
    /\ IsLeader(n)
    /\ Receive(LAMBDA m :
          /\ m.type = "Write"
          /\ ~HasWrite(Log(n), m)
          /\ state' = [state EXCEPT ![n] = WithEntry(@, m.value)])
    /\ UNCHANGED messages

(***************************************************************************)
(* The leader sends any entry of its log, at any time, with the quorum     *)
(* offset that it has then. So it can send an entry again, to a follower   *)
(* that has it already, to tell its quorum offset. A real leader keeps     *)
(* a cursor for each follower, which picks the entry that comes next.      *)
(***************************************************************************)
SendEntry(n, offset) ==
    /\ IsLeader(n)
    /\ offset \in 1..Len(Log(n))
    /\ Send(AppendMessage(state[n].term, Log(n), offset, QuorumOffset(n)))
    /\ UNCHANGED state

\* An older Ack may come late, so the offset never goes back
HandleAck(n) ==
    /\ IsLeader(n)
    /\ Receive(LAMBDA m :
          /\ m.type = "Ack"
          /\ m.term = state[n].term
          /\ state' = [state EXCEPT ![n].quorum.acknowledged[m.sender] = Max(@, m.offset)])
    /\ UNCHANGED messages

\* A majority has the log of the leader up to the offset, as far as the leader knows: the
\* leader itself, and those that acknowledged this offset or a later one
MajorityHas(n, offset) ==
    LET holders == {n} \union
                   {replica \in Replicas : state[n].quorum.acknowledged[replica] >= offset}
    IN IsMajorityOfEach(holders, state[n].quorum.ensembles)

(***************************************************************************)
(* A majority isn't enough for an entry of an earlier term. It can still   *)
(* be replaced (figure 8 of the Raft paper):                               *)
(*                                                                         *)
(*   term 1  r1 leads, and appends x. No other replica gets it             *)
(*   term 2  r2 leads, elected with r3, and appends y. No other gets it    *)
(*   term 3  r1 leads, elected with r3, and sends x to r3                  *)
(*   term 4  r2 leads, elected with r3: y is of a newer term than x.       *)
(*           It replaces x by y                                            *)
(*                                                                         *)
(* In term 3, r1 and r3 are a majority with x, but it isn't safe. It is    *)
(* once both also have an entry of term 3 after it: r3 is then ahead of    *)
(* r2, and r2 can't be elected with it any more. So the quorum offset      *)
(* goes to that entry, and past x with it.                                 *)
(***************************************************************************)
IsOfOwnTerm(n, offset) == Log(n)[offset].term = state[n].term

AdvanceQuorumOffset(n, offset) ==
    /\ IsLeader(n)
    /\ offset \in (QuorumOffset(n) + 1)..Len(Log(n))
    /\ IsOfOwnTerm(n, offset)
    /\ MajorityHas(n, offset)
    /\ state' = [state EXCEPT ![n].storage.quorum_offset = offset]
    /\ UNCHANGED messages

\* A write is answered once its entry can't be lost: up to the quorum offset. It may be an
\* entry of an earlier term too. The leader doesn't know whether it was answered, and the
\* client may have sent the Write again. No client waits for an
\* entry that the leader wrote itself.
Answer(n, offset) ==
    /\ IsLeader(n)
    /\ offset \in 1..QuorumOffset(n)
    /\ Log(n)[offset].value \in Values
    /\ Send(WriteResponseMessage(Log(n)[offset]))
    /\ UNCHANGED state

-----------------------------------------------------------------------------
(* What must always hold *)

Leaders == {n \in Replicas : IsLeader(n)}

\* A follower has the log of its leader as far as it acknowledged it. It may differ once
\* the follower is in a newer term, with another leader.
AcknowledgedIsHeld ==
    \A n \in Leaders : \A follower \in Followers :
        state[follower].term = state[n].term =>
            LET offset == state[n].quorum.acknowledged[follower]
            IN /\ offset <= Len(Log(follower))
               /\ SubSeq(Log(follower), 1, offset) = SubSeq(Log(n), 1, offset)

\* No log has a write twice, also past the quorum offset. This gives the integrity of the
\* broadcast: a replica delivers a value once at most. Each term has its own no-op.
AppendedOnce ==
    \A n \in Replicas : \A i, j \in 1..Len(Log(n)) :
        Log(n)[i].value \in Values /\ Log(n)[i].value = Log(n)[j].value => i = j

\* The replicas that have the entry, whether the leader knows it or not
Holders(entry) ==
    {n \in Replicas : entry.offset <= Len(Log(n)) /\ Log(n)[entry.offset] = entry}

\* A majority has each entry up to the quorum offset of a leader
QuorumEntriesAreOnMajority ==
    \A n \in Leaders : \A i \in 1..QuorumOffset(n) :
        IsMajorityOfEach(Holders(Log(n)[i]), state[n].quorum.ensembles)

\* A majority has each write that was answered, at the offset of the answer. The
\* replicas that have it may have an older quorum offset.
AnsweredIsOnMajority ==
    \A m \in messages : m.type = "WriteResponse" =>
        LET holders == {n \in Replicas :
                           m.offset <= Len(Log(n)) /\ Log(n)[m.offset].value = m.value}
        IN \A n \in Leaders : IsMajorityOfEach(holders, state[n].quorum.ensembles)

=============================================================================
