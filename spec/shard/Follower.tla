------------------------------ MODULE Follower ------------------------------
(***************************************************************************)
(* A follower takes the entries of the leader of its term.                 *)
(*                                                                         *)
(*   leader                             follower                           *)
(*     |----- Append(entry) ------------->| appends it, if it has the      *)
(*     |                                  | entry before it, and cuts an   *)
(*     |                                  | entry that differs             *)
(*     |<------------- Ack ---------------| its log is the leader's so far *)
(*                                                                         *)
(* A follower that joins a newer term may have entries that its leader     *)
(* doesn't have. They go away here, once an entry of the leader differs.   *)
(* No message only cuts a log.                                             *)
(*                                                                         *)
(* Not here: how it joins a newer term (Fenced).                           *)
(*                                                                         *)
(* System model: asynchronous, so a message or a step can take any time.   *)
(* Progress needs a fair receive, and a leader that keeps running.         *)
(***************************************************************************)
EXTENDS Shard, UnreliableChannel

Max(a, b) == IF a > b THEN a ELSE b

\* The entry before the one at an offset
PreviousOf(log, offset) ==
    IF offset = 1
    THEN BeforeFirst
    ELSE LET previous == log[offset - 1]
         IN [term |-> previous.term, offset |-> previous.offset]

(***************************************************************************)
(* An Append has one entry of the leader, and names the one before it. Its *)
(* offset shows a follower that it misses an entry, and its term that it   *)
(* has one of another leader in that place. By LogsMatch, a follower that  *)
(* has the entry before has the leader's log up to it.                     *)
(*                                                                         *)
(* The Acks also give the leader its lease (LinearRead). A real leader     *)
(* sends a blank one, without an entry, when it has none to send. Here it  *)
(* sends an entry again that the follower has, which does the same.        *)
(*                                                                         *)
(* The stamp tells the leader which Append an Ack answers. Here it is the  *)
(* time when the Append was sent. A real message needs no time: the leader *)
(* remembers when it sent each offset of a stream, and gives a blank       *)
(* Append a number as its stamp.                                           *)
(***************************************************************************)
AppendMessage(term, log, offset, quorum_offset) ==
    [type          |-> "Append",
     term          |-> term,         \* the one that the shard of the leader is in
     previous      |-> PreviousOf(log, offset),
     entry         |-> log[offset],  \* its offset, its value, and the term that wrote it
     quorum_offset |-> quorum_offset,
     stamp         |-> Time]         \* only the leader that sent it uses it

\* The log of the sender is the leader's up to the offset. The stamp is the one of the
\* Append
AckMessage(n, append) ==
    [type |-> "Ack", term |-> state[n].term, sender |-> n,
     offset |-> append.entry.offset, stamp |-> append.stamp]

FollowerMessages ==
    [type: {"Append"}, term: Nat, previous: EntryId, entry: Entry,
     quorum_offset: Nat, stamp: Nat]
    \union
    [type: {"Ack"}, term: Nat, sender: Replicas, offset: Nat, stamp: Nat]

-----------------------------------------------------------------------------

\* The follower has the entry that comes before the one of the message
HasPrevious(log, m) ==
    /\ Len(log) >= m.previous.offset
    /\ PreviousOf(log, m.entry.offset) = m.previous

\* The follower has the entry of the message already. By LogsMatch, the term is enough
HasEntry(log, m) ==
    /\ Len(log) >= m.entry.offset
    /\ log[m.entry.offset].term = m.entry.term

\* With the entry, the log stays as it is, also when it is longer: the message may be an
\* old one, and the leader may count on what follows. Without it, the entry goes right
\* after the one before it. What else is there comes from another leader, and is cut.
UpdatedLog(log, m) ==
    IF HasEntry(log, m)
    THEN log
    ELSE Append(SubSeq(log, 1, m.previous.offset), m.entry)

\* Not past the message: what comes after it may differ from the leader's log
UpdatedQuorumOffset(quorum_offset, m) ==
    Max(quorum_offset, Min(m.quorum_offset, m.entry.offset))

UpdatedStorage(storage, m) ==
    [log           |-> UpdatedLog(storage.log, m),
     quorum_offset |-> UpdatedQuorumOffset(storage.quorum_offset, m)]

Followers == {n \in Replicas : state[n].role = "Follower"}

(***************************************************************************)
(* A follower without the entry before does nothing here. A real one       *)
(* answers with the term and offset of an entry of its own, which tells    *)
(* the leader where to continue. Here the leader may send any entry at any *)
(* time, so the answer would only add states.                              *)
(*                                                                         *)
(* Nor does one that doesn't support what is on with the entry. It looks   *)
(* at its log for that, as it may have the first entry of the term from    *)
(* before a restart, when it ran a newer version.                          *)
(***************************************************************************)
HandleAppend(n) ==
    /\ n \in Followers
    /\ Receive(LAMBDA m :
          /\ m.type = "Append"
          /\ m.term = state[n].term  \* not from the leader of an earlier term
          /\ HasPrevious(Log(n), m)
          /\ Supports(n, FeaturesOn(UpdatedLog(Log(n), m)))
          /\ state' = [state EXCEPT ![n].storage = UpdatedStorage(@, m),
                                    ![n].lease_stamp = Time]
          /\ Send(AckMessage(n, m)))

-----------------------------------------------------------------------------
(* What must always hold *)

\* A replica never takes back an entry up to its quorum offset, so it never cuts
\* there. A real one that would have to stops and reports it: the protocol is broken.
\* The quorum offset itself can only go back in a restart, which fences (Fenced).
QuorumEntriesAreKept ==
    [][\A n \in Replicas :
         /\ QuorumOffset(n)' >= QuorumOffset(n) \/ state[n]'.role = "Fenced"
         /\ Len(Log(n)') >= QuorumOffset(n)
         /\ SubSeq(Log(n)', 1, QuorumOffset(n)) = SubSeq(Log(n), 1, QuorumOffset(n))]_state

=============================================================================
