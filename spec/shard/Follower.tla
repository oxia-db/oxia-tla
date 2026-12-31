------------------------------ MODULE Follower ------------------------------
(***************************************************************************)
(* A follower takes the entries of the leader of its term.                 *)
(*                                                                         *)
(*   leader                             follower                           *)
(*     |----- Append(entry, commit) ----->| appends it, if it has the      *)
(*     |                                  | entry before it, and cuts an   *)
(*     |                                  | entry that differs             *)
(*     |<------------- Ack ---------------| its log is the leader's so far *)
(*                                                                         *)
(* A follower that joins a newer term may have entries that its leader     *)
(* doesn't have. They go away here, once an entry of the leader differs.   *)
(* No message only cuts a log.                                             *)
(*                                                                         *)
(* Not here: how it joins a newer term.                                    *)
(*                                                                         *)
(* System model: asynchronous, so a message or a step can take any time.   *)
(* Progress needs a fair receive, and a leader that keeps running.         *)
(***************************************************************************)
EXTENDS Shard, UnreliableChannel

Max(a, b) == IF a > b THEN a ELSE b

\* The term of the entry at an offset; 0 is the offset before the first entry
TermAt(log, offset) == IF offset = 0 THEN 0 ELSE log[offset].term

(***************************************************************************)
(* An Append has one entry of the leader, and the term of the entry before *)
(* it. The offset shows a follower that it misses an entry before this     *)
(* one, and the term that it has one of another leader in that place. By   *)
(* LogsMatch, a follower that has the entry before has the leader's log up *)
(* to it.                                                                  *)
(*                                                                         *)
(* A real leader also sends one without an entry, to tell only its commit  *)
(* offset. Here it sends an entry again that the follower has.             *)
(***************************************************************************)
AppendMessage(term, log, offset, commit) ==
    [type          |-> "Append",
     term          |-> term,          \* the one that the shard of the leader is in
     previous_term |-> TermAt(log, offset - 1),
     entry         |-> log[offset],   \* its offset, its value, and the term that wrote it
     commit        |-> commit]

\* The log of the sender is the leader's up to the offset
AckMessage(n, offset) ==
    [type |-> "Ack", term |-> state[n].term, sender |-> n, offset |-> offset]

FollowerMessages ==
    [type: {"Append"}, term: Nat, previous_term: Nat, entry: Entry, commit: Nat]
    \union
    [type: {"Ack"}, term: Nat, sender: DataServers, offset: Nat]

-----------------------------------------------------------------------------

\* The message is from the leader of the follower's term, not an earlier one
IsOfTerm(n, m) == m.term = state[n].term

\* The follower has the entry that comes before the one of the message
HasPrevious(log, m) ==
    /\ Len(log) >= m.entry.offset - 1
    /\ TermAt(log, m.entry.offset - 1) = m.previous_term

\* The follower has a different entry in the place of the one of the message
Conflicts(log, m) ==
    /\ Len(log) >= m.entry.offset
    /\ TermAt(log, m.entry.offset) # m.entry.term

\* The follower cuts its log only where an entry differs, and takes the leader's.
\* An entry that it has already changes nothing. A longer log is no reason to
\* cut: the message may be an old one, and the leader may count on what follows.
LogAfter(log, m) ==
    CASE Conflicts(log, m)         -> Append(SubSeq(log, 1, m.entry.offset - 1), m.entry)
      [] Len(log) < m.entry.offset -> Append(log, m.entry)
      [] OTHER                     -> log

\* Not past the message: what comes after it may differ from the leader's log
CommitAfter(m) == Min(m.commit, m.entry.offset)

StorageAfter(storage, m) ==
    [log    |-> LogAfter(storage.log, m),
     commit |-> Max(storage.commit, CommitAfter(m))]

(***************************************************************************)
(* A follower without the entry before does nothing here. A real one       *)
(* answers with the term and offset of an entry of its own, which tells    *)
(* the leader where to continue. Here the leader may send any entry at any *)
(* time, so the answer would only add states.                              *)
(***************************************************************************)
TakeAppend(n) ==
    /\ state[n].role = "Follower"
    /\ Receive(LAMBDA m :
          /\ m.type = "Append"
          /\ IsOfTerm(n, m)
          /\ HasPrevious(Log(n), m)
          /\ state' = [state EXCEPT ![n].storage = StorageAfter(@, m)]
          /\ Send(AckMessage(n, m.entry.offset)))

-----------------------------------------------------------------------------
(* What must always hold *)

\* A data server never takes back what it knows as committed, so it never cuts
\* there. A real one that would have to stops and reports it: the protocol is broken.
CommittedIsKept ==
    [][\A n \in Members :
         /\ Commit(n)' >= Commit(n)
         /\ Len(Log(n)') >= Commit(n)
         /\ SubSeq(Log(n)', 1, Commit(n)) = SubSeq(Log(n), 1, Commit(n))]_state

=============================================================================
