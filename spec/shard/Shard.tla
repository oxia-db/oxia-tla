------------------------------- MODULE Shard -------------------------------
(***************************************************************************)
(* A shard on each data server: its state, its roles, and how one becomes  *)
(* another.                                                                *)
(*                                                                         *)
(* A data server has one state for the shard. Each state is a role with    *)
(* its own values, as in the code (oxia-ds-shard, src/state):              *)
(*                                                                         *)
(*   NotMember  it has no copy of the shard                                *)
(*   Fenced     its term has no leader yet, as far as it knows             *)
(*   Follower   it takes the entries of the leader of its term             *)
(*   Leader     it leads its term, and has a quorum                        *)
(*                                                                         *)
(* A role has only the values that it needs. So TLC fails when an action   *)
(* uses, say, the quorum of a follower.                                    *)
(*                                                                         *)
(* System model: data servers crash and recover. One comes back fenced,    *)
(* with what is on disk: its term and its log. It may know less of what is *)
(* committed, and learns it again. The crash itself isn't here.            *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS
    DataServers,    \* those that can have a copy of the shard
    Values          \* what the clients write. Each value is sent as one write, so it
                    \* stands for the ID that a real write has beside its value

VARIABLE state  \* [DataServers -> States]

(***************************************************************************)
(* The values of a role                                                    *)
(***************************************************************************)

\* The term is the one of the leader that wrote the entry, and it stays. The shard has a
\* term of its own, the one that it is in now (States).
Entry == [term: Nat, offset: Nat \ {0}, value: Values]

\* The term and the offset name an entry
EntryId == [term: Nat, offset: Nat]

\* What comes before the first entry. Offsets start at 1 here, and at 0 in the code
BeforeFirst == [term |-> 0, offset |-> 0]

\* What goes from one state to the next. The entries up to `commit` are known as
\* committed.
Storage == [log: Seq(Entry), commit: Nat]

EmptyStorage == [log |-> <<>>, commit |-> 0]

\* What the leader needs to commit an entry: a majority of each ensemble, one
\* or two of them, and the last offset that each data server acknowledged
Quorum == [ensembles: SUBSET SUBSET DataServers, acknowledged: [DataServers -> Nat]]

NotMember == [role |-> "NotMember"]

States ==
    {NotMember}
    \union [role: {"Fenced", "Follower"}, term: Nat, storage: Storage]
    \union [role: {"Leader"}, term: Nat, storage: Storage, quorum: Quorum]

(***************************************************************************)
(* From one state to the next. The storage always goes along. The quorum   *)
(* doesn't: a leader starts to count again in each term. The caller checks *)
(* that it may go to that state.                                           *)
(***************************************************************************)

Fence(s, term) ==
    [role    |-> "Fenced",
     term    |-> term,
     storage |-> IF s = NotMember THEN EmptyStorage ELSE s.storage]

Follow(s) == [role |-> "Follower", term |-> s.term, storage |-> s.storage]

Lead(s, ensembles) ==
    [role    |-> "Leader",
     term    |-> s.term,
     storage |-> s.storage,
     quorum  |-> [ensembles    |-> ensembles,
                  acknowledged |-> [n \in DataServers |-> 0]]]

-----------------------------------------------------------------------------

\* The data servers that have a copy of the shard
Replicas == {n \in DataServers : state[n] # NotMember}

Log(n) == state[n].storage.log
Commit(n) == state[n].storage.commit

Min(a, b) == IF a < b THEN a ELSE b

-----------------------------------------------------------------------------
(* What must always hold *)

StateOK == state \in [DataServers -> States]

\* An entry is in the log at its offset, so a log has no gap
EntriesInPlace == \A n \in Replicas : \A i \in 1..Len(Log(n)) : Log(n)[i].offset = i

\* A data server has every entry that it knows as committed
CommitWithinLog == \A n \in Replicas : Commit(n) <= Len(Log(n))

\* Two logs with the same term at an offset are the same up to it
LogsMatch ==
    \A a, b \in Replicas :
        \A i \in 1..Min(Len(Log(a)), Len(Log(b))) :
            Log(a)[i].term = Log(b)[i].term =>
                SubSeq(Log(a), 1, i) = SubSeq(Log(b), 1, i)

\* No two data servers have a different committed entry at an offset. This is the
\* total order of a total order broadcast, where a data server delivers an entry
\* once it knows it as committed. It holds for those that stop later too (uniform).
CommittedAgree ==
    \A a, b \in Replicas :
        LET both == Min(Commit(a), Commit(b))
        IN SubSeq(Log(a), 1, both) = SubSeq(Log(b), 1, both)

=============================================================================
