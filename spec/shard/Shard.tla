------------------------------- MODULE Shard -------------------------------
(***************************************************************************)
(* The replicas of one shard: their state, their roles, and how one role   *)
(* becomes another.                                                        *)
(*                                                                         *)
(* A replica is a copy of the shard, on a data server of its own. If that  *)
(* data server loses its disk, the replica is gone for good. A new one     *)
(* takes its place, under a new name: nobody takes it for the old one.     *)
(* The name is the data server and an ID that it keeps on its disk. With   *)
(* an empty disk it makes a new ID, and refuses messages for the old one.  *)
(* So a data server that lost the disk of r2 comes back as, say, r4.       *)
(*                                                                         *)
(* A replica has one state. Each state is a role with its own values, as   *)
(* in the code (oxia-ds-shard, src/state):                                 *)
(*                                                                         *)
(*   NotMember  it has no storage yet                                      *)
(*   Fenced     its term has no leader yet, as far as it knows             *)
(*   Follower   it takes the entries of the leader of its term             *)
(*   Leader     it leads its term, and has a quorum                        *)
(*                                                                         *)
(* A role has only the values that it needs. So TLC fails when an action   *)
(* uses, say, the quorum of a follower.                                    *)
(*                                                                         *)
(* System model: replicas crash and recover. One comes back fenced,        *)
(* with what is on disk: its term and its log. It may have an older        *)
(* quorum offset, and learns it again. The crash itself is in Fenced.      *)
(***************************************************************************)
EXTENDS Integers, Sequences

CONSTANTS
    Replicas,   \* also those that have no storage yet
    Values      \* what the clients write. Each value is sent as one write, so it
                \* stands for the ID that a real write has beside its value

VARIABLE state  \* [Replicas -> States]

\* Only a lease needs the time (LinearRead). A model with leases replaces this by the real
\* time, and in any other no time passes
Time == 0

\* What only newer versions know, e.g. a new kind of entry (Fenced). A model with features
\* replaces this, and in any other there are none
Features == {}

(***************************************************************************)
(* The values of a role                                                    *)
(***************************************************************************)

\* The value of the entry that starts a term (Fenced). No client wrote it
NoOp == "NoOp"

ASSUME NoOp \notin Values

\* The term is the one of the leader that wrote the entry, and it stays. The shard has a
\* term of its own, the one that it is in now (States). The first entry of a term has the
\* features that are on in the term, and no other entry has any.
Entry == [term: Nat, offset: Nat \ {0}, value: Values \union {NoOp},
          features: SUBSET Features]

\* The term and the offset name an entry
EntryId == [term: Nat, offset: Nat]

\* What comes before the first entry. Offsets start at 1 here, and at 0 in the code
BeforeFirst == [term |-> 0, offset |-> 0]

(***************************************************************************)
(* The storage goes from one state to the next. Three offsets say how far  *)
(* an entry has come, on each replica:                                     *)
(*                                                                         *)
(*   durable_offset  on its disk, in its log: a crash doesn't lose it      *)
(*   quorum_offset   on the disks of a majority, and never lost or changed *)
(*                   any more, as far as it knows                          *)
(*   commit_offset   committed to its database                             *)
(*                                                                         *)
(*   log     1  2  3  4  5  6                                              *)
(*                 |     |  durable_offset                                 *)
(*                 |     quorum_offset                                     *)
(*                 commit_offset                                           *)
(*                                                                         *)
(* Only the quorum offset is a value here. The durable offset is the       *)
(* length of the log. Only that of a leader can be lower, which counts     *)
(* when it crashes (Fenced). The database follows from the log up to the   *)
(* quorum offset, sooner or later, so it would only add states.            *)
(***************************************************************************)
Storage == [log: Seq(Entry), quorum_offset: Nat]

EmptyStorage == [log |-> <<>>, quorum_offset |-> 0]

\* What the leader needs for its quorum offset and its lease: a majority of each ensemble,
\* one or two of them, and for each replica the last offset and the latest stamp that it
\* acknowledged
Quorum == [ensembles: SUBSET SUBSET Replicas,
           acknowledged: [Replicas -> Nat], stamp: [Replicas -> Nat]]

\* It has no storage, and is before the first term, which is 1
NotMember == [role |-> "NotMember", term |-> 0]

\* One without a storage starts with an empty one
StorageOf(s) == IF s = NotMember THEN EmptyStorage ELSE s.storage

\* When the replica last sent an Ack, to any leader, on its own clock. It isn't the stamp of
\* the Append, which is from the clock of the leader. 0 is never
LeaseStampOf(s) == IF s = NotMember THEN 0 ELSE s.lease_stamp

\* The features that the version of the replica supports. One without a storage starts with
\* the newest version. One with an older version is the same as one that restarts at once
SupportedOf(s) == IF s = NotMember THEN Features ELSE s.supported

States ==
    {NotMember}
    \union [role: {"Fenced", "Follower"}, term: Nat, storage: Storage,
            lease_stamp: Nat, supported: SUBSET Features]
    \union [role: {"Leader"}, term: Nat, storage: Storage,
            lease_stamp: Nat, supported: SUBSET Features, quorum: Quorum]

(***************************************************************************)
(* From one state to the next. The storage, the lease stamp and what the   *)
(* replica supports always go along. The quorum doesn't: a leader starts   *)
(* to count again in each term. The caller checks that it may go to that   *)
(* state.                                                                  *)
(***************************************************************************)

AsFenced(s, term) ==
    [role        |-> "Fenced",
     term        |-> term,
     storage     |-> StorageOf(s),
     lease_stamp |-> LeaseStampOf(s),
     supported   |-> SupportedOf(s)]

AsFollower(s) == [s EXCEPT !.role = "Follower"]

AsLeader(s, ensembles) ==
    [role        |-> "Leader",
     term        |-> s.term,
     storage     |-> s.storage,
     lease_stamp |-> s.lease_stamp,
     supported   |-> s.supported,
     quorum      |-> [ensembles    |-> ensembles,
                      acknowledged |-> [n \in Replicas |-> 0],
                      stamp        |-> [n \in Replicas |-> 0]]]

-----------------------------------------------------------------------------

Log(n) == StorageOf(state[n]).log
QuorumOffset(n) == StorageOf(state[n]).quorum_offset

\* What is on by a log: what the first entry of its newest term has
FeaturesOn(log) ==
    UNION {log[i].features : i \in {i \in 1..Len(log) : log[i].term = log[Len(log)].term}}

Supports(n, features) == features \subseteq state[n].supported

Min(a, b) == IF a < b THEN a ELSE b

-----------------------------------------------------------------------------
(* What must always hold *)

StateOK == state \in [Replicas -> States]

\* An entry is in the log at its offset, so a log has no gap
EntriesInPlace == \A n \in Replicas : \A i \in 1..Len(Log(n)) : Log(n)[i].offset = i

\* A replica has every entry up to its quorum offset
QuorumOffsetWithinLog == \A n \in Replicas : QuorumOffset(n) <= Len(Log(n))

\* Two logs with the same term at an offset are the same up to it
LogsMatch ==
    \A a, b \in Replicas :
        \A i \in 1..Min(Len(Log(a)), Len(Log(b))) :
            Log(a)[i].term = Log(b)[i].term =>
                SubSeq(Log(a), 1, i) = SubSeq(Log(b), 1, i)

\* No two replicas have a different entry up to the quorum offsets of both. This is
\* the total order of a total order broadcast, where a replica delivers an entry once
\* its quorum offset is there. It holds for those that stop later too (uniform).
LogsAgreeUpToQuorum ==
    \A a, b \in Replicas :
        LET both == Min(QuorumOffset(a), QuorumOffset(b))
        IN SubSeq(Log(a), 1, both) = SubSeq(Log(b), 1, both)

=============================================================================
