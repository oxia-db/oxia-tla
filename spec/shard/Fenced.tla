------------------------------- MODULE Fenced -------------------------------
(***************************************************************************)
(* How a replica goes to a newer term: ctl fences it, and then it leads    *)
(* that term, or follows the leader of it. ctl, the control plane of Oxia, *)
(* decides who leads.                                                      *)
(*                                                                         *)
(*   ctl                                 replica                           *)
(*     |------- NewTerm(term) --------->| stops what it did: fenced        *)
(*     |<------ NewTermResponse --------| says what its last entry is      *)
(*     | has the answers of a majority, |                                  *)
(*     | and takes the best last entry  |                                  *)
(*     |------ BecomeLeader(term) ----->| appends a no-op, and leads       *)
(*     |<---- BecomeLeaderResponse -----|                                  *)
(*                                                                         *)
(*   leader                              replica                           *)
(*     |------- Append(term) ---------->| follows the leader of the term   *)
(*                                                                         *)
(* The new leader has to have each entry up to the quorum offset of any    *)
(* leader before it: they are never lost. Two rules give that.             *)
(*                                                                         *)
(* A MAJORITY OF ANSWERS IS ENOUGH. A majority has such an entry, and any  *)
(* two majorities share a replica, so one that answered has it. Say r1     *)
(* leads term 1, and r2 has its entry x too. r2 and r3 answer the NewTerm  *)
(* of term 2: r2 has x. r1 may still lead term 1 and append y, but r2 and  *)
(* r3 are fenced and don't take it. So no majority gets an entry that the  *)
(* answers don't show.                                                     *)
(*                                                                         *)
(* THE BEST LAST ENTRY WINS: the one of the newest term, and of those the  *)
(* one with the highest offset. Say these are the terms of the entries:    *)
(*                                                                         *)
(*   offset  1  2  3                                                       *)
(*   r1      1  1  1   led term 1. No other got its entries 2 and 3        *)
(*   r2      1  2      leads term 2, elected with r3                       *)
(*   r3      1  2                                                          *)
(*                                                                         *)
(* A majority has the entry of term 2. r1 has the longest log, but not     *)
(* that entry: an offset says nothing between two terms. A last entry of   *)
(* term 2 says that the log is the one of the leader of term 2 so far      *)
(* (LogsMatch), and that leader had all that must not be lost. In the same *)
(* term, the longer log has all that the shorter one has.                  *)
(*                                                                         *)
(* This is what ctl has to do:                                             *)
(*                                                                         *)
(*   - it uses a term for one election only, and a newer one each time;    *)
(*   - it calls each replica of the ensemble by name, and counts only      *)
(*     their answers, and only those for this term;                        *)
(*   - it chooses from the answers of a majority, by the best last entry;  *)
(*   - it names one leader for a term, and gives it the ensemble;          *)
(*   - it names the leader only once the last Ack of each of these         *)
(*     replicas is long enough ago (LinearRead);                           *)
(*   - it sends only features that each replica of the ensemble said for   *)
(*     this term that it supports, and doesn't count one that doesn't      *)
(*     support what is on by its log.                                      *)
(*                                                                         *)
(* Not here: the steps of ctl, which keep these rules (spec/ctl/Election). *)
(* The models of this folder play it, in fewer steps. Nor how a new        *)
(* replica takes the place of a lost one.                                  *)
(*                                                                         *)
(* System model: asynchronous, and replicas crash and recover, any number  *)
(* of them and at any time. One that loses its disk takes no step any      *)
(* more. Progress needs a fair receive, and a last term whose leader keeps *)
(* running, with a majority.                                               *)
(***************************************************************************)
EXTENDS Leader

NewTermMessage(n, term) == [type |-> "NewTerm", term |-> term, receiver |-> n]

\* The last entry is the one before the next. BeforeFirst for an empty log
LastOf(log) == PreviousOf(log, Len(log) + 1)

\* The answer to a NewTerm: the replica is fenced in the term. A real one syncs its log
\* first, so a crash can't take the entry back. It tells how long ago its last Ack was,
\* and not when, as ctl has another clock. The features are those that are on by its log.
NewTermResponseMessage(n, term) ==
    [type |-> "NewTermResponse", term |-> term, sender |-> n,
     last_entry |-> LastOf(Log(n)),
     lease_elapsed |-> Time - LeaseStampOf(state[n]),
     supported |-> SupportedOf(state[n]), features |-> FeaturesOn(Log(n))]

\* The features are those to add
BecomeLeaderMessage(n, term, ensemble, features) ==
    [type |-> "BecomeLeader", term |-> term, receiver |-> n, ensemble |-> ensemble,
     features |-> features]

BecomeLeaderResponseMessage(n, term) ==
    [type |-> "BecomeLeaderResponse", term |-> term, sender |-> n]

GetStatusMessage(n) == [type |-> "GetStatus", receiver |-> n]

\* Only the features that stay on: no entry up to the quorum offset is lost
GetStatusResponseMessage(n) ==
    [type |-> "GetStatusResponse", term |-> state[n].term, sender |-> n,
     role |-> state[n].role,
     features |-> FeaturesOn(SubSeq(Log(n), 1, QuorumOffset(n)))]

FencedMessages ==
    [type: {"NewTerm"}, term: Nat, receiver: Replicas]
    \union
    [type: {"NewTermResponse"}, term: Nat, sender: Replicas, last_entry: EntryId,
     lease_elapsed: Nat, supported: SUBSET Features, features: SUBSET Features]
    \union
    [type: {"BecomeLeader"}, term: Nat, receiver: Replicas, ensemble: SUBSET Replicas,
     features: SUBSET Features]
    \union
    [type: {"BecomeLeaderResponse"}, term: Nat, sender: Replicas]
    \union
    [type: {"GetStatus"}, receiver: Replicas]
    \union
    [type: {"GetStatusResponse"}, term: Nat, sender: Replicas,
     role: {"NotMember", "Fenced", "Follower", "Leader"}, features: SUBSET Features]

-----------------------------------------------------------------------------

(***************************************************************************)
(* A replica is fenced in any role, also when it leads. It answers a copy  *)
(* of the call again, as long as it is still fenced in that term.          *)
(*                                                                         *)
(* One that has no storage yet makes an empty one, and answers too. So a   *)
(* new shard needs nothing else to start. It is safe only as a lost disk   *)
(* is a lost replica. Say r1 and r2 have x, and r2 loses its disk. If it   *)
(* came back as r2, with an empty log, it and r3 would be a majority       *)
(* without x.                                                              *)
(***************************************************************************)
HandleNewTerm(n) ==
    Receive(LAMBDA m :
        /\ m.type = "NewTerm"
        /\ m.receiver = n
        /\ \/ m.term > state[n].term
           \/ m.term = state[n].term /\ state[n].role = "Fenced"
        /\ state' = [state EXCEPT ![n] = AsFenced(@, m.term)]
        /\ Send(NewTermResponseMessage(n, m.term)))

(***************************************************************************)
(* WHAT IS ON STAYS ON. The features of a term are in its first entry, the *)
(* no-op, and hold for all of its entries. The leader takes what is on by  *)
(* its log, and adds what ctl sends. So ctl can turn nothing off, also     *)
(* with an old list or an empty one.                                       *)
(*                                                                         *)
(* Say that f is on in term 1. If a majority has the no-op with f, each    *)
(* later leader has it in its log, and f stays on. If only r1 has it, r2   *)
(* and r3 may elect r2, and f is lost with that entry.                     *)
(***************************************************************************)
TermFeatures(log, m) == FeaturesOn(log) \union m.features

(***************************************************************************)
(* A leader starts with a no-op, an entry that no client wrote. Its quorum *)
(* offset only goes to an entry of its own term (IsOfOwnTerm). Say it has  *)
(* x of an earlier term, whose client waits for the answer. Without a new  *)
(* write, x would wait forever. The no-op is of its own term, and once a   *)
(* majority has it, the quorum offset goes there, and past x.              *)
(*                                                                         *)
(* A replica never leads a term twice. Its no-op is on disk before it      *)
(* sends anything, so one whose last entry is of the term may have led it. *)
(* Say it could lead term 2 again:                                         *)
(*                                                                         *)
(*   r1 leads term 2 and sends x, at offset 2, to r2, which has it         *)
(*   r1 crashes before its own disk has x, and restarts without it         *)
(*   r1 gets a copy of BecomeLeader(2), and leads again                    *)
(*   r1 appends y at offset 2, also of term 2                              *)
(*                                                                         *)
(* Now x and y have the same term and offset, and nobody sees that they    *)
(* differ: the Ack of r2 for x counts for y.                               *)
(*                                                                         *)
(* One that restarted with an older version after its answer may not       *)
(* support the features of the term any more. It doesn't lead.             *)
(*                                                                         *)
(* It answers that it leads, and again when the call comes again while it  *)
(* leads that term. A real one also answers when it can't lead the term    *)
(* any more, so that ctl starts the next one at once. ctl may do that at   *)
(* any time, so that answer isn't here.                                    *)
(***************************************************************************)
HandleBecomeLeader(n) ==
    Receive(LAMBDA m :
        /\ m.type = "BecomeLeader"
        /\ m.receiver = n
        /\ m.term = state[n].term
        /\ \/ /\ state[n].role = "Fenced"
              /\ LastOf(Log(n)).term < state[n].term
              /\ LET features == TermFeatures(Log(n), m)
                 IN /\ Supports(n, features)
                    /\ state' = [state EXCEPT ![n] =
                                    AsLeader(WithEntry(@, NoOp, features), {m.ensemble})]
           \/ IsLeader(n) /\ UNCHANGED state
        /\ Send(BecomeLeaderResponseMessage(n, m.term)))

\* It only tells how it is now. That may have changed when ctl takes the answer
HandleGetStatus(n) ==
    /\ Receive(LAMBDA m :
          /\ m.type = "GetStatus"
          /\ m.receiver = n
          /\ Send(GetStatusResponseMessage(n)))
    /\ UNCHANGED state

(***************************************************************************)
(* An Append of a leader that the replica doesn't follow yet. Only the     *)
(* leader of a term sends one of that term, so the replica follows it,     *)
(* also when it led an earlier term itself.                                *)
(*                                                                         *)
(* This is how one that was away joins. Say r1 and r2 elect r1 in term 2,  *)
(* while r3 is down. r3 comes back in term 1, and gets an Append of term   *)
(* 2: it goes to term 2, and no NewTerm is needed. It keeps its log. What  *)
(* the leader doesn't have goes away later (HandleAppend).                 *)
(*                                                                         *)
(* This step takes only the term from the message. HandleAppend takes the  *)
(* entry, as a step of its own: the entry before it may still be missing.  *)
(*                                                                         *)
(* A leader that restarted may take an Append that it sent itself. A real  *)
(* one doesn't send to itself. It is then a follower without a leader.     *)
(***************************************************************************)
HandleNewLeader(n) ==
    /\ Receive(LAMBDA m :
          /\ m.type = "Append"
          /\ \/ m.term > state[n].term
             \/ m.term = state[n].term /\ state[n].role = "Fenced"
          /\ state' = [state EXCEPT ![n] = AsFollower(AsFenced(@, m.term))])
    /\ UNCHANGED messages

(***************************************************************************)
(* What the durable offset can be when a replica crashes. A follower       *)
(* acknowledges only what is on its disk, so that is all of its log.       *)
(*                                                                         *)
(* A leader sends an entry while its own disk still syncs it. It has the   *)
(* no-op on disk before it sends anything, and counts itself for an entry  *)
(* only once it is on its disk. So it can lose entries, but only of its    *)
(* own term, after the no-op and after the quorum offset.                  *)
(***************************************************************************)
DurableOffsets(n) ==
    IF IsLeader(n)
    THEN {offset \in 1..Len(Log(n)) :
             Log(n)[offset].term = state[n].term /\ offset >= QuorumOffset(n)}
    ELSE {Len(Log(n))}

(***************************************************************************)
(* A replica that restarts is fenced in its term. Its quorum offset isn't  *)
(* on disk. A real one starts from its commit offset, as the database is   *)
(* what it still knows. That isn't a value here, so it starts from any     *)
(* offset up to the one that it had.                                       *)
(*                                                                         *)
(* Its lease stamp isn't on disk either. It may have sent an Ack just      *)
(* before the restart, so it takes the time of the restart.                *)
(*                                                                         *)
(* It may run another version now, a newer or an older one, so what it     *)
(* supports may change.                                                    *)
(*                                                                         *)
(* A leader may also stop without a crash, e.g. when it can't reach a      *)
(* majority. It is then as after a restart that lost nothing.              *)
(***************************************************************************)
Restart(n) ==
    /\ state[n] # NotMember
    /\ \E durable_offset \in DurableOffsets(n), quorum_offset \in 0..QuorumOffset(n),
          supported \in SUBSET Features :
          state' = [state EXCEPT ![n] =
                       [AsFenced(@, @.term) EXCEPT
                           !.storage.log = SubSeq(@, 1, durable_offset),
                           !.storage.quorum_offset = quorum_offset,
                           !.lease_stamp = Time,
                           !.supported = supported]]
    /\ UNCHANGED messages

\* What a replica does while it doesn't crash or stop to lead
ReplicaRuns(n) ==
    \/ HandleNewTerm(n)
    \/ HandleBecomeLeader(n)
    \/ HandleNewLeader(n)
    \/ HandleGetStatus(n)
    \/ HandleAppend(n)
    \/ /\ IsLeader(n)
       /\ \/ HandleWrite(n)
          \/ HandleAck(n)
          \/ \E offset \in 1..Len(Log(n)) :
                \/ SendEntry(n, offset)
                \/ AdvanceQuorumOffset(n, offset)
                \/ Answer(n, offset)

-----------------------------------------------------------------------------
(* How ctl chooses from the NewTermResponses, here for Election and for    *)
(* the models that play ctl                                                *)

\* The replicas that count for a majority. A model may have others beside them
Ensemble == Replicas

IsEnough(responses) == IsMajority({m.sender : m \in responses}, Ensemble)

\* No other has a better last entry: the term counts first, then the offset
IsFittest(candidate, responses) ==
    \A other \in responses :
        \/ candidate.last_entry.term > other.last_entry.term
        \/ /\ candidate.last_entry.term = other.last_entry.term
           /\ candidate.last_entry.offset >= other.last_entry.offset

-----------------------------------------------------------------------------
(* What must always hold *)

\* A term has no second leader after the first either: a leader may go on for as long as
\* it likes, so TLC would also find the two at the same time
OneLeaderPerTerm ==
    \A a, b \in Leaders : state[a].term = state[b].term => a = b

\* Each entry that a leader sent as one up to its quorum offset, with the term of that
\* leader. The channel keeps them, also when every replica has an older quorum offset
\* after a restart.
QuorumEntries ==
    {[term |-> m.term, entry |-> m.entry] :
        m \in {m \in messages : m.type = "Append" /\ m.entry.offset <= m.quorum_offset}}

\* A leader has all that any leader so far had up to its quorum offset. So no entry there
\* is lost or changed, whichever replica leads.
LeaderHasQuorumEntries ==
    \A n \in Leaders : \A q \in QuorumEntries :
        q.term <= state[n].term =>
            /\ q.entry.offset <= Len(Log(n))
            /\ Log(n)[q.entry.offset] = q.entry

\* All replicas that have the first entry of a term have the same features for it
FeaturesOfTermAgree ==
    LET entries == UNION {{Log(n)[i] : i \in 1..Len(Log(n))} : n \in Replicas}
    IN \A a, b \in {entry \in entries : entry.value = NoOp} :
          a.term = b.term => a.features = b.features

\* Once a feature is on up to a quorum offset, each later leader has it on
FeaturesStayOn ==
    \A n \in Leaders : \A q \in QuorumEntries :
        q.term <= state[n].term => q.entry.features \subseteq FeaturesOn(Log(n))

\* A replica supports what is on in the term of an entry when it takes the entry. Only a
\* restart, which fences, changes a log without taking one.
TakenIsSupported ==
    [][\A n \in Replicas :
         Log(n)' # Log(n) /\ state[n]'.role # "Fenced" =>
            FeaturesOn(Log(n)') \subseteq state[n]'.supported]_state

TermOnlyGrows == [][\A n \in Replicas : state[n]'.term >= state[n].term]_state

=============================================================================
