----------------------------- MODULE MCFollower -----------------------------
(***************************************************************************)
(* A follower on its own. The model plays its leader: every Append that    *)
(* the leader could send is in the channel from the start.                 *)
(***************************************************************************)
EXTENDS Follower

CONSTANT TheFollower   \* the follower, in term 2

vars == <<state, messages>>

\* A record, as TLC can't compare a string with the entries that a leader writes itself
Writes == [write: {"a", "b", "c", "x", "y", "z"}]

E(term, offset, value) ==
    [term |-> term, offset |-> offset, value |-> [write |-> value]]

LeaderLog == <<E(1, 1, "a"), E(2, 2, "b"), E(2, 3, "c")>>

\* The leader of term 1 wrote "x" and "y", but no majority had them
OldLeaderLog == <<E(1, 1, "a"), E(1, 2, "x"), E(1, 3, "y")>>

\* What a leader sends of its log, with any quorum offset that it had
Appends(term, log, quorum_offsets) ==
    {AppendMessage(term, log, offset, quorum_offset) :
        offset \in 1..Len(log), quorum_offset \in quorum_offsets}

\* The follower starts with a part of either log, and any quorum offset that it can have
Init ==
    /\ \E log \in {LeaderLog, OldLeaderLog} : \E length \in 0..Len(log) :
          \E quorum_offset \in 0..Min(length, Len(LeaderLog)) :
             /\ SubSeq(log, 1, quorum_offset) = SubSeq(LeaderLog, 1, quorum_offset)
             /\ state = [n \in Replicas |->
                            Follow([Fence(NotMember, 2) EXCEPT
                                       !.storage = [log           |-> SubSeq(log, 1, length),
                                                    quorum_offset |-> quorum_offset]])]
    /\ messages = Appends(2, LeaderLog, 0..3) \union Appends(1, OldLeaderLog, 0..1)

Next == HandleAppend(TheFollower)

Spec == Init /\ [][Next]_vars /\ WF_vars(Next)

-----------------------------------------------------------------------------

MessagesOK == messages \subseteq FollowerMessages

\* The log of the follower is the one of the leader up to the offset
IsLeadersUpTo(offset) ==
    /\ offset <= Len(Log(TheFollower))
    /\ SubSeq(Log(TheFollower), 1, offset) = SubSeq(LeaderLog, 1, offset)

\* The leader counts on every entry that the follower acknowledged
AcknowledgedIsHeld ==
    \A m \in messages : m.type = "Ack" => IsLeadersUpTo(m.offset)

QuorumEntriesAreTheLeaders == IsLeadersUpTo(QuorumOffset(TheFollower))

\* The follower gets the whole log of its leader, and its quorum offset, also when
\* it starts with entries that the leader doesn't have
CatchesUp ==
    <>[](/\ Log(TheFollower) = LeaderLog
         /\ QuorumOffset(TheFollower) = Len(LeaderLog))

=============================================================================
