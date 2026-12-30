----------------------------- MODULE MCFollower -----------------------------
(***************************************************************************)
(* A follower on its own. The model plays its leader: every Append that    *)
(* the leader could send is in the channel from the start.                 *)
(***************************************************************************)
EXTENDS Follower

CONSTANT TheFollower   \* the follower, in term 2

vars == <<state, messages>>

E(term, value) == [term |-> term, value |-> value]

LeaderLog == <<E(1, "a"), E(2, "b"), E(2, "c")>>

\* The leader of term 1 wrote "x" and "y", but never committed them
OldLeaderLog == <<E(1, "a"), E(1, "x"), E(1, "y")>>

\* What a leader sends of its log, with any commit offset that it had
Appends(term, log, commits) ==
    {AppendMessage(term, log, i - 1, log[i], c) : i \in 1..Len(log), c \in commits}
    \union {AppendMessage(term, log, c, NoEntry, c) : c \in commits \ {0}}

\* The follower starts with a part of either log, and knows as committed any part
\* of it that can be
Init ==
    /\ \E log \in {LeaderLog, OldLeaderLog} : \E length \in 0..Len(log) :
          \E commit \in 0..Min(length, Len(LeaderLog)) :
             /\ SubSeq(log, 1, commit) = SubSeq(LeaderLog, 1, commit)
             /\ state = [n \in DataServers |->
                            Follow([Fence(NotMember, 2) EXCEPT
                                       !.storage = [log    |-> SubSeq(log, 1, length),
                                                    commit |-> commit]])]
    /\ messages = Appends(2, LeaderLog, 0..3) \union Appends(1, OldLeaderLog, 0..1)

Next == TakeAppend(TheFollower)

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

CommittedIsTheLeaders == IsLeadersUpTo(Commit(TheFollower))

\* The follower gets the whole log of its leader, and its commit offset, also when
\* it starts with entries that the leader doesn't have
CatchesUp ==
    <>[](/\ Log(TheFollower) = LeaderLog
         /\ Commit(TheFollower) = Len(LeaderLog))

=============================================================================
