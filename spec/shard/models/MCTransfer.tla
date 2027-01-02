----------------------------- MODULE MCTransfer -----------------------------
(***************************************************************************)
(* A transfer that races an election by ctl, which may not know of it. All *)
(* follow the leader of ctl's first term at the start, and the leaders     *)
(* only have their no-ops:                                                 *)
(*                                                                         *)
(*   offset  1     2         3                                             *)
(*   r1      NoOp  Transfer        leads term 2, and handed over to r2     *)
(*   r2      NoOp  Transfer  NoOp  leads term 3                            *)
(*   r3      NoOp  NoOp            leads term 4, elected by answers        *)
(*                                 without the entry of r1                 *)
(*                                                                         *)
(* The steps are those of MCFencedThreeTerms, which has fewer states. Its  *)
(* argument holds with a transfer too:                                     *)
(*                                                                         *)
(*   - HandleTransfer and TakeOver need a role, a term and the end of a    *)
(*     log, and no step that only adds changes these. So that one still    *)
(*     comes at once.                                                      *)
(*   - To be fenced, or to restart without a loss, takes the chance to     *)
(*     hand over or to take over away, and gives nothing. So it can still  *)
(*     be left out.                                                        *)
(*   - One call is enough: r1 takes only one. Which other replica it names *)
(*     makes no difference, as they are alike.                             *)
(*                                                                         *)
(* Once ctl named its last leader, more steps only add (AddsAtTheEnd), as  *)
(* no log is asked for any more. For the same reason nobody restarts then. *)
(***************************************************************************)
EXTENDS MCFencedThreeTerms, Transfer

CONSTANT NextLeader  \* the old leader hands over to it

\* Replaces NextTerm of MCFenced
NextTermOfCtl == meta.term + Stride

StartLog == <<[term |-> Stride, offset |-> 1, value |-> NoOp]>>

ValuesIn(log) == Values \intersect {log[i].value : i \in 1..Len(log)}

\* The old leader has a log, maybe with writes, and the others follow it with its no-op
AllFollowWith(old_leader, log) ==
    /\ state = [n \in Replicas |->
           LET fenced == [Fence(NotMember, Stride) EXCEPT
                             !.storage = [log |-> StartLog, quorum_offset |-> 1]]
           IN IF n = old_leader
              THEN Lead([fenced EXCEPT !.storage.log = log], {Ensemble})
              ELSE Follow(fenced)]
    /\ messages = {TransferMessage(old_leader, Stride, NextLeader)}
                  \union {WriteMessage(value) : value \in ValuesIn(log)}
    /\ meta = [term |-> Stride, leader |-> old_leader]
    /\ StartTime

\* The log of the old leader once it has handed over
WithTransfer(log) ==
    Append(log, [term |-> Stride, offset |-> Len(log) + 1, value |-> TransferValue,
                 to |-> NextLeader, ensembles |-> {Ensemble}])

IsLastElectionOver == meta.term = LastTerm /\ IsElectionOver

\* A follower whose log ends with a transfer waits for a choice: its next entry takes the
\* chance to take over away, if it had one
AddsAtTheEnd(n) ==
    /\ UNCHANGED meta
    /\ IsLastElectionOver
    /\ \/ IsLeader(n) /\ \E offset \in 1..Len(Log(n)) : AdvanceQuorumOffset(n, offset)
       \/ /\ state[n].term = LastTerm
          /\ \/ HandleWrite(n)
             \/ ~EndsWithTransfer(Log(n)) /\ HandleAppend(n)
    /\ state' # state

\* It would only take a chance away: nobody is elected any more
RestartsAtTheEnd ==
    /\ IsLastElectionOver
    /\ \E n \in Replicas : state[n].role # "Fenced" /\ state[n]'.role = "Fenced"

Transfers ==
    /\ \E n \in Replicas : HandleTransfer(n) \/ TakeOver(n)
    /\ UNCHANGED meta

\* Replaces EagerNext, so that a model with a client has it too
EagerNextWithTransfer ==
    LET adding == {n \in Replicas : ENABLED Adds(n)}
        ending == {n \in Replicas : ENABLED AddsAtTheEnd(n)}
    IN /\ UNCHANGED <<now, heartbeat_checkpoint>>
       /\ IF adding # {} THEN \E n \in {CHOOSE n \in adding : TRUE} : Adds(n)
          ELSE IF ending # {} THEN \E n \in {CHOOSE n \in ending : TRUE} : AddsAtTheEnd(n)
          ELSE IF IsElectionOver /\ meta.term < LastTerm THEN StartElection
          ELSE IF ~IsElectionOver /\ IsEnough(NewTermResponses) THEN NameLeader
          ELSE \/ Transfers
               \/ (\E n \in Replicas : Chooses(n)) /\ ~RestartsAtTheEnd

TransferSpec ==
    /\ \E n \in Replicas \ {NextLeader} : AllFollowWith(n, StartLog)
    /\ [][EagerNextWithTransfer]_<<vars, now, heartbeat_checkpoint>>

AllMessagesOK ==
    messages \subseteq FollowerMessages \union LeaderMessages \union FencedMessages
                           \union TransferMessages

=============================================================================
