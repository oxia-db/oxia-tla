------------------------------ MODULE Election ------------------------------
(***************************************************************************)
(* How ctl elects the leader of one shard.                                 *)
(*                                                                         *)
(*   ctl                   meta              replicas                      *)
(*     |------ term 8 ------>|                  |                          *)
(*     |------------- NewTerm(8) -------------->| are fenced (Fence)       *)
(*     |<---------- NewTermResponse ------------|                          *)
(*     | has a majority, has waited,            |                          *)
(*     | and picks the best last entry          |                          *)
(*     |----------- BecomeLeader(8) ----------->| one of them leads        *)
(*     |<-------- BecomeLeaderResponse ---------|                          *)
(*     |-- r1 leads term 8 ->|                  |                          *)
(*                                                                         *)
(* There may be two ctls at the same time, e.g. while one takes over from  *)
(* the other. They share only meta, where the term and its leader are      *)
(* stored, and the channel. Each write to meta is refused if meta has      *)
(* another term by then.                                                   *)
(*                                                                         *)
(* A TERM BELONGS TO THE CTL THAT WROTE IT TO META, and only that one      *)
(* picks its leader. Say two ctls read term 7, and both want term 8. The   *)
(* first write is taken, and the second one is refused, as meta doesn't    *)
(* have 7 any more. The replicas hear of a term only after it is in meta.  *)
(*                                                                         *)
(* A CTL THAT RESTARTS DOESN'T GO ON WITH AN ELECTION. It can't know       *)
(* whether it sent a BecomeLeader before. If it picked again in the same   *)
(* term, two replicas could lead it. So it leaves that term as it is, and  *)
(* takes the next one.                                                     *)
(*                                                                         *)
(* A SLOW CTL DOES NO HARM. Say it sends BecomeLeader(8) to r1, while meta *)
(* has term 9 already. r1 may lead term 8. But the leader of term 9 is     *)
(* picked only once a majority is fenced in term 9, and they send r1 no    *)
(* Ack any more. r1 answers that it leads term 8, and the ctl can't write  *)
(* that to meta, as meta has term 9.                                       *)
(*                                                                         *)
(* CTL MAY START A NEW TERM AT ANY TIME, as it can't know whether a leader *)
(* is lost or only slow. So GetStatus isn't needed for safety. It is for   *)
(* progress: without it, a ctl doesn't know whether the shard has a        *)
(* leader. It would wait for one that is gone, or replace one that is      *)
(* well. Two cases:                                                        *)
(*                                                                         *)
(*   - The ctl stopped before it wrote the leader to meta. The replica     *)
(*     tells that it leads, and the next ctl keeps it.                     *)
(*   - The leader restarted, and fast. It is healthy again, but fenced,    *)
(*     and nobody leads. ctl finds that out, and starts a new term.        *)
(*                                                                         *)
(* ctl doesn't call the replicas that didn't answer in time. The leader    *)
(* got the whole ensemble, and sends its Appends to all of it: a late      *)
(* replica joins with one of these (HandleNewLeader).                      *)
(*                                                                         *)
(* AN ELECTION TURNS FEATURES ON. ctl sends with BecomeLeader the ones to  *)
(* add, and only those that each replica of the ensemble confirmed in this *)
(* fence. If one didn't answer, it adds none, and the election goes on. To *)
(* turn a feature on while the shard is healthy, ctl starts a new term.    *)
(*                                                                         *)
(* META KNOWS WHAT IS ON FROM THE LEADER, which tells it in its status, up *)
(* to its quorum offset. What ctl sent may not be on yet, also when the    *)
(* replica answers that it leads: as long as no majority has its no-op, it *)
(* may be lost, and the features with it. Clients will rely on meta, so    *)
(* what is there has to stay on.                                           *)
(*                                                                         *)
(* If a feature is on, and a majority goes back to an older version, the   *)
(* shard waits until they are upgraded again.                              *)
(*                                                                         *)
(* Not here: how ctl finds out that a leader may be lost, which features   *)
(* it wants, a change of the ensemble, and more than one shard.            *)
(*                                                                         *)
(* System model: as in LinearRead. Any ctl may stop at any time, and come  *)
(* back. meta is a store that is never lost, e.g. a ConfigMap of           *)
(* Kubernetes. Progress needs one ctl and a majority of the ensemble that  *)
(* keep running, and an end to new terms: two ctls could stop each other's *)
(* elections forever.                                                      *)
(***************************************************************************)
EXTENDS LinearRead

CONSTANTS
    Ctls,
    NoLeader

VARIABLES
    meta,   \* what is stored: the term, its leader once one is known, and the features
            \* that ctl knows to be on
    ctl     \* [Ctls -> what it has in memory]

(***************************************************************************)
(* What a ctl has in memory. The term is the last one that it read from    *)
(* meta, or wrote to it. A ctl in an election has one more value: each     *)
(* NewTermResponse, and when it arrived, on its own clock.                 *)
(*                                                                         *)
(*   Idle      it runs no election                                         *)
(*   Electing  it wrote the term to meta, and has picked no leader yet     *)
(*   Picked    it picked the leader, which hasn't answered yet             *)
(***************************************************************************)
Idle(term) == [phase |-> "Idle", term |-> term]

Electing(term) == [phase |-> "Electing", term |-> term, arrived |-> [m \in {} |-> 0]]

Picked(term) == [phase |-> "Picked", term |-> term]

-----------------------------------------------------------------------------

(***************************************************************************)
(* ctl takes the next term, e.g. as GetStatus shows that nobody leads the  *)
(* term in meta, or as nobody answers.                                     *)
(*                                                                         *)
(* If the write is refused, the ctl starts from meta again, which is the   *)
(* same as a restart (RestartCtl). So does one that gets no answer to its  *)
(* write: it can't know whether the term in meta is its own.               *)
(*                                                                         *)
(* The features in meta stay: what is on stays on in the next term.        *)
(***************************************************************************)
NewTerm(c) ==
    /\ meta.term = ctl[c].term
    /\ meta' = [meta EXCEPT !.term = @ + 1, !.leader = NoLeader]
    /\ ctl' = [ctl EXCEPT ![c] = Electing(meta.term + 1)]
    /\ UNCHANGED <<state, messages, now>>

\* Only an election has this step, so the term is in meta. A real ctl calls a replica again
\* until a majority has answered. Here the replica takes the same message again
Fence(c) ==
    /\ ctl[c].phase = "Electing"
    /\ messages' = messages \union {NewTermMessage(n, ctl[c].term) : n \in Ensemble}
    /\ UNCHANGED <<meta, ctl, state, now>>

\* One answer of each replica is enough. It is fenced from then on, so its last entry stays,
\* and it sends no Ack to an earlier leader
HandleNewTermResponse(c) ==
    /\ ctl[c].phase = "Electing"
    /\ Receive(LAMBDA m :
          /\ m.type = "NewTermResponse"
          /\ m.term = ctl[c].term
          /\ m.sender \in Ensemble
          /\ \A other \in DOMAIN ctl[c].arrived : other.sender # m.sender
          /\ ctl' = [ctl EXCEPT ![c].arrived =
                        [answer \in DOMAIN @ \union {m} |->
                            IF answer = m THEN now ELSE @[answer]]])
    /\ UNCHANGED <<meta, state, messages, now>>

\* Each replica of the ensemble said in this fence that it supports the feature
IsConfirmed(feature, responses) ==
    \A n \in Ensemble : \E m \in responses : m.sender = n /\ feature \in m.supported

(***************************************************************************)
(* One leader for a term: the ctl isn't Electing any more.                 *)
(*                                                                         *)
(* A replica that doesn't support what is on by its log couldn't lead, or  *)
(* take the entries of a leader with the same features. Its answer doesn't *)
(* count, as if it never came.                                             *)
(*                                                                         *)
(* ctl adds any of the confirmed features. Which ones it wants is only a   *)
(* calculation. It may forget one that is on, e.g. after a restart: the    *)
(* leader keeps what is on by its log (TermFeatures).                      *)
(***************************************************************************)
PickLeader(c) ==
    /\ ctl[c].phase = "Electing"
    /\ LET responses == {m \in DOMAIN ctl[c].arrived : m.features \subseteq m.supported}
           confirmed == {feature \in Features : IsConfirmed(feature, responses)}
       IN /\ IsEnough(responses)
          /\ HasWaited(responses, ctl[c].arrived)
          /\ \E candidate \in responses, features \in SUBSET confirmed :
                /\ IsFittest(candidate, responses)
                /\ Send(BecomeLeaderMessage(candidate.sender, ctl[c].term, Ensemble, features))
    /\ ctl' = [ctl EXCEPT ![c] = Picked(ctl[c].term)]
    /\ UNCHANGED <<meta, state, now>>

\* The sender of the message leads the term of the message. ctl writes that to meta, only
\* if meta has that term. If it is refused, a newer term is there, and ctl starts from meta.
\* It only adds to the features, as the message may be an old one that tells less
KeepLeader(c, m, features) ==
    /\ meta.term = m.term
    /\ meta' = [meta EXCEPT !.leader = m.sender, !.features = @ \union features]
    /\ ctl' = [ctl EXCEPT ![c] = Idle(m.term)]

\* A ctl that stops before this step is as one that never got the answer. The answer says
\* nothing about the features
HandleBecomeLeaderResponse(c) ==
    /\ ctl[c].phase = "Picked"
    /\ Receive(LAMBDA m :
          /\ m.type = "BecomeLeaderResponse"
          /\ m.term = ctl[c].term
          /\ KeepLeader(c, m, {}))
    /\ UNCHANGED <<state, messages, now>>

\* At any time. The replicas tell their term, their role and the features that are on
GetStatus(c) ==
    /\ messages' = messages \union {GetStatusMessage(n) : n \in Ensemble}
    /\ UNCHANGED <<meta, ctl, state, now>>

\* The answer may be old, and the replica doesn't lead any more. It did lead that term, and
\* ctl may ask again. If nobody leads, the next step is NewTerm, which needs no answer.
\* Here a ctl may also take the answer to another ctl. A real one can't
HandleGetStatusResponse(c) ==
    /\ Receive(LAMBDA m :
          /\ m.type = "GetStatusResponse"
          /\ m.role = "Leader"
          /\ KeepLeader(c, m, m.features))
    /\ UNCHANGED <<state, messages, now>>

\* It knows only what is in meta
RestartCtl(c) ==
    /\ ctl' = [ctl EXCEPT ![c] = Idle(meta.term)]
    /\ UNCHANGED <<meta, state, messages, now>>

-----------------------------------------------------------------------------
(* What must always hold, with all that Fenced has                         *)

CtlOK ==
    /\ meta \in [term: Nat, leader: Replicas \union {NoLeader}, features: SUBSET Features]
    /\ \A c \in Ctls :
          \/ ctl[c] \in [phase: {"Idle", "Picked"}, term: Nat]
          \/ /\ ctl[c].phase = "Electing"
             /\ DOMAIN ctl[c].arrived \subseteq FencedMessages
             /\ \A m \in DOMAIN ctl[c].arrived : ctl[c].arrived[m] \in Nat

MetaTermOnlyGrows == [][meta'.term >= meta.term]_meta

\* Each term of a replica was in meta before: meta has had every term up to its present one
TermsAreFromMeta == \A n \in Replicas : state[n].term <= meta.term

\* The leader in meta did lead the term in meta: a replica sends this answer only then
LeaderInMetaLed ==
    meta.leader # NoLeader =>
        BecomeLeaderResponseMessage(meta.leader, meta.term) \in messages

\* Clients may rely on the features in meta: each leader since then has them on
FeaturesInMetaStayOn ==
    \A n \in Leaders :
        state[n].term >= meta.term => meta.features \subseteq FeaturesOn(Log(n))

FeaturesInMetaOnlyGrow == [][meta.features \subseteq meta'.features]_meta

\* When ctl sends a feature, each replica of the ensemble has said in this fence that it
\* supports it. Safety doesn't need this, as a replica checks for itself. But one that
\* doesn't support the feature could follow no more
SentIsConfirmed ==
    [][\A m \in messages' \ messages : m.type = "BecomeLeader" =>
          \A n \in Ensemble, feature \in m.features :
              \E answer \in messages :
                  /\ answer.type = "NewTermResponse"
                  /\ answer.term = m.term
                  /\ answer.sender = n
                  /\ feature \in answer.supported]_messages

\* So no read misses what a newer leader has answered
OneLease ==
    \A a, b \in Leaders : HasLease(a) /\ HasLease(b) => a = b

=============================================================================
