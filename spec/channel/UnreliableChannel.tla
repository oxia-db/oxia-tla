------------------------- MODULE UnreliableChannel -------------------------
(***************************************************************************)
(* The channel between the replicas, ctl and the clients: the set of every *)
(* message ever sent. Nothing is removed from it.                          *)
(*                                                                         *)
(* No action loses a message, and nothing is lost at random. Nothing       *)
(* forces a receiver to take a message, and a replica only sees what it    *)
(* received. So TLC checks each case: a message that is taken now, later,  *)
(* twice or never. For a receiver:                                         *)
(*                                                                         *)
(*   delay      it takes the message much later, even in another term      *)
(*   any order  it takes a later message first                             *)
(*   copies     it takes the message again                                 *)
(*   loss       it never takes the message                                 *)
(*   partition  it takes no message of some replicas, for a while or ever  *)
(*                                                                         *)
(* What isn't covered is a message that nobody sent.                       *)
(*                                                                         *)
(* Safety holds without any fairness. Progress needs a fair receive (WF),  *)
(* which a model adds. It stands for a sender that repeats a message until *)
(* it is answered. With a fair receive, this is a fair channel, plus       *)
(* copies, in the terms of Raynal's "Fault-Tolerant Message-Passing        *)
(* Distributed Systems".                                                   *)
(***************************************************************************)

VARIABLE messages

Send(message) == messages' = messages \union {message}

\* A receiver may take any message, at any time, also twice. Nothing forces it
\* to: a message that is never taken is lost.
Receive(Handle(_)) == \E message \in messages : Handle(message)

=============================================================================
