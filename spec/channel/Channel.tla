------------------------------ MODULE Channel ------------------------------
(***************************************************************************)
(* The channel between the servers, the coordinator and the clients. It    *)
(* is unreliable.                                                          *)
(*                                                                         *)
(* It is the set of every message ever sent, and nothing is removed from   *)
(* it. A receiver takes any message of the set, at any time:               *)
(*                                                                         *)
(*   delay      it takes the message much later, even in another term      *)
(*   any order  it takes a later message first                             *)
(*   copies     it takes the message again                                 *)
(*   loss       it never takes the message                                 *)
(*   partition  it takes no message of some servers, for a while or ever   *)
(*                                                                         *)
(* So a lost message needs no action of its own: it is one that is never   *)
(* taken. TLC checks that case with all the others, since no receiver ever *)
(* has to act. What isn't covered is a message that nobody sent.           *)
(*                                                                         *)
(* Progress needs more: a receiver must act in the end. A model says so    *)
(* with a fair receive (WF). It stands for a sender that repeats a message *)
(* until it is answered, over a channel that doesn't lose every copy.      *)
(***************************************************************************)

VARIABLE messages

Send(message) == messages' = messages \union {message}

=============================================================================
