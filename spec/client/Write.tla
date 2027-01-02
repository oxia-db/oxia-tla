------------------------------- MODULE Write -------------------------------
(***************************************************************************)
(* Writes are linear, as the clients see them: each one takes effect once, *)
(* at its offset, and one that was answered before another one was sent    *)
(* comes before it (linearizable, in Raynal's terms). The replicas do the  *)
(* work (LinearWrite). This module only looks at what the clients send     *)
(* and get.                                                                *)
(*                                                                         *)
(* A client without an answer can't know whether the write is in the log,  *)
(* so it sends the same Write again, to any replica. That needs no step    *)
(* here: any leader can take a message of the channel, at any time, again. *)
(*                                                                         *)
(* "Answered before another one was sent" needs no clock: here the next    *)
(* write is sent only after the one before was answered. The replicas      *)
(* don't know the clients, so this stands for the writes of any clients.   *)
(*                                                                         *)
(* A conditional write, e.g. "put a=2 if its version is 1", needs no spec  *)
(* of its own. All replicas get the same writes in the same order.         *)
(* Each replica checks the condition when it applies the write, in that    *)
(* order, so all come to the same result. A write that was sent again gets *)
(* the result of the first one.                                            *)
(*                                                                         *)
(* Not here: reads and batches.                                            *)
(*                                                                         *)
(* System model: as in Fenced. A client may stop at any time.              *)
(***************************************************************************)
EXTENDS LinearWrite

CONSTANT Writes  \* the values, in the order in which they are sent

ASSUME
    /\ Writes \in Seq(Values)
    /\ \A i, j \in DOMAIN Writes : Writes[i] = Writes[j] => i = j

\* The offsets in the WriteResponses to a write. Empty until it is answered
ResponseOffsets(i) ==
    {m.offset : m \in {m \in messages : m.type = "WriteResponse" /\ m.value = Writes[i]}}

SendWrite(i) ==
    /\ \A before \in 1..(i - 1) : ResponseOffsets(before) # {}
    /\ Send(WriteMessage(Writes[i]))
    /\ UNCHANGED state

-----------------------------------------------------------------------------
(* What must always hold *)

\* Every answer to a write names the same offset, whichever leader gives it
OneOffsetPerWrite ==
    \A i \in DOMAIN Writes : \A a, b \in ResponseOffsets(i) : a = b

\* A write that was answered before another one was sent has the lower offset
WritesInOrder ==
    \A i, j \in DOMAIN Writes :
        i < j => \A a \in ResponseOffsets(i), b \in ResponseOffsets(j) : a < b

=============================================================================
