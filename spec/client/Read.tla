-------------------------------- MODULE Read --------------------------------
(***************************************************************************)
(* Reads are linear, as the clients see them: a read returns all that was  *)
(* answered before it was sent, whether to a write or to another read. The *)
(* replicas do the work (LinearRead). This module only looks at what the   *)
(* clients send and get.                                                   *)
(*                                                                         *)
(* As in Write, "answered before it was sent" needs no clock: a read that  *)
(* must come after an operation is sent only after that one was answered.  *)
(*                                                                         *)
(* Not here: a read of one key. It returns a part of what is here.         *)
(*                                                                         *)
(* System model: as in Fenced. A client may stop at any time.              *)
(***************************************************************************)
EXTENDS LinearRead

CONSTANT AnsweredBefore  \* [read -> the writes and the reads that it is sent after]

Responses(operation) ==
    {m \in messages : \/ m.type = "WriteResponse" /\ m.value = operation
                      \/ m.type = "ReadResponse" /\ m.read = operation}

SendRead(read) ==
    /\ \A before \in AnsweredBefore[read] : Responses(before) # {}
    /\ Send(ReadMessage(read))
    /\ UNCHANGED <<state, now, heartbeat_checkpoint>>

-----------------------------------------------------------------------------
(* What must always hold *)

\* The log has the write at its offset, or starts with all that the read returned
Shows(log, response) ==
    IF response.type = "WriteResponse"
    THEN /\ response.offset <= Len(log)
         /\ log[response.offset].value = response.value
    ELSE /\ Len(response.log) <= Len(log)
         /\ SubSeq(log, 1, Len(response.log)) = response.log

\* An operation may be answered again, after the read was sent, and that answer may show
\* more. So one that the read shows is enough. An answer that comes first may also be the
\* only one, so TLC checks each of them.
ReadsShowWhatWasAnswered ==
    \A read \in DOMAIN AnsweredBefore : \A before \in AnsweredBefore[read] :
        \A later \in Responses(read) :
            \E earlier \in Responses(before) : Shows(later.log, earlier)

=============================================================================
