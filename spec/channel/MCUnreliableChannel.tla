------------------------ MODULE MCUnreliableChannel ------------------------
(***************************************************************************)
(* A sender sends message 1, then message 2, and a receiver counts them.   *)
(* The mutants each rely on something that the channel doesn't give.       *)
(***************************************************************************)
EXTENDS UnreliableChannel, Integers

VARIABLE received   \* how often each message was received; 2 is twice or more

vars == <<messages, received>>

Numbers == 1..2

Init ==
    /\ messages = {}
    /\ received = [m \in Numbers |-> 0]

SendNext(m) ==
    /\ messages = 1..(m - 1)
    /\ Send(m)
    /\ UNCHANGED received

\* One action for each message, so that the receive of each can be fair
HandleNumber(m) ==
    /\ Receive(LAMBDA message : message = m)
    /\ received' = [received EXCEPT ![m] = IF @ = 2 THEN 2 ELSE @ + 1]
    /\ UNCHANGED messages

Next == \E m \in Numbers : SendNext(m) \/ HandleNumber(m)

UnfairSpec == Init /\ [][Next]_vars
Spec == UnfairSpec /\ \A m \in Numbers : WF_vars(HandleNumber(m))

OnlySentIsReceived == \A m \in Numbers : received[m] > 0 => m \in messages

SentIsReceived == \A m \in Numbers : (m \in messages) ~> (received[m] > 0)

=============================================================================
