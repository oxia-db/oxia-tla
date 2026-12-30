---- MODULE MutantUnreliableChannelOnce ----
\* Relies on a message to arrive once: it may arrive twice
EXTENDS MCUnreliableChannel
ReceivedOnce == \A m \in Numbers : received[m] <= 1
====
