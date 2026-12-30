---- MODULE MutantChannelOnce ----
\* Relies on a message to arrive once: it may arrive twice
EXTENDS MCChannel
ReceivedOnce == \A m \in Numbers : received[m] <= 1
====
