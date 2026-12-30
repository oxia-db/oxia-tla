---- MODULE MutantUnreliableChannelInOrder ----
\* Relies on the order of the sender: message 2 may arrive first
EXTENDS MCUnreliableChannel
ReceivedInOrder == received[2] > 0 => received[1] > 0
====
