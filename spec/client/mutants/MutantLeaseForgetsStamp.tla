---- MODULE MutantLeaseForgetsStamp ----
\* A replica that restarted tells that it never sent an Ack
EXTENDS MCLease
RestartAsNew(n) ==
    /\ \E durable_offset \in DurableOffsets(n), quorum_offset \in 0..QuorumOffset(n) :
          state' = [state EXCEPT ![n] =
                       [AsFenced(@, @.term) EXCEPT
                           !.storage.log = SubSeq(@, 1, durable_offset),
                           !.storage.quorum_offset = quorum_offset,
                           !.lease_stamp = 0]]
    /\ UNCHANGED messages
====
