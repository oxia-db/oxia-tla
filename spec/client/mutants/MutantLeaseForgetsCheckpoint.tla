---- MODULE MutantLeaseForgetsCheckpoint ----
\* A replica that restarted tells that it never sent an Ack
EXTENDS MCLease
RestartAsNew(n) ==
    /\ \E durable_offset \in DurableOffsets(n), quorum_offset \in 0..QuorumOffset(n) :
          state' = [state EXCEPT ![n] =
                       [Fence(@, @.term) EXCEPT
                           !.storage.log = SubSeq(@, 1, durable_offset),
                           !.storage.quorum_offset = quorum_offset,
                           !.heartbeat_checkpoint = 0]]
    /\ UNCHANGED messages
====
