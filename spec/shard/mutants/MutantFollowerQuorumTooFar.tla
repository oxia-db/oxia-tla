---- MODULE MutantFollowerQuorumTooFar ----
\* It takes the quorum offset of the leader for entries that it doesn't have
EXTENDS MCFollower
LeaderQuorumOffset(quorum_offset, m) == Max(quorum_offset, m.quorum_offset)
====
