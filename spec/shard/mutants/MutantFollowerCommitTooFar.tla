---- MODULE MutantFollowerCommitTooFar ----
\* It takes the commit offset of the leader for entries that it doesn't have
EXTENDS MCFollower
LeaderCommit(commit, m) == Max(commit, m.commit)
====
