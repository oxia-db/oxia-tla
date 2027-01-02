---- MODULE MutantElectionOneAnswer ----
\* ctl picks from one answer
EXTENDS MCElection
NotNone(responses) == responses # {}
====
