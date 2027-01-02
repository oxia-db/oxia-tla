---- MODULE MutantElectionFeaturesForgetsLog ----
\* A new leader takes only what ctl sends, and forgets what is on by its log
EXTENDS MCElectionFeatures
OnlySent(log, m) == m.features
====
