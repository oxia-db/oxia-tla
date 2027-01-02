---- MODULE MutantFeaturesForgetsLog ----
\* A new leader takes only what ctl sends, and forgets what is on by its log
EXTENDS MCFeatures
OnlySent(log, m) == m.features
====
