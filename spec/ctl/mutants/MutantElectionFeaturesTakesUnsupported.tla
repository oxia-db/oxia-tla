---- MODULE MutantElectionFeaturesTakesUnsupported ----
\* A replica takes an entry with a feature that it doesn't support
EXTENDS MCElectionFeatures
SupportsAll(n, features) == TRUE
====
