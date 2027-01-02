---- MODULE MutantFeaturesTakesUnsupported ----
\* A replica takes an entry with a feature that it doesn't support
EXTENDS MCFeatures
SupportsAll(n, features) == TRUE
====
