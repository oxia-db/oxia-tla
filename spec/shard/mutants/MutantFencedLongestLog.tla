---- MODULE MutantFencedLongestLog ----
\* ctl chooses the longest log, whatever its last term
EXTENDS MCFencedThreeTerms
IsLongest(candidate, responses) ==
    \A other \in responses : candidate.last_entry.offset >= other.last_entry.offset
====
