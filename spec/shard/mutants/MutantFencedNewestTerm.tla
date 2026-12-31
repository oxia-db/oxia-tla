---- MODULE MutantFencedNewestTerm ----
\* ctl chooses the newest last term, whatever its offset
EXTENDS MCFencedThreeTerms
IsNewest(candidate, responses) ==
    \A other \in responses : candidate.last_entry.term >= other.last_entry.term
====
