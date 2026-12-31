---- MODULE MutantFencedReusesName ----
\* A replica that lost its disk comes back under the same name, with an empty log
EXTENDS MCFencedLostDisk
ComeBackEmpty(n) ==
    /\ state' = [state EXCEPT ![n] = NotMember]
    /\ UNCHANGED <<messages, record>>
====
