---- MODULE MutantLeaseFromQuestion ----
\* ctl counts from when it asked, and not from when the answer arrived
EXTENDS MCLease
\* It asks at once, and now starts at Wait
TimeOfQuestion == Wait
====
