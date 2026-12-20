# DONE

The requested seven-vertex question is settled for both shapes. I have high confidence in the result. The leading-divisor theorem has a Lean kernel proof, and an independent integer checker verifies the smaller reduced bases. Priority is a separate, less certain issue.

The single most useful lead for larger instances is the certificate in the lemma of [proof.md](proof.md). Seek weights with few extra normal cubics, then for each maximal clique find a supporting linear form that vanishes on its repeatable columns and keeps the outside enumeration small. The ratio of the bounded product's cost to the smallest positive cost controls the maximum length to check. The certificate test is sufficient, so a failed search alone would say nothing about impossibility.

The natural harder follow-up is Eriksson's Conjecture 2 for arbitrary full binary trees. A concrete first step is to treat all nine-vertex shapes. A uniform proof would need a way to construct or control the orders and compatible supports as trees grow. This run supplies no such induction.
