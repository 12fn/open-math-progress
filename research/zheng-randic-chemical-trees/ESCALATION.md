# Assessment

**DONE.** The exact limit differs from Zheng's prediction. The endpoint ambiguity is resolved and the finite-order comparison and limiting result have Lean proofs. I see no remaining mathematical step for item 1. The main external uncertainty is priority, as described in [PRIOR.md](PRIOR.md).

**Single best lead.** Keep the parent's degree in the recursion for the normalized excess. Near the transition, a fork with a degree-four parent can contribute $A>0$, and a four with the same parent can carry three such child contributions. The inequality $B+3A\le A$ is exactly sharp when $F=0$. This explains why the single-fork condition $A=0$ gives the wrong cutoff.

**Harder follow-up.** For each $n\ge10$, characterize all chemical trees other than the path tied at $x=\tilde\alpha(n)$ and give a formula for the endpoint in terms of $n$. A starting point is to keep the number of edges as an extra argument in (1) of [proof.md](proof.md) and optimize over partitions of that number among the children. The uniform bound in §3 discards this information. No proposed finite-order optimizer is assumed here.
