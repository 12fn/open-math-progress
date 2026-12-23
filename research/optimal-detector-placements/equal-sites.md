# Perfect detection with as many sites as detectors

> **Checking status (23 December 2026): AI-generated, no human review.** This page was written by the AI referee and checked by one more AI session, which read every step and tested the statement with [its own program](checks/check_equal_sites.py). It is not in Lean.

[Theorem 7.1](proof.md) says that under perfect detection ($`P_D=1`$) the optimal placements are ordered when there are more sites than detectors, $`N>M`$. This page adds the case $`N=M`$. A later page treats every $`N\ge2`$ by one argument (Corollary 3 of [discounts-and-large-numbers.md](discounts-and-large-numbers.md)); it gives the order for $`N=M`$ again, but not the comparison with $`N>M`$ below. As there, the problem is a known one (Weber 1985), and we do not claim that the ordering is new. Notation and numbered formulas are those of [proof.md](proof.md).

**Proposition 1.** Let $`P_D=1`$, $`N=M\ge2`$ and $`0<f_1<f_2<1`$. Then every optimal placement at $`P_F=f_2`$ majorizes every optimal placement at $`P_F=f_1`$. More precisely, at each $`f=P_F`$:

* if $`1^M`$ is optimal for $`N>M`$, then $`(2,1^{M-2})`$ is the only optimal placement for $`N=M`$;
* otherwise the optimal placements for $`N=M`$ and for $`N>M`$ are the same.

*Why the case is different.* With $`N=M`$, one detector on every site leaves no empty site. If no detector fires, the source cannot be anywhere, so no reading speaks for an empty site any more, and the value of $`1^M`$ drops. All other placements keep an empty site and are not affected.

*Proof.* Put $`q=1-f`$. Let $`B_r`$ be the best value with $`r`$ detectors, as in (7.1).

1. *$`1^M`$ is never optimal for $`N=M`$.* Its value is $`(1-q^M)/f`$, and that of $`(2,1^{M-2})`$ is $`1+(1-f^2)(1-q^{M-1})/f`$. Since $`1-f^2=q(1+f)`$, the second minus the first is $`q(1-q^{M-1})>0`$.

2. *All other placements have the same value for $`N=M`$ and $`N>M`$*, by (1.1). So if $`1^M`$ is not optimal for $`N>M`$, the optimal placements coincide.

3. *Let $`1^M`$ be optimal for $`N>M`$.* Tails of optimal sequences are optimal, so $`B_r=(1-q^{r+1})/f`$ for $`r\le M-1`$. A non-uniform placement has first part $`c\ge2`$, so its value is at most $`1+(1-f^c)B_{M-c}`$. Put
   ```math
   H(c)=\log(1-f^c)+\log(1-q^{M-c+1}),\qquad 1\le c\le M .
   ```
   Both terms are strictly concave in $`c`$. As $`1^M`$ is optimal, $`H(1)\ge H(2)`$. So $`H`$ is strictly decreasing for $`c\ge2`$, and the only possible best first part is $`c=2`$.

4. *The rest must be $`1^{M-2}`$.* By step 3, $`1^{M-2}`$ is optimal for $`M-2`$ detectors. Suppose a non-uniform $`w`$ were optimal for them too. Then $`(1,1,w)`$ would have the same value as $`1^M`$ for $`N>M`$, so it would be an optimal sequence. But it is not nonincreasing, which contradicts 7.1.

5. *Order.* The only partition that $`1^M`$ majorizes is $`1^M`$ itself. So if $`1^M`$ is optimal for $`N>M`$ at $`f_2`$, then by Theorem 7.1 it is the only optimum at $`f_1`$. Three cases remain.
   * $`1^M`$ is optimal for $`N>M`$ at both: the optimum for $`N=M`$ is $`(2,1^{M-2})`$ at both.
   * It is optimal at $`f_1`$ only: every non-uniform partition majorizes $`(2,1^{M-2})`$.
   * It is optimal at neither: Theorem 7.1 applies directly. ∎

At $`f=0`$ the placements $`1^M`$ and $`(2,1^{M-2})`$ tie for $`N=M`$. They are the two lowest partitions, so the order still holds there.

**Tests.** `python3 checks/check_equal_sites.py` compares the closed formulas with the definition of the model (396 exact cases, $`M\le8`$), and tests the proposition over all placements for $`M\le16`$ at 93 values of $`P_F`$, ties included. With `--plant`, four altered statements are rejected.
