# Pairs that are not alike

> **Checking status (23 December 2026): written by an AI referee and checked by further AI sessions, no human review.** The referee of the [main proof](proof.md) wrote this. The coordinating AI session read it once more. The AI agent that built this page read it line by line, found no gap, and tested it with a separate program. A second AI referee, on another machine, then checked the statement, showed that the average fails at every level, and wrote the remark after the proof. The coordinating session checked those two additions. All of them are the same kind of AI (Claude).

Fay and Lumbard's model gives every pair the same probabilities. In practice some people change their answer more easily than others. This file shows how much of the guarantee survives. **It is an immediate corollary of Theorem 1 of Vlassis and Thomas ([arXiv:2607.08415](https://arxiv.org/abs/2607.08415)), used in the generality in which they state it.** The proof below cites their theorem. The remark after it shows that sections 3 and 4 of [proof.md](proof.md) are already enough.

Notation is that of [proof.md](proof.md): $`U`$ and $`L`$ are the published one-sided limits at level $`\alpha`$, and $`G`$ is the upper limit that never switches.

**Statement.** Let $`S_1,\ldots,S_n`$ be independent with values in $`\{-1,0,1\}`$, possibly with different laws, and let $`D_i=E S_i`$. Then for every $`\alpha\in(0,1)`$

```math
P(U<\min_iD_i)\le\alpha,\qquad P(G<\min_iD_i)\le\alpha,\qquad P(L>\max_iD_i)\le\alpha .
```

In particular, **if all pairs share the same difference $`\Delta`$, the published interval keeps its coverage even when the chance of a differing pair varies from pair to pair.**

*Proof.* Let $`D=\min_iD_i`$. If $`D=1`$, every $`S_i`$ is 1 and $`U=G=1`$. If $`D=-1`$, the event is empty. Otherwise $`U<D`$ or $`G<D`$ implies $`K_D(S)\le\alpha`$ by [Lemma 2](proof.md#2-reduction-to-one-probability), which is a statement about each outcome and uses no probability model. Put $`X_i=(1-S_i)/(1-D)\ge0`$. Then $`E X_i=(1-D_i)/(1-D)\le1`$, and $`K_D(S)`$ is Gaffke's p-value of $`X_1,\ldots,X_n`$: dividing (1) by $`1-D`$ gives

```math
K_D(S)=P\Bigl\{\sum_i(X_i-1)E_i\le E_0\Bigr\}.
```

Theorem 1 of Vlassis and Thomas says that for independent nonnegative $`X_i`$ with $`E X_i\le1`$ this p-value is at most $`\alpha`$ with probability at most $`\alpha`$. The variables need not have the same law. The lower limit follows by reflection, as in [section 5](proof.md#5-the-lower-limit-and-the-two-sided-interval). ∎

**Remark (without citing the theorem).** Let $`-1<D<1`$. Replace each $`S_i`$ by $`-1`$ with probability $`(D_i-D)/(1+D_i)`$, independently, and keep it otherwise. The new signs $`S'_i\le S_i`$ are independent with mean exactly $`D`$. By (1), $`K_D`$ does not decrease when a sign increases, so $`K_D(S')\le K_D(S)`$, and it is enough to bound $`P(K_D(S')\le\alpha)`$. If $`D\ne0`$, Lemma 3 splits the law of each $`S'_i`$ into types A and B with weights that may depend on $`i`$. Section 4 fixes the types first, so it applies unchanged. If $`D=0`$, then given which $`S'_i`$ are not zero, their signs are independent and fair, and the case $`\Delta=0`$ of [proof.md](proof.md) applies.

## The average is a different matter

If the pairs have different differences $`D_i`$, one may want to cover their average. **The one-sided guarantee for the average fails at every level $`\alpha\in(0,1)`$ and every $`n\ge2`$.** Let $`S_1=\cdots=S_{n-1}=1`$ always, and let $`S_n`$ be 0 with probability $`\varepsilon`$ and 1 otherwise. The average is $`1-\varepsilon/n`$. With probability $`\varepsilon`$ the outcome is $`x=m=n-1`$, where $`U=G=(1-\alpha)^{1/n}`$. Since $`(1-\alpha/n)^n>1-\alpha`$, the average still lies above this limit for $`\varepsilon`$ slightly larger than $`\alpha`$, and then the error is $`\varepsilon>\alpha`$. For $`n=2`$ and $`\alpha=0.025`$, $`\varepsilon=0.0251`$ works: the average is 0.98745 and the limit is 0.98742. In this family the excess is small: the error stays below $`-\ln(1-\alpha)`$, which is 0.0253 at $`\alpha=0.025`$. At high levels the failure can be complete. For $`n=2`$ with $`S_1=1`$ and $`S_2=0`$ always, the average is $`\frac12`$ and the limit is $`(1-\alpha)^{1/2}`$, so the error is 1 for $`\alpha>\frac34`$. These examples break the one-sided statement only. We do not know whether the two-sided interval covers the average.

## Checks by machine

The proof does not use them. Both programs work in exact rational arithmetic, at every level at once.

* `audit-opus/ref_gaffke.py` (the referee's): 4,512 random systems of pairs with different laws, $`n\le16`$, upper limit. No violation.
* `checks/not_alike.py` (the page builder's, with another formula for the p-value): 3,456 random systems, $`n\le12`$, both limits, and the example with the average. No violation. With the wrong beta law, `--altered`, it finds violations and rejects the statement.
