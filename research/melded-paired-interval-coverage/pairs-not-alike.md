# Pairs that are not alike

> **Checking status (23 December 2026): written by an AI referee and checked by further AI sessions, no human review.** The referee of the [main proof](proof.md) wrote this. The coordinating AI session read it once more. The AI agent that built this page read it line by line, found no gap, and tested it with a separate program. All of them are the same kind of AI (Claude).

Fay and Lumbard's model gives every pair the same probabilities. In practice some people change their answer more easily than others. This file shows how much of the guarantee survives. **It is an immediate corollary of Theorem 1 of Vlassis and Thomas ([arXiv:2607.08415](https://arxiv.org/abs/2607.08415)), used in the generality in which they state it.** Unlike [proof.md](proof.md), it cites their theorem and does not repeat its proof.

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

## The average is a different matter

If the pairs have different differences $`D_i`$, one may want to cover their average. That can fail at high levels. Take $`n=2`$ with $`S_1=1`$ and $`S_2=0`$ always. The average is $`\frac12`$, the outcome is always $`x=m=1`$, and $`U=G=(1-\alpha)^{1/2}`$. This is below $`\frac12`$ for $`\alpha>\frac34`$, so there the error is 1. We did not examine the average at usual levels such as 0.025.

## Checks by machine

The proof does not use them. Both programs work in exact rational arithmetic, at every level at once.

* `audit-opus/ref_gaffke.py` (the referee's): 4,512 random systems of pairs with different laws, $`n\le16`$, upper limit. No violation.
* `checks/not_alike.py` (the page builder's, with another formula for the p-value): 3,456 random systems, $`n\le12`$, both limits, and the example with the average. No violation. With the wrong beta law, `--altered`, it finds violations and rejects the statement.
