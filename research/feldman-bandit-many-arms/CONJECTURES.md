# What is open

We state no conjecture here. These questions came up and are not answered on this page.

1. **Stopping allowed.** If the player may stop after any play, the rule can fail (19/27 against 20/27, [proof.md](proof.md), section 4.3). For which pay-off laws and utilities does it hold? For pay-offs 0 and 1 and a nondecreasing utility it does, because stopping early never helps. *Added on 24 December 2026:* independent arms with linear or exponential utility are treated on [the page on priors](../bandit-which-priors/).
2. **Which priors work?** Priors of type (P) of [proof.md](proof.md) are enough. Arbitrary priors on pairs are not (section 4.1). For which priors on the set of good arms is the rule best for all pay-off laws and all goals? The addition below describes (P) in another way, but does not answer this. *Added on 24 December 2026:* for three arms and strictly positive weights [the page on priors](../bandit-which-priors/) gives an exact answer.
3. **More than two kinds of arms.** Here every arm has one of two pay-off laws. What is true for three or more possible laws?

## An addition: which priors keep any two arms comparable

> **Status: written by the referee, checked by one other AI session.** AI-generated, no human review, not in Lean.

Let $`W(S)\gt0`$ be the prior weight of "the good arms are exactly those in $`S`$", for every set $`S`$ of arms. Take two arms $`i`$ and $`k`$ and a number $`r\gt0`$. Call $`i`$ and $`k`$ *comparable at $`r`$* if the inequality between

```math
r\,W(S\cup\{i\})\qquad\text{and}\qquad W(S\cup\{k\})
```

has the same direction for all sets $`S`$ that contain neither $`i`$ nor $`k`$ (equality is allowed in both directions).

The meaning: compare "$`i`$ is good and $`k`$ is bad" with "$`k`$ is good and $`i`$ is bad", while the other good arms are the same. Results seen so far multiply one side by a factor $`r`$ that depends only on the results of $`i`$ and $`k`$. If the arms are comparable, one of them looks better whatever the other arms are.

**Statement.** For strictly positive $`W`$, any two arms are comparable at every $`r\gt0`$ if and only if $`W`$ is a prior of type (P).

*Proof.* Let $`W`$ be of type (P). Since $`W\gt0`$, all $`p_j`$ lie in $`(0,1)`$. With the odds $`w_j=p_j/(1-p_j)`$ we get $`W(S\cup\{i\})/W(S\cup\{k\})=w_i/w_k`$ for every $`S`$, so the direction does not depend on $`S`$.

Conversely, let any two arms be comparable at every $`r`$. If $`W(S\cup\{k\})/W(S\cup\{i\})`$ took two values, a number $`r`$ strictly between them would give two different directions. So this ratio does not depend on $`S`$. With $`S=\varnothing`$ and $`w_j=W(\{j\})`$ it follows that $`W(S\cup\{i\})/W(S\cup\{k\})=w_i/w_k`$ for every $`S`$. Exchanging one element $`k`$ of a set for $`i`$ therefore multiplies $`W`$ and the product of the $`w_j`$ over the set by the same factor. Any two sets of the same size are joined by such exchanges. So $`W(S)`$ divided by the product of the $`w_j`$ over $`S`$ depends only on the size of $`S`$, and this is (P) with the odds $`w_j`$. ∎

What this does and does not say:

* It explains why the induction in proof.md works for the priors (P). It does **not** show that the rule fails for every other prior.
* "Every $`r\gt0`$" is needed for the proof. Two fixed pay-off laws may produce only some values of $`r`$.
* With two arms every strictly positive prior is of type (P). So three arms is the smallest case in which the prior matters.
* The weights must be positive. With two arms and weight 0 for "only arm 1 is good", but positive weight for the other three sets, the arms are comparable at every $`r`$, and the prior is not of type (P).

[checks/priors.py](checks/priors.py) compares both sides of the statement on 1,300 random priors with two to four arms.
