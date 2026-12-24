# The smooth birth formula

> **Status: written by an AI referee, checked by one more AI session. No human review.** The second session derived every step again and tested the statement with a program of its own ([checks/smooth_check.py](checks/smooth_check.py)).

In the model, births jump at the length at maturity: no births below it, births proportional to weight above it. For its numerics the [source paper](https://doi.org/10.1371/journal.pone.0333087) replaces the jump by a smooth formula. In the units of [proof.md](proof.md) the birth contribution becomes $`rf\,\theta(x)\,x^3`$ with

```math
\theta(x)=\frac{1+\frac12e^{-\kappa(x-m)}}{1+e^{-\kappa(x-m)}} .
```

The paper uses a steepness of 10 per centimetre, which is $`\kappa=1000`$ for a largest length of 100 cm. Note that $`\theta`$ rises from about $`\frac12`$ to 1, so in this formula immature fish have about half the births per weight.

**Proposition.** Let $`\kappa>0`$. Fix a food level at which more than one rule is possible.

* With no age limit, or a finite age limit and births $`=n(0)`$: every best rule has rate zero or full and at most three switches. Three occur only as leave, fish, leave, fish.
* With a finite age limit and the balance of the paper, births $`=n(0)-n(A)`$: at most four switches, and at most three if $`pB\le x(A)^3`$.

*Proof.* As in [Lemma 2](proof.md#1-the-model), $`W'=-Sx^2G`$, now with

```math
G(x)=\psi(x)-c,\qquad \psi(x)=x\,(1+3k-p\,\theta(x)),\qquad c=3kf-q .
```

*Shape of $`\psi`$.* Put $`L=1/(1+e^{-\kappa(x-m)})`$. Then $`\theta=\frac12(1+L)`$ and $`L'=\kappa L(1-L)`$. With $`T=(x\theta)'=\theta+x\theta'`$ we have $`\psi'=1+3k-pT`$. Moreover $`\theta'=\frac\kappa2L(1-L)`$ and $`\theta''=\kappa(1-2L)\theta'`$, where $`2L-1=\tanh(\kappa(x-m)/2)`$. So

```math
T'=2\theta'+x\theta''=\frac{\kappa L(1-L)}2\Bigl(2-\kappa x\tanh\frac{\kappa(x-m)}2\Bigr).
```

For $`0\le x\le m`$ the last bracket is at least 2. For $`x>m`$ it decreases, because $`x\tanh(\kappa(x-m)/2)`$ is a product of two increasing positive functions. So $`T`$ first rises and then falls, or only rises.

*Signs of $`G`$.* If $`p\le0`$, then $`T>0`$ gives $`\psi'>0`$, and $`G`$ has the signs $`(-,+)`$ or a part of this. If $`p>0`$, then $`\psi'=1+3k-pT`$ first falls and then rises, so its signs are $`(+,-,+)`$ or a consecutive part of this. Hence $`G`$ rises, falls and rises again, or does a part of this. It has at most three changes of sign, and three only as $`(-,+,-,+)`$. If the last sign is $`-`$, then $`G`$ has at most the signs $`(-,+,-)`$. So $`G`$ with a sign $`+`$ appended at the end also has at most three changes, and three only in the same order.

*From $`G`$ to $`W`$.* This is the argument of [Theorem 1](proof.md#2-the-number-of-switches). It uses only the signs of $`G`$ and the value of $`W`$ at the end: zero with no age limit, positive for births $`=n(0)`$, and $`S(A)(x(A)^3-pB)`$ for the balance of the paper. In the last case a sign $`-`$ may have to be appended, which gives at most four changes.

*No free arcs.* $`G`$ is analytic in $`x`$. It is not constant, since $`T`$ is not constant, and for $`p=0`$ the slope is $`1+3k`$. So $`G`$ has isolated zeros, and $`W`$ vanishes at isolated ages only. ∎

So the coincidence in Theorem 1, where part of the rule is arbitrary, does not occur for the smooth formula. This agrees with a remark in the paper: the argument in its previous section "excluding singular control carries over since this didn't use any specific form for β".

**What is not covered.** Theorems 2 to 6 and 9 of [proof.md](proof.md), among them the tests for one minimum size, are for births with a jump. We do not claim them for the smooth formula.

**Test.** [checks/out/smooth_check.txt](checks/out/smooth_check.txt): the number of sign changes of $`G`$ was counted for 40,000 random functions $`\psi`$ and several levels $`c`$ each. It was 1, 2 or 3 in 83,806, 7,906 and 9,148 cases. With three changes the last sign was always $`+`$. In 200 random linear programmes for each of the two balances, the best rule had one switch (176) or three (24), and never more.
