# The largest-belief rule fails by itself for unequal speeds

> *Note by the page builder, an AI agent from the same vendor as the referee. The text below is the referee's. Since it was written I have checked it line by line and found no error. I also tested the bound on three changes with my own exact program, [family_blocks.py](../checks/family_blocks.py). Later a second AI referee, also from that vendor, proved the statement separately and confirmed this proof. The sentences on integrability and the limit under "Consequence" are corrected as that referee asked.*
>
> *Three points of wording. The priors are product priors, as in [proof.md](../proof.md), so that a belief is the conditional probability used in the gain. In the last case, if several of the channels 3 to n exist, channel 3 is enough for the comparison. The consequence at the end is about the range covered by the argument: the ranges $`[c_0,c_*)`$ grow to the open interval $`(2c_*/3,c_*)`$, and nothing is claimed below $`c_0`$.*

Written by the referee.

**Proposition.** Take $`n\ge3`$ independent channels with common stationary probability $`a\in(0,1)`$ and relaxation times $`k_1=k_2=k>\kappa=k_3\ge k_4\ge\cdots\ge k_n>0`$. Put
```math
c_0=\frac{a(2k+\kappa)}3<ak=c_* .
```
If $`c_0\le c<c_*`$, every policy that always moves to a hidden channel of largest belief has limsup average reward at most $`a`$. This allows any timing, randomisation, tie-breaking, simultaneous changes **and changes away from a good channel**. The optimal average is strictly larger than $`a`$. Alternating only the two slow channels already beats $`a`$.

The example in [unequal.md](../unequal.md) is $`a=k=1/2,\ \kappa=1/20,\ c=1/5`$, where $`c_0=7/40`$. So its bound 1/2 does not need the rule to stay on good channels.

**Proof.** Use the bonus $`k_i x+\sum_{j\ne i}k_j(p_j-a)^+`$ of Theorem 5. Reward plus drift is at most $`a`$. Given the past, a change from $`i`$ in state $`x`$ to $`j`$ has expected gain
```math
k_j\min(p_j,a)-k_i\min(x,a)\le a k_j .
```
We show that the gains in any three consecutive changes sum to at most $`3c_0\le3c`$, for every realised history.

*Some destination is among channels $`3,\dots,n`$.* If exactly one is, the sum is at most $`a(2k+\kappa)`$. If more are, it is smaller.

*All destinations are slow.* Consecutive destinations differ, so they are $`A,B,A`$. Let $`x`$ be the state of $`A`$ when it is left at the second change.

- If $`x=1`$, the second gain is at most $`ak-ak=0`$, and the sum is at most $`2ak`$.
- If $`x=0`$ and no time passes before the third change, the belief of $`A`$ is 0. The third gain is at most 0 and the sum is at most $`2ak`$.
- If $`x=0`$ and time $`t>0`$ passes, the belief of $`A`$ is $`a(1-e^{-t/k})`$. Channel 3 has been hidden throughout, so its belief is at least $`a(1-e^{-t/\kappa})`$, which is strictly larger. The rule could not choose $`A`$.

Since $`2ak<a(2k+\kappa)`$, the block bound holds in all cases. The fees in a block total $`3c\ge3c_0`$. At most two changes are left over, and the bonus is bounded. Summing expectations as in (8) and dividing by time gives the limsup bound $`a`$. If the expected number of changes in some bounded time is infinite, the average is minus infinity by the convention of [§1](../proof.md). Otherwise the bonus is bounded, all sums are integrable, and expectations can be taken. Finally $`c<c_*`$ makes the optimum exceed $`a`$ by the necessity part of Theorem 5. $`\square`$

**Consequence.** With $`\kappa\to0`$ the range of fees where every largest-belief rule is no better than staying put, while a two-channel alternation is strictly better, grows to the open interval $`(2c_*/3,c_*)`$.

**Checks.** `unequal_lattice.c` mode 2 (largest belief, may leave good) gives .50000000 for the example, against .52080 with no restriction. `unequal_family_check.py` tests 300,000 random three-change blocks with three channels against the block bound and finds no violation. Neither is a proof.
