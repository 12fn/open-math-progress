# Patterns, evidence and limits

## Proved

* **Weighted Bernoulli extremality.** The target conjecture is proved at every capacity in [proof.md](proof.md). The model and scalar formula are in [README.md](README.md).
* **A Poisson deficit estimate depending on the sum of squares.** For an independent Bernoulli sum with mean $t$, (3) bounds the loss relative to the Poisson deficit by $\lambda_k\sum p_i^2$, where $\lambda_k=4^{k-1}/(k\binom{2k}k)$. The coefficient sequence (4) peaks at its diagonal (also one place before the diagonal when $k>1$). The smoothed check (5) gives smaller sufficient constants at 4 and 5. No optimality of these particular coefficients is asserted.
* **Statewise comparison after a correction.** The Poisson continuation with the bonus in (6) satisfies (16) for all $t,b\ge0$, $0\le p\le1$ and $`1\le m<k`$ at the sharp root for every $k\ge4$. The interval sorting and trial arguments are also partially verified in [Lean](lean/README.md).
* **Conditional selection.** Section 3 gives a necessary and sufficient scalar recursion for universal feasibility of the ratio, by separation and greedy service. This is independent of the main argument.
* **A uniform quantitative estimate.** Section 8 proves $1/r_k-1\ge .45/\sqrt k$ for $k\ge100000$ by a two-time construction. This is a sufficient estimate, with no claim about the asymptotically best coefficient.

## Refuted or inadequate stronger approaches

* **Independent splitting preserves the continuation.** False by the four-place example in [TARGET.md](TARGET.md). From $(1,1/2,1/4,0)$ a fair choice between 1 and $1/2$ gives fourth marginal $1/4$, while a sure $1/2$ then a fair 1 gives $3/8$. This phenomenon is compatible with equality of the infima.
* **The original Poisson continuation always has a nonpositive trial derivative in each state.** False as a general claim by [the supplied proof](base/proof.md) §3. The earlier averaging proof uses a common prefix law. In arbitrary rows the prefix law varies with price. The new proof bounds each threshold separately before using the rank order.
* **Matching only the mean preserves the needed deficit inequality.** A sure offer at $k=1$ has zero deficit while the mean-one Poisson deficit is $\exp(-1)$. The extra term in §5 is essential to this comparison strategy.

## Evidence without a new general claim

The monotonicity observations on the 15 sharp ratio intervals of [the supplied work](base/CONJECTURES.md) now apply to the general infima on the same finite set of capacities. Neither monotonicity for all capacities nor the shape of the minimizing increments is inferred from that table. The earlier one-row search reported in [TARGET.md](TARGET.md) agrees with the theorem. No new search conjecture is used.
