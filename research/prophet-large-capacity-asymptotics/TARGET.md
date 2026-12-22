## 8. Sharp large-capacity loss against the realized prophet

**Target.** Let $\rho_k$ be the optimal adaptive online / expected realized top-$`k`$ infimum over independent weighted Bernoullis in known fixed order. Determine the constant in $`\rho_k=1-c_*/\sqrt k+o(k^{-1/2})`$. Test the conjecture
```math
c_*=\sup_{0\le\tau\le1,\ \mathbb E\tau>0}
\frac{\mathbb E[W_1^+\mathbf1_{\{\tau=1\}}]}{\mathbb E\tau},
```
where $W$ is standard Brownian motion and $\tau$ ranges over its natural-filtration stopping times. Include a convergent computation with upper and lower errors for the resulting constant.

**Why it can work.** The [successive marginal ties](../../grinds/prophet-one-poisson-all-k/base/base/ESCALATION.md) have become a [one-dimensional deadline recursion, §§2 and 8](../../grinds/prophet-one-poisson-all-k/proof.md). No optimization over arbitrary input laws is left in this model. The [floating pilot](scaling.log) gives $\sqrt k(1/\rho_k-1)$ of 0.6860, 0.6741 and 0.6659 at 32, 64 and 128, while the walk version of the proposed ratio increases from 0.6161 to 0.6437 on 64 to 4096 steps. As a scale check, stopping at one gives $1/\sqrt{2\pi}$ and Cauchy–Schwarz with $\mathbb E W_\tau^2=\mathbb E\tau$ gives an upper bound of 1 for the proposed Brownian ratio. The pilots suggest a value near 0.65. Neither trend is a certified bound on the limit.

1. Set $m=k-1$, $`F(s)=\Pr(\mathrm{Pois}(s)<k)`$, $d(s)=\mathbb E(k-\mathrm{Pois}(s))^+$. At the root $C=1/\rho_k$ the base recursion gives $v_m(0)=C-1$. Unroll it on arrival times $S_i$ of a rate-one Poisson process. Let $L$ count accepted arrivals before stopping, capped at $m$, allowing refusal after seeing the next waiting time. Derive $C-1$ as the supremum of
```math
\frac{\mathbb E[\mathbf1_{\{L=m\}}d(S_m)-\sum_{i=1}^L(1-F(S_i))]}{1+\mathbb E L}.
```
The cost of the initial unit matters at very short horizons.
2. On completed paths replace the tail sum by its compensator, using $d(s)-\int_0^s(1-F(t))dt=k-s$. Before time $k-k^{2/3}$ the cost is tiny. On that early boundary use the centered arrival process to decide whether to continue. Couple the last window separately to explain the positive part and bound the error on abandoned paths. First prove a lower bound with a finite grid of Brownian decision times.
3. For the upper bound split policies by expected duration. Establish error estimates relative to $1+\mathbb E L$ for early abandonment, for example by conditioning at dyadic times and bounding favorable excursions by stopped second moments. An absolute invariance principle may lose the optimizing ratio. For the continuum problem compare stopping on grids against stopping rounded up, and use analytic supersolutions near time zero. Parallelize the finite-capacity and grid calculations independently.

**Openness and value.** [Jiang–Ma–Zhang](https://arxiv.org/abs/2107.02058) distinguish the ex-ante benchmark from the realized prophet. [Continuous-time stock thresholds](https://arxiv.org/abs/2608.12073) restrict the policy, and [extreme-value asymptotics](https://arxiv.org/abs/2602.18756) assume a common law. See the [overlap review](../../novelty/prepub-fields50/NOVELTY.md). No sharp adaptive Bernoulli leading constant surfaced. The constant would quantify the actual cost of online decisions at large inventory.

**Counts as success only if** existence, sharpness and an effectively evaluable characterization of the common limit are proved. A corrected formula is acceptable. Monotone data or the order $k^{-1/2}$ alone is insufficient.

<a id="prophet"></a>

