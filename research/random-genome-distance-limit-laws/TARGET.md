## 1. The law of a random signed genome distance

**Target.** Fix a reference circle on $n$ signed labeled genes. Choose an adjacency matching uniformly among those forming exactly $h$ circular chromosomes, for each fixed $h\ge1$, or uniformly without conditioning. For each fixed $k\ge2$ let $d_k$ be the minimum number of moves to reach the reference, rematching at most $k$ edges per move with unrestricted intermediates as in [§4](../../grinds/genome-distances-every-break/proof.md). Put $q=k-1$, $m=\log n/(2q)$. For $q>1$, let $\mathcal G$ be all inclusion-minimal multisets on residues $2,\ldots,q-1$ summing to 1 modulo $q$, written as count vectors. Define
```math
Y_q=\arg\min\{\mathbf1^Ty:y\ge0,\ g^Ty\ge1\text{ for all }g\in\mathcal G\}.
```
With independent standard normals $Z_r$, prove
```math
\frac{n-qd_k-(q/2)m}{\sqrt m}
\ \Rightarrow\ Z_1+\min_{y\in Y_q}\sum_{r=2}^{q-1} y_r Z_r .
```
Use zero for the empty sum at $q=2$. For $q=4$ the prediction specializes to $Z_1+\min(Z_3,(2Z_2+Z_3)/3)$ because the minimal groups left after singletons are $(2,3)$ and $(3,3,3)$. For $q=1$, center $n-d_2$ at $m$, divide by $\sqrt m$ and obtain a standard normal. Prove the limit is Gaussian exactly for $k=2,3,4$ and non-Gaussian for every $k\ge5$.

**Why it can work.** The [distinguished-part lead](../../grinds/genome-distances-every-break/base/base/ESCALATION.md) isolated the expensive cycle inventory. The base implementation of the published packing formula exposes a geometric reason for a change of law. Residues $r$ and $1-r$ can pair perfectly at equal frequencies. Their random imbalances make several different prices optimal. The [exact histogram probe](genome.log) compares $h=1$ with unrestricted sampling. At $n=18$ their total variation distances over residue histograms for moduli 1–6 are all below 0.008.

1. Let $P_h$ be the uniform transition between matchings whose union has $h$ alternating cycles. Randomize the gene matching relative to the reference by a uniform random permutation preserving the reference matching. The breakpoint type then has the law from $P_1P_h$. Use the [perfect matching association scheme](https://arxiv.org/abs/2510.17135). Nonconstant constituents indexed by even-row partitions have dimension $\Omega(n^2)$ for large $n$. Check this bound and use $\operatorname{tr}P_h^2=1/\Pr(H=h)=O_h(\sqrt n)$ from the base marginal. This suggests a nontrivial operator norm $O(n^{-3/4})$ for $P_1$ and total variation $O_h(n^{-1/2})$ for the two steps by transitivity and Cauchy–Schwarz. In detail, with $\Pi$ the uniform kernel, bound twice the variation by $`\|P_1P_h-\Pi\|_F\le\|P_1-\Pi\|_{op}\|P_h-\Pi\|_F`$.
2. For a uniform matching the type has Ewens parameter $1/2$ by counting alternating cycles. Mark residue counts $b_r$ in $\exp(\sum_{j\ge1}t_{j\bmod q}x^j/(2j))$. Isolate the singularity at 1 and bound all other qth roots uniformly near $t=\mathbf1$. Derive independent Gaussian fluctuations about $m$ on scale $\sqrt m$. The exact congruence on $\sum r b_r$ must be compatible with this weak limit.
3. Relax the residual packing to a linear program. Flooring all group counts loses at most $|\mathcal G|$, a constant at fixed $q$. Pair constraints and $y_r=1/2$ give optimum $(q-2)/2$ at unit supply. Take the directional derivative of the finite minimum and absorb rounding in $d_k$. For $q\ge4$ vary $y_2,y_{q-1}$ oppositely near $1/2$. Longer groups have slack. Split off the Gaussian on the span of the common mean vector and use the nonpositive, nonconstant minimum of the centered linear forms to rule out normality. Enumerate the dual vertices by modulus on separate cores as a check.

**Openness and value.** [The discussion in §5](https://arxiv.org/pdf/1503.05285#page=13) singles out the asymptotic distribution for general $k$. [Signed cycle moments](https://arxiv.org/abs/1104.3353), [generalized Hultman enumeration](https://arxiv.org/abs/1503.05285) and [special breakpoint families](https://arxiv.org/abs/2608.30764) leave room for an explicit all-break fluctuation law. It would tell comparative-genomics researchers when a normal approximation to a random-distance baseline fails.

**Counts as success only if** the law and Gaussian cutoff are proved for every fixed $k$, including one chromosome, every fixed $h$ and the unrestricted model. An unconditional cycle central limit theorem alone falls short.

<a id="hill"></a>

