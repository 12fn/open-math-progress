## 7. Complete uniform hypergraph states without a stabilizer restriction

**Target.** For every fixed $k\ge2$ let $D$ be the least power of two strictly larger than $k$, $s(t)=(-1)^{\binom tk}$ and $`c_j=D^{-1}\sum_{t<D}s(t)e^{-2\pi ijt/D}`$, starting at $t=0$. Put $C=\max_j|c_j|$. Let $M_N$ be the maximum absolute overlap of the state with amplitudes $2^{-N/2}s(|x|)$ with arbitrary normalized complex product states. For each $N\bmod 2D$, give an effective rule proving either eventual equality $M_N=C$ or
```math
M_N-C\sim aN^b\lambda^N,\qquad a\ne0,\quad b\in\{0,1\},\quad 0<\lambda<1,
```
with explicit algebraic $a,\lambda$. This would classify convergence and exact plateaus for every fixed uniformity, including lengths outside both X and Y. [Nöller–Gühne–Gachechiladze](https://arxiv.org/abs/2302.01695) give the structured starting families. [Friedland–Wang, Theorem 18](https://arxiv.org/pdf/1808.03864#page=18) already give finite norm optimization. The [prior-work review](../../novelty/prepub-fields43/NOVELTY.md) makes the distinction important. I found no general first-correction rule.

1. Apply the binary digit identity and the [complex symmetric product theorem](https://arxiv.org/abs/0905.4822). Fourier inversion gives $\sum_j c_j u_j^{\otimes N}$ for $u_j=(1,e^{2\pi ij/D})/\sqrt2$. Repeat [§2 localization](../../grinds/hypergraph-y-stabilized/proof.md) around **each** ray with $|c_j|=C$. The largest overlap between distinct one-site rays is $`\rho=\cos(\pi/D)<1`$.
2. In the orthonormal chart at $u_j$ write the numerator as $P(z)=\sum_l c_l(\alpha_l+\beta_l z)^N$ with $\alpha_l=\langle u_j,u_l\rangle$ and $\beta_l$ from the perpendicular bra. Set $A=P(0)$ and $B=P'(0)/N$. Show the local maximizing radius is $O_D(|B|)$ and prove the squared peak is
```math
|A|^2+N|B|^2+O_D(N^2\rho^N|B|^2).
```
Use strict concavity of the log modulus minus the normalization term on a shrinking disk after localization. This error must vanish when $B=0$. Keeping the actual slope handles phase cancellations far smaller than $\rho^N$.
3. On a fixed residue class, each nonzero $\alpha_l^N$ has fixed phase times $|\alpha_l|^N$. Group equal algebraic bases in $|A|^2-C^2$ and $|B|^2$. The extra factor $N$ settles a same-base tie. Classify each peak's leading correction and maximize across peaks, remembering that a zero correction beats a negative one. Check all residues in parallel for $2\le k\le32$ and recover the [Y asymptotic](../../grinds/hypergraph-y-stabilized/README.md) and [X endpoints](../../grinds/hypergraph-y-stabilized/base/README.md).

**Counts as success only if** the rule terminates for all fixed $k$ and every class, resolving ties, zero slopes and unrestricted complex products. A limit or another polynomial for each individual $N$ is insufficient.

<a id="real"></a>

