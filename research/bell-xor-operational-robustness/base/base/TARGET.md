## 8. Complete Werner–Wolf table

**Target.** For each of the 39 four-site full-correlation orbits with two dichotomic settings per site, compute and isolate exactly
```math
M_N=\max_{|z_j|=1}\left|\sum_{s\in\{0,1\}^4}
2^{-4}\sum_{u\in\{0,1\}^4}(-1)^{\operatorname{bit}_u(N)+s\cdot u}\prod_{j=0}^3 z_j^{s_j}\right|.
```
Use binary indexing as in the base. Classify equality of maxima across orbits, including 7/22, 280/319 and 287/360. [Werner–Wolf, Appendix 2 and note 28](https://arxiv.org/pdf/quant-ph/0102024#page=10) report numerical values. [Yang–Qian §11](https://arxiv.org/pdf/2612.25647#page=56) use a different classification with lower-order terms. I found no full exact table in a [partial citation screen](https://api.openalex.org/works?filter=cites:W2043508110&sort=publication_date:desc). A complete answer would provide benchmarks and distinguish accidental rounding from true degeneracies.

**Why it extends.** The [phase and symmetry reductions](../../sweeps/bell-exact-algebraic/proof.md) apply before choosing derivative weights. My [orbit enumeration](probes.py) found 6 fully symmetric orbits, 8 with a maximal symmetric triple, 11 with two disjoint symmetric pairs, 10 with just one swap and 4 with none under the tested relabelings. All three requested partners have two pairs.

1. Start with the 11 pair-pair cases. Equalize each pair, set the two phases by tangent half-angles, and include the missing point at infinity in each chart. Compare against the four base minimal polynomials by root isolation.
2. Eliminate a remaining single phase exactly via $\max_{|z|=1}|A+zB|=|A|+|B|$. Use opposite-derivative weights on each radical and a second patch as for 319. Isolate singular and zero-radical strata separately.
3. Give 27, 300, 301 and 857 priority for multivariate bounds. Split phase boxes across cores, use interval exclusion away from candidates and exact local positivity identities at contacts. Reconstruct attaining GHZ phases and use gcd plus disjoint isolating intervals for equality.

**Counts as success only if** every orbit has a certified global upper bound, an attaining strategy and an exact equality class. Pilot the four difficult rows first. If the residual stationary sets remain unresolved after day one, report partial rows separately.

<a id="target-9"></a>

