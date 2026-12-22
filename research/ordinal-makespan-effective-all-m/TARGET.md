## 5. Ordinal makespan at every machine count

**Target.** Let $R_{m,H}$ minimize the worst makespan ratio for a single word of $H$ machine labels, assigned in decreasing job rank, over all nonnegative inputs of length at most $H$ on $m$ identical machines. Denote the infinite-word optimum by $R_m$. For $`1\le K<H`$, prove a constructive bound
```math
0\le R_m-R_{m,H}\le \frac{m}{K+1}+\frac{m(K+m)}{H-K+m}.
```
This gives computable additive-$`\epsilon`$ optima and eventually periodic schedules for all $m$, with $H=O(m^2/\epsilon^2)$ for $`0<\epsilon\le1`$. The larger [Liu–Sidney–van Vliet question](https://repub.eur.nl/pub/71567/1-s2.0-0167637795000585-main.pdf#page=9) asks for an exactly optimal generic algorithm. [Epstein](https://arxiv.org/abs/2210.07639) uses limiting picks. [Tan–He](https://www.sciengine.com/cfs/files/pdfs/view/1009-2757/bdzCFvwfraeKsKvrE.pdf) maximize the minimum load. The [46 citing titles](https://api.openalex.org/works?filter=cites:W2024141097) yielded no matching modulus. The specialist gain is a certified horizon for the true packing benchmark. Enumeration may be expensive.

**Why it extends.** Turn the [four- and five-machine adversary](../../sweeps/ordinal-makespan/proof.md) into an extension procedure. A residual-space test can certify proportions for an entire tail.

1. Compute $R_{m,H}$ by enumeration of rank words and offline assignments. For each offline assignment impose unit-bin constraints and sorted sizes, then maximize each online machine load by rational LP. Keep an optimal word's first $K$ picks and tail frequencies $f_i$ among its last $H-K$ picks.
2. For an arbitrary normalized input of optimum one, pad with zeros. Let $R$ be residual bin space after its first $K$ jobs. Pack $H-K$ identical jobs of size $\delta=R/(H-K+m)$ into the gaps by flooring. Re-sort. The first $K$ order statistics only rise. At most $K$ positions in the synthetic tail can fall below $\delta$. Thus the original prefix load on $i$ plus $f_iR$ is bounded by $R_{m,H}+(K+m)\delta$.
3. Repeat a length-$(H-K)$ word respecting all tail prefix caps $\lceil f_i j\rceil$. Their sum covers $j$ and the caps are integral at the period end. Summation by parts charges at most $f_i$ times the actual tail mass plus $p_{K+1}\le m/(K+1)$. Check zero residual and short inputs explicitly.

**Counts as success only if** there is a uniform effective error bound and a constructed rank-only schedule for unbounded input length for every $m$. A compactness limit alone or the next exact machine count falls short. Do not claim polynomial running time or exact generic optimality from this result.

<a id="target-6"></a>

