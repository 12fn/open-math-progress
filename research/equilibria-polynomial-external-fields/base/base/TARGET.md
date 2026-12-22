## 3. Physical complex equilibrium count

**Target.** For every $n\ge1$, generic distinct planar centers $c_i$ and positive masses $m_i$, count over $\mathbb C$ with multiplicity all solutions of
```math
X=\sum_i m_i(X-c_i)/r_i^3,\qquad r_i^2=(X-c_i)\cdot(X-c_i),\quad r_i\ne0.
```
The dot product is bilinear. Count every signed sheet. **Candidate count** $2^{n-2}(9n^2-n+4)$, starting $6,38,164$. [Arustamyan et al.](https://arxiv.org/abs/2106.11416) ask about supports and real equilibria. [Zhou, Theorem 5.2](https://arxiv.org/pdf/2611.33570#page=12) addresses finiteness. The [Left to Solve entry](https://lefttosolve.com/p/arxiv-2106.11416) asks about real growth. I found no physical degree formula among [the seven citing works](https://api.openalex.org/works?filter=cites:W3174213277). The benefit is a meaningful algebraic solution count for continuation and a measure of how much the independent-coefficient bound overcounts.

**Why it extends.** [Part II of the proof](../../sweeps/celestial-mixed-volume/proof.md) subtracts local intersection lengths. Independent coefficients separate directions at infinity. The physical equations instead split in isotropic coordinates, suggesting a product of curves.

1. Write $z=x+iy,w=x-iy$, with center coordinates $a_i,b_i$. Normalize the two projective covers $u_i^2=z-a_i$, $v_i^2=w-b_i$. Set $r_i=u_iv_i$. Verify each infinity divisor has $D=2^{n-1}$ points with simple poles of all its square roots, and the map on the good locus is étale of degree $2^n$.
2. Clear the first equation by $\prod_i u_i v_i^3$ and the second by $\prod_i u_i^3v_i$. Check bidegrees $D(n+2,3n)$ and $D(3n,n+2)$. The predicted total intersection is $D^2((n+2)^2+9n^2)$. Prove properness, using finiteness on the good locus.
3. Check local ideals. At $u_i=v_j=0$ with $i\ne j$ expect length one from independent linear terms. At infinity on one factor with a branch point on the other expect length three, from equations of orders $v_j^3-O(t^3)$ and $b_jv_j-O(t^3)$ in a local infinity parameter $t$, or their transpose. Exclude same-index zeros, double infinity and other boundary points. Subtract $D^2[n(n-1)+6n]$ before dividing by $2^n$. Independently test small rational centers by saturation.

**Counts as success only if** the actual generic degree is proved for all $n$, including local intersection lengths, the covering factor and a nonempty physical parameter range. The candidate may be corrected. Neither the formal mixed volume nor a count of real positive-sheet roots suffices.

<a id="target-4"></a>

