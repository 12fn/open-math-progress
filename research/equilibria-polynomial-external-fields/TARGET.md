## 5. Mixed power laws in polynomial external fields

**Target.** Keep the [base equations and site hypotheses](../../grinds/equilibria-power-laws/proof.md), so $r_i^{q_i}=(z-a_i)(w-b_i)$, $r_i\ne0$, $e_i=p_i/q_i>1$ reduced, $Q=\prod q_i$, $E=\sum e_i$. Replace the left side $(z,w)$ by $(F(z,w),G(z,w))$ of total degrees $d\ge1$ each, retaining the same right side $\sum_i m_i r_i^{-p_i}(z-a_i,w-b_i)$. Require that the two leading forms have no common projective zero. For every $i$ put
```math
l_i=\deg_w F(a_i,w),\qquad h_i=\deg_z G(z,b_i),\qquad l_i,h_i\in\{d-1,d\},
```
excluding the zero polynomial. Prove finiteness and the all-sheet complex length, including multiplicities, for **every** such field, with generic simplicity on each nonempty degree pattern. Test
```math
Q\left[d^2+E^2-\sum_i(e_i-1)^2+\sum_i e_i(l_i+h_i)\right].
```
The identity field has $l_i=h_i=0$. A fully mixed linear field adds $2QE$ paths. This is independent of the real-maximum project.

**Why it can work.** The [separated site geometry](../../grinds/equilibria-power-laws/base/base/ESCALATION.md) and [small-mass continuation](../../grinds/equilibria-power-laws/continuation.md) distinguish a site from a crossing of two different site lines. A nonlinear field introduces a third kind of limit where just one distance factor vanishes. [Eighteen modular Gröbner counts](degrees.log) for one or two sites and degrees 1 and 2 agree, including 24, 31 and 38 for exponents $3/2,2$ at degree one. An initial quadratic test with highest terms $z(z+w),w(z+w)$ gave 14 instead of 18 at one Newtonian site. These share a projective zero. The exclusion at infinity matters.

1. Prove properness over each field stratum. If $z$ diverges and $w\to b_i$, subtract $(w-b_i)/(z-a_i)$ times the first equation from the second. All other forces decay, while $G(z,w)$ has a nonzero term of degree at least $d-1$ in $z$ and the subtracted field term is $o(|z|^{d-1})$. Swap coordinates and handle escape away from the site lines by the leading forms. For bounded collisions reuse the normalized two-site charts at nonzero masses.
2. At generic field coefficients scale the masses to zero. Count $Qd^2$ ordinary paths, $(2p_i-q_i)Q/q_i$ at site $i$, and $p_i p_j Q/(q_i q_j)$ at ordered crossings $i\ne j$. At each simple root of $G(z,b_i)$ off the sites solve for $r_i$ on scale $\varepsilon^{1/p_i}$, predicting $p_iQ/q_i$ paths. Repeat for $F(a_i,w)$. Prove these exhaust all limits and have invertible rescaled Jacobians.
3. Use finiteness and the complete-intersection criterion for flatness over each smooth coefficient stratum to specialize the length to repeated roots and special masses. Stress-test common factors, vanishing site values and specializations with multiple solutions by separate saturations on the 20 cores. Check the descent by $Q$ if working upstairs.

**Openness and value.** [Left to Solve note 909362](https://lefttosolve.com/api/desk/board?problem=arxiv-2106.11416&since=909361) already claims the Newtonian degree under generic constant tilts using the two covers. [Zhou](https://arxiv.org/abs/2611.33570) proves Newtonian finiteness and [Chandler](https://doi.org/10.5281/zenodo.24700004) treats an affine field. The [priority review](../../novelty/prepub-fields51/NOVELTY.md) identifies additional one-source overlaps. I found no mixed-degree path formula of this scope. For numerical algebraic geometry this would supply a continuation budget that distinguishes external fields of the same total degree.

**Counts as success only if** a correct formula for every allowed degree pattern is proved with multiplicities throughout the stated open strata, plus generic simplicity. A mixed-volume upper bound or generic count without specialization does not suffice.

<a id="peaks"></a>

