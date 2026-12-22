## 8. A sharp linear real bound stable under perturbations

**Target.** Fix $n\ge2$, distinct real sites on a line through the origin and positive masses. For
```math
X=\sum_i m_i(X-c_i)/\|X-c_i\|^3,\qquad X\in\mathbb R^2\setminus\{c_i\},
```
prove there are exactly $n+1$ or $n+3$ distinct equilibria there and at most $n+3$ throughout some open neighborhood in **all** site and mass parameters. Prove sharpness on an open set for each $n$, including noncollinear examples for $n\ge3$. Include every degenerate limiting line configuration. The larger [Left to Solve question](https://lefttosolve.com/p/arxiv-2106.11416) asks for a linear bound without restrictions. [Arustamyan et al., Theorem 3.2](https://arxiv.org/pdf/2106.11416#page=11) give much larger ring examples, so the coefficient here is local. I found no such uniform-in-$`n`$ neighborhood theorem. Related collinear restricted-body cases and elementary convexity make priority less secure.

1. Rotate sites to $(a_i,0)$. The axis equation has derivative $1+2\sum m_i/|x-a_i|^3$ between poles, giving one solution per interval. Lift to $(x,s)$ with $s=x^2+y^2$ and potential
```math
G(x,s)=s/2+\sum_i m_i(s-2a_ix+a_i^2)^{-1/2}.
```
On the convex domain of positive arguments the Hessian is positive definite because two site directions span. Each off-axis pair corresponds to one stationary point, as does an axis root with zero transverse Hessian. Thus only one such event is possible.
2. Use the [base local-multiplicity approach](../../grinds/physical-equilibria-count/proof.md) on the physical branch. At a degenerate axis root eliminate $x$ in $G(x,x^2+u)$, $u=y^2$, by the axial derivative. At stationarity the Hessian under this invertible change is positive definite. Its Schur complement should give a strictly positive second derivative in $u$, hence a cubic transverse equation in $y$. Apply analytic preparation or repeated Rolle bounds to allow at most three roots under general perturbations.
3. Exclude roots escaping to infinity or approaching a site uniformly in a small neighborhood, adapting [the scaling proof](../../grinds/physical-equilibria-count/continuation.md). For sharp examples choose $y_0>0$, sites of both signs and weights $w_i>0$ summing to one with $\sum_i w_i a_i=0$. Set $m_i=w_i(a_i^2+y_0^2)^{3/2}$. Check simplicity at $(0,\pm y_0)$ and all axial roots, then perturb.

**Counts as success only if** the bound survives arbitrary small planar perturbations of **each** fixed collinear configuration, even at a triple root, and sharp examples exist for all $n$. The neighborhood may depend on the data. The global linear conjecture remains separate.

<a id="poisson"></a>

