## 6. Which four-party inequalities actually self-test?

**Target.** For each of the 39 original Werner–Wolf full-correlation orbits with two binary settings per party, decide exact qubit self-testing and second-order robust self-testing in the sense of [Miller–Shi, Propositions 2–3](https://arxiv.org/pdf/1207.1819#page=3). With $P_N$ the [base Walsh polynomial](../../grinds/werner-wolf-complete-table/proof.md), classify whether
```math
Z_N(\theta)=\Re\big(e^{i\theta_0}P_N(e^{i\theta_1},\ldots,e^{i\theta_4})\big)
```
has exactly one pair of opposite maximizers modulo $2\pi$, with all four local angles outside $\pi\mathbb Z$, and whether the full Hessian there is nonsingular. This turns [the original violation table](https://arxiv.org/pdf/quant-ph/0102024#page=10) into a resource for certifying devices. [Four-player GHZ completeness](https://arxiv.org/abs/2608.11139) addresses a different question. I found no complete application of the established criterion to these orbits.

1. Lift the known algebraic strategies through all signed five-slot stabilizers, square the **four physical** phases and restore the maximizing global angle. A real local phase at any maximum, or a second nonconjugate tuple, defeats the joint uniqueness and nontriviality conditions. [Numerical screening](bell.log) leaves **1, 7, 22, 23, 278, 279, 280, 283, 286, 287, 318, 319, 360, 6014** as robust candidates. Row 383 survives the phase screen but has an apparently singular Hessian. Verify exclusions algebraically.
2. Parallelize by the 21 families. For rational rows impose $G_j m_j=0$ for both positive semidefinite Gram matrices. Intersect with the rank-one product constraints, retaining zero-coordinate charts. For symmetric rows carry equality through the [radical bounds](../../grinds/werner-wolf-complete-table/base/ESCALATION.md) and the newer univariate reductions. A nonparallel maximizing pair in a symmetric real slice forces opposite extremal eigenvalues and a continuous family through the equalized pair. Use the secondary objective in §3 within each connected component to find an equalized representative. Check whether isolation there excludes the whole alternative.
3. Evaluate $-\nabla^2 Z$ as the sum of $(1,s)(1,s)^t$ weighted by $\beta_s\cos(\theta_0+s\cdot\theta_{\rm local})$. Certify ranks in the isolated algebraic fields. Treat 24 and 383 separately using the flat quartic for seed 129. For every failed row provide an exact witness or a complete equality argument. The fifth slot can exchange the global phase with a local one, so self-testing need not follow a value tie.

**Counts as success only if** both classifications have exact certificates on all 39 rows, including any exact but nonrobust cases. A singular Hessian by itself says nothing conclusive about uniqueness.


<a id="hypergraph"></a>

