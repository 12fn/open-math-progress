## 1. Locate every exceptional height of the vertical Hill family

**Target.** For the spatial Hill Hamiltonian in [hill-positive-height-axis §1](../../grinds/hill-positive-height-axis/proof.md), use positive apex height $h$, Jacobi parameter $2/h-h^2$ and $\epsilon=h^{3/2}/\sqrt2$. Determine the entire zero set $E$ of the fifteen tests in §5 on $`0<h<\infty`$. Label the vanishing tests and the simple elliptic arcs of $P(X)=X^2-a_1X+a_0$ on the complement. In particular decide whether an elliptic index ever returns above the collision near $1.3185$. Separate true rotation folds and inflections from extraneous zeros of the symmetric test. Companion resonances depending on $q$ are a separate exclusion.

**Source.** The [Opus referee, §§2 and closing assessment](../../grinds/hill-positive-height-axis/audit-opus/AUDIT.md), asks “Is E computable or given explicitly?” and concludes “It gives no certified list of exceptional heights.” This is the audit question underlying the [Aydin–Batkhin symmetry conjecture, §2.4.2](https://arxiv.org/pdf/2410.21245#page=12). Resolving it would specify where the existing shooting theorem applies.

**Foothold.** [Equations (5)–(12)](../../grinds/hill-positive-height-axis/proof.md) give a fixed integration interval, the two return matrices, a cubic splitting at zero and analytic tests even at a repeated index. These tests comprise $\Delta,P(1),P(-1)$, four off-diagonal entries, six slope tests, $D_l$ and $K_s$. Reuse [hill-all-q4n/enclose.py](../../grinds/hill-all-q4n/enclose.py) for interval propagation. The referee's **uncertified** landmarks include a fold near 0.5867, a zero crossing velocity near 0.6605 and an inflection near 0.719.

**Obstacle.** Analyticity proves local finiteness without locating a single zero. Near zero the curvature numerator loses many orders to cancellation. At a stationary index, differentiating an angle ratio can manufacture a pole. Factor the known powers of $\epsilon$ and enclose jets of the matrix equation before forming the polynomial tests. At large $\epsilon$, the denominator in (5) changes scale near $\cos\phi=0$. A finite mesh cannot rule out late re-entry. Try matching a rescaled collision layer to the two outer transfers with explicit remainder bounds.

**Success rule and fallback.** Give isolating intervals with counts, coincidence and multiplicity proofs, signs on all gaps, and a tail theorem covering every remaining height. An infinite tail requires a proved enumeration. For **partial credit**, certify the entire diagram on $(0,4/3]$, including the small-height remainder, all fifteen tests even off the elliptic arcs, and the actual rotation geometry at the exceptional points. Do not extrapolate past the cutoff.

**Prior work.** [Joung, Koh and van Koert](https://arxiv.org/abs/2512.03849) discuss pitchfork, doubling and tripling. The [lunar network study](https://arxiv.org/abs/2610.25042) follows connections of covered families. I found no exhaustive isolation theorem. [Left to Solve source probe](https://lefttosolve.com/api/desk/board?problem=arxiv-2410.21245) and [continuation probe](https://lefttosolve.com/api/desk/board?problem=arxiv-2610.25042).

<a id="sts"></a>

