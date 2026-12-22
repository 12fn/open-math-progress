# Modes of a Gaussian mixture on a regular simplex

**Theorem (hand proof).** Let $`q\ge3`$, $`w_i>0`$, $`\sigma>0`$ and let all distances between distinct indexed means be $`d`$. The function

```math
f(u)=\sum_{i=1}^q w_i\exp\left(-\frac{\|u-\mu_i\|^2}{2\sigma^2}\right)
```

has at most $`q+1`$ local maxima. We count points, including degenerate local maxima. All are strict. The bound is attained on an open set with pairwise distinct weights. For fixed weights and positive edge length the widths giving $`q+1`$ modes form a single open interval, possibly empty. Raising all weights to the same power greater than one can only shrink that interval.

Section 5 gives the scalar count, including exact threshold conventions. Section 6 gives the weight robustness test. Section 7 deals separately with all critical points. All arguments below are by hand. [certify.py](certify.py) checks the polynomial identities and signs in Sections 3–4 and the four-component example of Section 5 over the rationals. No numerical search or prior mode bound is needed in the proof. Nothing here is checked in Lean and no human expert has reviewed it. For the case $`q=3`$, for equal weights and for the reduction the results are known, see Section 1. The [README](README.md) has the checking status and the full credits.

## 1. Scope and credit (citations)

Herbert Edelsbrunner, Brittany Terese Fasy and Günter Rote, [*Add Isotropic Gaussian Kernels at Own Risk*](https://doi.org/10.1007/s00454-013-9517-x), [authors’ manuscript](https://pub.ista.ac.at/~edels/Papers/2013-02-AddatOwnRisk.pdf#page=19), Main Theorem (2), p. 19, state

> Of these critical points, $`n + 2`$ are modes, and they exist during the entire interval.

In §4, p. 20, the authors ask

> How robust are they under moving individual kernels or changing their weights?

The first quotation concerns the open interval $`T_{0,n-1}<s<U_n`$. Their §§2.1–2.2 use $`q=n+1`$, centers $`se_i`$, unit kernel $`e^{-\pi\|u-se_i\|^2}`$ and equal weights. Thus our $`B=d^2/(2\sigma^2)`$ is $`2\pi s^2`$. Their equal-weight result, their analysis of other critical points and their product constructions stand. The question is qualitative. The weighted theorem here is our formulation for fixed regular-simplex geometry.

**Equal weights, known.** The count for equal weights also follows from Jungkyoung Lee, [*Energy Landscape and Metastability of Curie–Weiss–Potts Model*](https://arxiv.org/pdf/2110.03160#page=10), §3.1 and Theorem 3.4(3), p. 10, with $`\beta=B`$.

**Three components, known.** For three equidistant means with any positive weights the sharp bound four is due to Christof Külske and Daniel Meißner (2020), [*Stable and metastable phases for the Curie–Weiss–Potts model in vector-valued fields via singularity theory*](https://doi.org/10.1007/s10955-020-02615-y), in the language of Potts models. Rintaro Okahara and Kei Kobayashi say so on pp. 1–2 of [arXiv:2610.15369](https://arxiv.org/abs/2610.15369), and extend the bound to arbitrary three-point geometry with a common positive definite covariance, including degenerate modes (Theorem 1 and Corollary 2, p. 1). Their sharper conclusions for collinear, right and obtuse configurations concern other geometries.

**Methods, known.** The free energy, the reduction to one scalar multiplier, the restriction to one upper coordinate, the branch sums, the slope test and the use of moments for two lower coordinates have direct precedents in Okahara and Kobayashi, §§2–4, Lemmas 3, 4 and 7–10. See also SeokBin Ma, [Theorem 4.1](https://zenodo.org/records/24391774) (version 1.1), for the general correspondence and inertia.

**Unequal weights, partial results.** Kevin Fathi ([Zenodo 21316419](https://zenodo.org/records/21316419), Proposition 2.5, §6.4 and Theorem 6.10) treats exactly the fixed-point equation of Section 2 with unequal weights, with one solution for $`B<2`$ and $`q`$ stable ordered solutions for small weight differences on compact ranges of $`B`$ above $`q`$. Wei Xie ([Zenodo 25310566](https://zenodo.org/records/25310566), Theorems 11 and 13) claims at most two modes when the centers lie in a ball of radius about 1.24856 widths, and at most three just above it. Persistence of at least $`q+1`$ modes at nearby distinct weights is elementary from the known strict equal-weight examples.

The substantive extension here is the **upper bound and exact count for unequal weights at $`q\ge4`$**, with a shape argument for arbitrarily many lower coordinates, all equality cases, and the interval of Section 6 for every fixed weight vector. The common quadratic coefficient matters.

## 2. Reduction and the test on a single branch

If $`d=0`$, the sum is one Gaussian up to scale. Otherwise divide space by $`\sigma`$. Distances determine the Gram matrix of differences from one vertex by polarization. Thus the resulting configuration is congruent in its affine span to $`\sqrt B e_i`$ in $`\mathbb R^q`$. Orthogonal to the affine span the density just gains a factor $`e^{-\|v\|^2/2}`$. All critical points lie in the span and local maxima correspond exactly. This also explains the extension to a common covariance when the means are equidistant **after whitening**.

For probability vectors $`p`$ use the joint function

```math
J(u,p)=\sum_i p_i\log(p_i/w_i)+\tfrac12\sum_i p_i\|u-\sqrt B e_i\|^2 ,
\qquad 0\log0=0.
```

For fixed $`u`$ the unique minimizer is the normalized vector of weighted Gaussian values, denoted by $`r(u)`$. Subtraction of the minimum $`-\log f(u)`$ in these coordinates gives $`\sum p_i\log(p_i/r_i) \ge 0`$ by the log inequality. For fixed $`p`$ the unique minimizer is $`u=\sqrt B p`$. Substitution gives, up to an additive constant, $`F(x)/B`$ with

```math
x=Bp,\qquad \sum x_i=B,\qquad
F(x)=\sum_i \phi_i(x_i),\qquad
\phi_i(y)=y\log(y/w_i)-y^2/2 .
```

Both minimizers vary continuously. A local minimum of either profiled function lifts to a joint local minimum by the defining inequality for the profile. Conversely a joint local minimum must use both optimizers by strict convexity separately, and restricting to either continuous minimizing graph proves local minimality of the profile. The same reasoning works for strict minima by uniqueness. A zero coordinate cannot minimize $`F`$, since transferring $`\epsilon`$ from a positive coordinate into it changes $`F`$ by $`\epsilon\log\epsilon+O(\epsilon)<0`$.

The constrained stationary equations and second variation are

```math
x_i e^{-x_i}=c w_i,\qquad
Q(v)=\sum_i(1/x_i-1)v_i^2,\quad \sum_i v_i=0 .
```

They give exactly the spatial critical points via $`u=x/\sqrt B`$, since $`\nabla\log f=\sqrt B r(u)-u`$ and $`r_i(x/\sqrt B)\propto w_i e^{x_i}`$. At these points the two profiled Hessians have equal nullity. Indeed completing squares in the joint second variation eliminates either positive definite diagonal block (on the tangent space for $`p`$), leaving the corresponding profile Hessian by differentiation of the optimizing equation.

Write $`L(v)\in[0,1]`$ for the inverse of $`y e^{-y}`$ on that interval. Put

```math
W=\max_i w_i,\qquad k=\#\{i:w_i=W\},\qquad
b_i=L(w_i/(eW)),\qquad C=\sum_i b_i .
```

The all-lower solution $`x_i=L(cw_i)`$ exists exactly for $`0<B\le C`$, uniquely by strict increase up to $`c=1/(eW)`$. It has positive definite second variation for $`B<C`$, also for $`B=C`$ if $`k=1`$. For any point with one coordinate above 1 and another at least 1, their difference direction has negative second variation. This disposes also of mixed branch endpoints. Apart from all-lower points, possible modes have exactly one upper coordinate, say $`i`$, with

```math
x_i=1+t,\quad y_j(t)=L\left((w_j/w_i)(1+t)e^{-1-t}\right)\quad(j\ne i),
\qquad S_i(t)=1+t+\sum_{j\ne i}y_j(t).
```

Use the open ray $`t>a_i`$, where $`a_i\ge0`$ uniquely solves $`a_i-\log(1+a_i)=\log(W/w_i)`$. Here all $`0<y_j<1`$. At zero for a largest weight we use the continuous extension $`S_i(0)=C`$.

**Crossing rule.** Count precisely the upward crossings of $`S_i(t)=B`$, even when the slope vanishes. To see this, fix $`x_i=1+t`$ near a root. The other coordinates near their lower values minimize strictly under their sum constraint at a common derivative $`\lambda`$. Each is a strictly increasing smooth function of $`\lambda`$ since $`\phi_j''>0`$. Thus the required $`\lambda`$ increases with the required sum $`B-1-t`$. Putting $`\lambda=\phi_i'(1+t)`$ instead gives sum $`S_i(t)-1-t`$. The profiled derivative $`\phi_i'(1+t)-\lambda`$ therefore has the sign of $`S_i(t)-B`$. The lower minimum varies continuously and is strict. All roots are isolated by analyticity on the ray and divergence of $`S_i`$ at infinity. This proves the rule and strictness. At a root the profiled second derivative is $`S_i'(t)/\sum_{j\ne i}y_j/(1-y_j)`$ by inverse differentiation.

## 3. Shape of the upper branches

Suppress $`i`$. Set

```math
D=t(1+t),\quad z_j=\frac{t}{1-y_j},\quad p_j^*=z_j-t=\frac{t y_j}{1-y_j},
\quad P=\sum p_j^*,\quad T=\frac P{1+t},\quad H=\sum p_j^*(1-z_j^2).
```

All sums here omit $`i`$. A dot means $`D\,d/dt`$. Differentiating $`\log y_j-y_j`$ gives $`\dot y_j=-t^2 y_j/(1-y_j)`$, hence

```math
S'=1-T,\quad
\dot z_j=(1+t)z_j-p_j^* z_j^2,\quad
\dot p_j^*=p_j^*(1+t-z_j^2),\quad
(1+t)\dot T=H .
```

At infinity $`T\to0`$. Use $`E`$ for expectation with probabilities $`p_j^*/P`$.

**Two comparisons.** For $`0<t<1`$ put

```math
M=1+2t/3,\qquad Z=M+t^3/9 .
```

A competitor of at least the upper weight has $`z_j>M`$. A competitor of at most the upper weight has $`z_j<Z`$. It suffices by monotonicity to check equal weights. With $`g(y)=\log y-y`$ compare $`g(1+t)`$ with $`g(1-t/X)`$, for $`X=M,Z`$. Their difference starts at zero and has derivative

```math
\frac{t\,N(X)}{(1+t)X^2(X-t)},\qquad
N(X)=(1+t)(X-tX')-X^2(X-t).
```

Here $`N(M)=4t^3/27`$ and

```math
-N(Z)=11t^3/27+4t^4/9+t^6/27+t^7/81+t^9/729.
```

Since $`g`$ increases below 1, the comparisons follow.

**A competitor of equal or larger weight.** Every root of $`T=1`$ has $`T'<0`$. Indeed $`P=1+t`$ there. If $`t\ge1`$, then $`z_j>t`$ implies $`H<0`$. Otherwise the one competitor alone gives

```math
P(Ez^2-t^2)=\sum p_j^*(z_j^2-t^2)
>(M-t)^2(M+t)=(1+t)(1-t^2)+32t^3/27.
```

Thus $`Ez^2>1`$ and again $`H<0`$. There can be at most one root, as every root crosses downward. For a nonlargest weight $`a_i>0`$ and $`T\to\infty`$ at the left end from a largest competitor. Hence $`S_i`$ first decreases and then increases, with one strict minimum.

**Unique largest weight.** Now $`T`$ tends to zero also at the left end. We show it has exactly one stationary point, a strict maximum with negative second derivative. At any stationary point $`Ez^2=1`$, so $`0<t<1`$. Differentiating the summands of $`H`$ gives

```math
\dot H/P=1+t-(4+3t)Ez^2+3Ez^4-2tEz^3
=3(Ez^4-1)-2t(1+Ez^3).
```

The function $`3u^2-2tu^{3/2}`$ is strictly convex on $`[t^2,Z^2]`$ since its second derivative is $`6-3t/(2\sqrt u)>0`$. Apply its secant upper bound at $`u=z_j^2`$, then average. The endpoint masses giving mean 1 are $`(Z^2-1)/(Z^2-t^2)`$ on the left and the remainder on the right. Their fourth and third moments in $`z`$ are respectively $`1+(Z^2-1)(1-t^2)`$ and $`Z-t^2(Z^2-1)/(Z+t)`$. Consequently

```math
\frac{\dot H}{P}\le 3(Z^2-1)(1-t^2)-2t\left(1+Z-\frac{t^2(Z^2-1)}{Z+t}\right)<0 .
```

For a direct sign certificate, multiplying the right side by $`-(Z+t)`$ gives

```math
10t^3/3+4t^4+44t^5/27+13t^6/9+41t^7/81+t^8/9+20t^9/243+t^{11}/243 .
```

Thus $`T''<0`$ at every stationary point. A positive function with both endpoint limits zero has an interior maximum, and two such maxima would force an intervening minimum. This proves the assertion. In particular the unique peak is found by bisecting $`H=0`$ between 0 and 1 using the right-hand sign at zero. If its height equals 1, $`S`$ is still strictly increasing, with a stationary cubic crossing at the peak level of $`S`$.

## 4. Ties and the junction at $`B=C`$

For a tied largest index, each tied competitor satisfies $`y_j=1-t+O(t^2)`$, so $`T(0+)=k-1`$. If $`k\ge3`$, each tied branch therefore decreases then increases. The junction itself is no minimum. Along three tied coordinates the direction $`(1,1,-2)`$ has vanishing quadratic term and nonzero cubic term since $`\phi_i'''(1)=-1`$.

Suppose $`k=2`$ and define $`A_j=b_j/(1-b_j)`$ for the untied coordinates, $`R=\sum_{w_j<W} A_j`$. On either tied branch the other tied coordinate equals

```math
1-t+\tfrac23t^2-\tfrac49t^3+\tfrac{44}{135}t^4+O(t^5).
```

Indeed $`g(1)-g(1+h)=h^2(1/2+O(h))`$ with analytic factor. The signed square root, $`h`$ times the positive square root of that factor, is locally analytically invertible. Taking the opposite sign gives the other branch. Substitution in $`g`$ through degree five verifies the displayed coefficients uniquely since the linear term in the displacement is $`-t`$. For an untied coordinate Taylor expansion of $`g(y_j)-g(b_j)=\log(1+t)-t`$ gives

```math
y_j=b_j+A_j\left[-t^2/2+t^3/3+
\left(-1/4+(1+A_j)^2/8\right)t^4\right]+O(t^5).
```

Here $`g'(b_j)=1/A_j`$ and $`g''(b_j)=-1/b_j^2`$. Thus $`S_i-C`$ has quadratic coefficient $`2/3-R/2`$ and cubic coefficient $`-4/9+R/3`$. If $`R=4/3`$ both vanish and the quartic coefficient is at least $`44/135-R/8=43/270>0`$. Together with Section 3 and analyticity, this shows

* for $`R\le4/3`$, $`S_i`$ increases strictly from $`C`$ throughout, since $`T`$ starts below 1 for small positive $`t`$ and cannot cross upward
* for $`R>4/3`$, $`S_i`$ decreases and then increases with one strict minimum.

At $`B=C`$ the junction is a strict minimum exactly in the first case. To justify the one-sided profiling, keep either tied coordinate at $`1+t`$ and require all others to be at most 1. At $`t=0`$ those others have their common derivative at $`b_j`$. Reducing the required sum by small $`t>0`$ lowers that derivative continuously and puts all the others strictly below 1. The solution exists by continuous strict increase of the lower sum in the derivative up to the endpoint. Strict convexity on $`(0,1]`$ gives the unique constrained minimum there. The sign argument of Section 2 applies for $`t>0`$ and the profile tends to the junction value. Thus a decreasing profile rules out a minimum, and an increasing one proves strict increase in energy in this sector. On the all-lower sector strict convexity and the common derivative suffice. If both tied entries exceed 1, transfer mass from the smaller to the larger until the smaller reaches 1. The energy strictly decreases because their common component function has decreasing derivative above 1, even if the entries start equal. This transfer remains near the junction for sufficiently small initial displacements. These sectors exhaust a neighborhood. In the minimum case the Hessian has a null direction between the two ties.

## 5. Scalar mode count

Use indicators $`[E]`$ taking value one when $`E`$ holds and zero otherwise. Each threshold below uses only the weights. When $`S_i`$ has a strict local minimum on the open ray, denote its value by $`D_i`$. It occurs at the downward crossing of $`T=1`$. The count is the sum of the following entries.

| Candidate | Contribution |
|---|---|
| All-lower | $`[B<C]+[B=C]\,[k=1\ \text{or}\ (k=2,\ R\le4/3)]`$ |
| Each nonlargest index | $`[B>D_i]`$ |
| Each tied largest, $`k=2,\ R\le4/3`$ | $`[B>C]`$ |
| Each other tied largest | $`[B>D_i]`$ |
| Unique largest $`h`$, peak of $`T`$ at most 1 | $`[B>C]`$ |
| Unique largest $`h`$, peak above 1 | $`[C<B<U]+[B>D_h]`$ |

In the last row, $`U=S_h(t_-)`$ at the first root of $`T=1`$, and $`D_h=S_h(t_+)`$ at the second. The three pieces of $`S_h`$ increase, decrease and increase. Only the increasing pieces count, with open ends at the turns. Thus even if a level equals a turn on one piece and is crossed on another, only the crossing counts. At peak height exactly 1 the single increasing piece includes the flat crossing. Its zero second derivative in the profile gives a degenerate mode. The table includes the junction only in the all-lower row.

Two exact examples illustrate the equality rules.

* For a unique top weight 1, set $`t=(q-2)/q`$ and take every other weight $`(1-t)e^{2t}/(1+t)<1`$. The inequality follows by differentiating $`\log((1+t)/(1-t))-2t`$ from zero. At this parameter every $`y_j=1-t`$, so every $`z_j=1`$, $`H=0`$ and $`T=(q-1)(1-t)/(1+t)=1`$. At $`B=4(q-1)/q`$ this gives the flat strict mode.
* Take two top weights 1 and every other weight $`b e^{1-b}`$, with $`b=4/(3(q-2)+4)`$. Then $`R=4/3`$ and the degenerate junction is a mode at $`B=2+(q-2)b`$.

The comparisons are exact real tests. The sign changes above bracket all required roots. For a nonlargest or tied branch needing a minimum, start at the left limit and double an upper endpoint beyond $`a_i`$ until $`T<1`$. For a unique largest use the peak to split the search. Invert $`S_i`$ on each indicated increasing piece to recover the modes. Ordinary floating-point bisection need not decide exact equality of real thresholds.

The all-lower row together with the unique largest contributes at most two. With ties every index contributes at most one besides the all-lower row. This proves the bound including degeneracies. With equal weights $`k=q`$ and $`C=q`$. There is one common minimum value $`D_{\rm eq}<q`$ since the branches start decreasing. For $`D_{\rm eq}<B<q`$ all $`q+1`$ modes have positive definite energy Hessians by Section 2. They persist on disjoint neighborhoods by the implicit function theorem. The bound therefore gives exactly $`q+1`$ also on an open set of pairwise distinct weights.

**An exact four-component witness (rational computation and hand argument).** Take $`B=71/20`$ and weights $`(1,199/200,99/100,197/200)`$. For the last three entries respectively take $`v=0.90,0.86,0.83`$. In each case $`v e^{1-v}<w_j`$, so $`C>1+0.90+0.86+0.83>B`$. Moreover

```math
2.8 < 0.24 (197/200) e^{2.8-0.24}.
```

Thus on every upper branch at $`1+t=2.8`$ all other coordinates are below $`0.24`$, by monotonicity of the lower inverse. All four sums there are below $`2.8+3(0.24)<B`$ and tend to infinity, guaranteeing four upward crossings in addition to the all-lower mode. For each exponential $`e^x`$ these strict comparisons are checked in [certify.py](certify.py) with the degree-eight Taylor sum below and that sum plus $`x^9/(9!(1-x/10))`$ above, by the successive term ratios. All decimals here are exact rationals.

## 6. How robust is the extra mode?

The following test needs only the lightest and heaviest branches. Choose any lightest index $`\ell`$ and let $`D_\ell`$ be its minimum value (use $`D_{\rm eq}`$ at equal weights). Define the upper endpoint by these rules.

* For a unique largest weight, use $`U`$ from the last row of the table. If the peak does not exceed 1, the interval is empty, since then the all-lower row and the heaviest branch together contribute exactly one, so the count is at most $`q`$.
* For ties, use $`U=C`$, except that the interval is empty for $`k=2,\ R\le4/3`$, since then the all-lower row and the two tied branches together contribute at most two, so the count is again at most $`q`$.

In the remaining cases the exact criterion is

```math
\#\text{modes}=q+1\quad\Longleftrightarrow\quad D_\ell<B<U.
```

A reversed or collapsed interval is empty. For fixed $`d>0`$ the width interval has endpoints $`d/\sqrt{2U}`$ and $`d/\sqrt{2D_\ell}`$ when nonempty.

To prove the criterion, compare each branch with the lightest at a common $`t>a_\ell`$. Replacing the lightest upper weight by a heavier one decreases all common competitor ratios and replaces one ratio $`w_i/w_\ell`$ by $`w_\ell/w_i`$. Hence both $`S_i\le S_\ell`$ and $`T_i\le T_\ell`$ there, writing subscripts on $`T`$ to identify the branch. All single-minimum branches thus have $`D_i\le D_\ell`$. For the unique largest with two turns, $`t_+`$ cannot lie to the right of the lightest minimum time $`t_\ell>a_\ell`$. If $`t_+\le a_\ell`$, where the lightest branch is undefined, this is immediate. Otherwise it holds since $`T_\ell<1`$ to the right of $`t_\ell`$, while $`T_\ell(t_+)\ge T_h(t_+)=1`$. Evaluating on the increasing tail gives $`D_h\le D_\ell`$ too. Now the table proves the criterion. In particular for the unique largest the all-lower solution and first increasing piece together contribute one exactly when $`B<U`$, including $`B=C`$.

More precisely, write the weights up to scale as $`e^{-\lambda\delta_i}`$ with $`\min\delta_i=0`$, $`\lambda\ge0`$. Suppose the $`\delta_i`$ are not all equal. The lightest ratios increase weakly with $`\lambda`$, at least one strictly, and the lightest domain shrinks. Evaluating at the new minimizer proves that $`D_\ell`$ strictly increases. For positive $`\lambda`$ the top tie pattern is fixed. In the tied case $`C`$ decreases strictly and $`R`$, when relevant, decreases, so the empty case cannot reopen. For a unique top weight, $`S_h`$ and $`T_h`$ decrease strictly pointwise for $`t>0`$. Thus the interval $`\{T_h>1\}`$ shrinks. For two powers with nonempty such intervals, the later first turn lies between the earlier turns, where the earlier $`S_h`$ is at most its first maximum. Hence $`U`$ strictly decreases. This comparison extends to power zero since the equal-weight branch decreases from $`q`$ until its minimum and its $`T`$ dominates. As $`\lambda\to\infty`$, $`a_\ell\to\infty`$ and $`D_\ell\ge1+a_\ell`$.

Thus any unequal-weight interval lies strictly inside the original equal-weight range when nonempty. For every width in that original open range small changes preserve the extra mode, and sufficiently strong reweighting along any such nonconstant power path removes it. This answers the part of the question of Edelsbrunner, Fasy and Rote about changing weights, for this design with fixed centers. It concerns the **count**, without assigning the extra mode a fixed location or identity. It gives no global classification under motions of individual centers.

## 7. Can the same bound hold for all critical points?

**No.** For every fixed positive weight vector, all sufficiently small widths at fixed positive edge length give exactly $`2^q-1`$ distinct critical points. The threshold for the width may depend on the whole weight vector. For equal weights this is already the face count in Edelsbrunner, Fasy and Rote, Main Theorem (3) and the paragraph before it on p. 19. The equal-weight count is also given by Peter Tiňo ([Theorem 2.6](https://petertino.github.io/web/PAPERS/ism.bifurc.csf.pdf)) and, in a December 2026 preprint on coordination games, by Ivan Bešević ([Theorem 3.4](https://hexagonmath.org/pdf/2612.02344v1#page=9)).

Indeed let $`s=-\log(eWc)\ge0`$. Choose any subset of upper coordinates. For $`s>0`$ take the prescribed roots of

```math
x_i-1-\log x_i=s+\log(W/w_i),\qquad
\sum_i x_i(s)=B .
```

At zero identify choices that merge at 1. These equations count all points by Section 2, with no slope filter. Each sum is continuous down to zero. For a nonempty upper set of size $`r`$ it tends to infinity and its derivative tends to $`r`$, since $`x_i'=x_i/(x_i-1)`$. Choose a common time beyond which all these finitely many sums are strictly increasing. For $`B`$ exceeding their maxima up to that time and exceeding $`C`$, each contributes once and the all-lower set contributes nothing. These interior choices are distinct. In particular no linear bound in $`q`$ can hold.

**A coarse uniform bound from the same scalar equations.** For completeness the following elementary elimination also bounds the number for arbitrary widths, including multiple roots. It does not decide whether $`2^q-1`$ is always an upper bound.

Let $`N(m,d,n)`$ bound the number of distinct zeros on $`s>0`$ of a polynomial of total degree at most $`d`$ in $`m`$ chosen coordinate functions, of degree at most $`n\le d`$ in the last variable, provided the composite is not identically zero. The following recursion suffices, with $`D=3d+m`$ in the last line.

```math
\begin{aligned}
N(0,d,n)&=0,\\
N(m,d,0)&=N(m-1,d,d),\\
N(m,d,n)&=2N(m-1,d,d)+1+N(m,D,n-1)\quad(m,n>0).
\end{aligned}
```

This terminates by lexicographic decrease of $`(m,n)`$. Moreover $`N`$ is nondecreasing in $`d`$ and $`n`$, by induction. This is used below when the degree $`l`$ is smaller than $`n`$. To prove it, write $`X=x_m`$ and define the polynomial differentiation operator

```math
\Delta=\sum_{j=1}^m x_j\prod_{k\ne j}(x_k-1)\partial_{x_j}.
```

Along the curve this is $`\prod_j(x_j-1)\,d/ds`$ with nonvanishing multiplier. Discard leading coefficients that vanish identically along the first $`m-1`$ coordinates. If only a constant in $`X`$ remains, use the second line (also bounded by the third). Otherwise let the degree be $`l\le n`$, with leading coefficients $`c,b`$ at powers $`l,l-1`$ of the polynomial $`P`$. Then $`\Delta P`$ has degree at most $`l+1`$ in $`X`$. Denote its coefficients at $`l+1,l`$ by $`a,h`$. The polynomial

```math
Q=c^2\Delta P-(acX+hc-ab)P
```

has degree at most $`l-1`$ in $`X`$ by cancellation, and total degree at most $`D`$ since $`\deg\Delta P\le d+m-1`$. Remove the at most $`N(m-1,d,d)`$ zeros of $`c`$. On each remaining interval divide by $`c^2\prod_j(x_j-1)`$ to obtain $`P'-g(s)P`$ with continuous $`g`$. Multiplication by a positive integrating factor makes this the derivative of the same factor times $`P`$. Rolle's theorem bounds the zeros of $`P`$ there by one plus the zeros of $`Q`$. If $`Q`$ vanishes identically along the curve then $`P`$ has no zeros there, by the homogeneous equation and analyticity. Counting removed points and intervals proves the recursion.

Each sum minus $`B`$ is nonconstant by its tail behavior (strict decrease for the all-lower sum). Hence $`2^q(N(q,1,1)+1)`$ bounds all critical points, allowing one endpoint per branch. This is only a finiteness estimate. The one-upper restriction essential to the sharp mode count is unavailable here.

