# Logarithmic relative equilibria

**Theorem 4.** For $`V(r)=-\log r`$ and equal vorticities, every $`C_k`$,
$`k\ge2`$, occurs as the exact planar group of a relative equilibrium.
For $`k=2`$ use the $`s=0`$, $`k=2`$ certificate in [Theorem 3](certificates.md).
For fixed $`k\ge3`$ and any fixed word of positive integers, the construction
of [Theorem 1](proof.md) works for all sufficiently large multiples $`N`$
of $`k`$. In particular take word 123. The stationary equation with
denominator $`|q_i-q_j|^2`$ gives uniform rotation after applying the
quarter-turn operator to the two sides.

Use the notation and slice of Theorem 1 with
$`\lambda=(N-1)/2`$. The satellites will lie in the annulus $`5/4<|p|<2`$.
First solve for the inner polygon for **all** such satellite positions
$`Y`$ respecting the cyclic repetitions, even allowing coincidences
among satellites in this step. Their number $`P`$ is fixed. We omit
satellite-satellite interactions until the last step.

## Response of the polygon

Write $`\widehat v_l`$ for the discrete Fourier coefficients of $`v`$ normalized
by $`1/N`$ and $`|l|_N=\min(l,N-l)`$ for $`0\le l<N`$. Use
```math
 \|v\|_0=\sum_l|\widehat v_l|,\qquad
 \|v\|_1=\sum_l(1+|l|_N)|\widehat v_l|.
```
Both norms dominate the supremum norm. The first is submultiplicative
by circular convolution and invariant under conjugation and shifts.
Real and imaginary part projections are bounded in both norms.
These estimates apply with constants independent of $`N`$.

As in Section 3 of proof.md, $`D_l`$ with exponent 2 is now $`l(N-l)/2`$.
Indeed sum the squared moduli of $`1+e^{i\theta_j}+\cdots+ e^{i(l-1)\theta_j}`$ over $`j`$, remove the value at zero and divide by 2.
The inner Hessian in the local coordinates has diagonal entries
$`N-1-D_l,D_l`$ and no mixed block. In the pair calculation the mixed
terms are proportional to
$`\sin t\cos t\,(x_i y_i-x_j y_j)`$ and cancel by summing steps of
opposite sign. We use the gradient for the ordinary **sum** inner
product over all sites. Project it onto the slice by removing the
constant imaginary part. The derivative $`A`$ of the projected inner
gradient at zero is thus invertible with
```math
 \|A^{-1} f\|_1\le C N^{-1}\|f\|_0 .
```
Indeed nonconstant modes have $`|l|_N\ge3`$. For $`|l|_N=3,4`$ the
two entries have magnitudes bounded below by a fixed multiple of $`N`$
for large $`N`$, and for $`|l|_N\ge5`$ use $`D_l\ge N|l|_N/4`$.
The constant radial entry is $`N-1`$. This is where the proof uses
$`k\ge3`$, since the radial entry at frequency 2 would be 1.

To bound the nonlinear remainder, the contribution to the local
**conjugate** gradient at site $`j`$ from a nonzero step $`a`$ is
```math
 -\frac{1}{1-\omega^a}(1+w_{a,j})^{-1},\qquad
 w_{a,j}=\frac{v_j-\omega^a v_{j+a}}{1-\omega^a},\qquad
 \omega=e^{2\pi i/N}.
```
This follows by differentiating $`-\log|q_j-q_{j+a}|`$ and rotating back.
The frequency multiplier of $`w_a`$ has magnitude at most $`1+|l|_N`$
by the geometric sum using the shortest signed representative of $`l`$.
Thus $`\|w_a\|_0\le\|v\|_1`$. Projecting the gradient after conjugating
back, its remainder $`F`$ beyond $`Av`$ on a ball of radius $`\rho<1/2`$
satisfies
```math
 \|F\|_0\lesssim N\log N\,\rho^2,\qquad
 \|DF\|_{1\to0}\lesssim N\log N\,\rho .
```
Expand the reciprocal in its geometric series and sum
$`\sum_{a\ne0}|1-\omega^a|^{-1}=O(N\log N)`$. The harmonic term is linear.

The projected gradient $`G(v,Y)`$ from the external sites has bounded
0-norm, as do its first derivatives from the 1-norm or satellite
coordinates, for $`\rho`$ sufficiently small. For each satellite $`p`$
the denominator before conjugating back is $`1+v_j-p\omega^{-j}`$.
Factor out $`-p\omega^{-j}`$ and expand geometrically using
$`(1+\rho)/|p|<1`$ uniformly. Differentiation preserves convergence.
Projection is bounded, and the total gradient respects the period.

It follows that $`v\mapsto-A^{-1}(F(v)+G(v,Y))`$ maps
$`\|v\|_1\le C_0/N`$ into itself and is a contraction for large $`N`$.
First choose $`C_0`$ larger than twice the uniform constant for
$`N\|A^{-1}G\|_1`$, then use the two estimates on $`F`$. Thus there is
a smooth inner solution $`v(Y)`$ on the slice, with
$`\|v\|_1+\|D_Yv\|_1=O(N^{-1})`$, by implicit differentiation and
the geometric inverse of identity minus the contraction derivative.
In particular the core is collision-free by the $`w_a`$ bound.

## Reduced energy

The energy after substitution, up to a constant independent of $`Y`$,
has the form
```math
 \sum_{p\in Y} W(|p|)-\sum_{p<q\text{ in }Y}\log|p-q|+H_N(Y),
 \qquad W(r)=\lambda r^2/2-N\log r,                       \tag{11}
```
where the second sum is over unordered labelled pairs.
The remainder $`H_N`$ is uniformly bounded through two derivatives,
independently of angular gaps. Here and in the derivative estimates
take only variations respecting repetition.

Indeed with the core regular, its interaction with one satellite is
$`-\log|p^N-1|=-N\log|p|-\log|1-p^{-N}|`$, with the last term uniformly
small through two derivatives by geometric decay. Substitution of the
deformed core changes the value by $`O(1)`$ by integrating the projected
gradient on the segment from 0 to $`v(Y)`$. Its components are bounded
there since $`\|A v\|_0\lesssim N\|v\|_1`$ by the symbols above, and
$`F,G`$ are bounded. Each displacement is $`O(1/N)`$. For first derivatives
of the reduced energy, inner stationarity leaves only the partial
satellite derivatives. Their change from the regular core is $`O(1)`$
since each of the $`N`$ separated interactions changes by $`O(1/N)`$.
The same estimate works for second partials, and the extra chain rule
term involving $`D_Yv`$ is $`O(1)`$ for the same reason. This proves the
claim, with the singular satellite-pair terms explicitly separated.

## Chains and angles

Now $`R=\sqrt{N/\lambda}\to\sqrt2`$, $`T=W''(R)=2\lambda`$ and
$`h=\sigma=T^{-1/2}`$. Use (7) with the ordered minimizer of
```math
 \tfrac12\sum X_i^2-\sum_{i<j}\log|X_i-X_j|
```
in each cluster, which exists by coercivity and collision divergence
and is unique by strict convexity. Take the positive and negative
variables to be just the $`\xi`$ and mean-free $`\eta`$. In the scaled
coordinates the reference Hessian has the form (8) with parallel
coefficient 1 and exponent 2. Its spectral gap is positive because
the lists are fixed and all pair weights are positive.

Use any sufficiently small **fixed** radius $`B>0`$ in Section 2.
The gradient of the wells and within-cluster interactions at zero
is $`O(h)`$ in the scaled variables by Taylor expansion, since
$`W'''=O(N)`$ near $`R`$ and $`Th=h^{-1}`$. Their Hessian differs from
the reference form by $`O(B)+O(h)`$ on $`\|z\|\le2B`$ by continuity of
the scaled pair Hessians away from collision and the radial Hessian
formula in Section 5. Choose $`B`$ small enough for the gap test with
room to spare. For each fixed positive angular gap constraint $`\delta`$
the remaining terms in (11) have scaled gradients $`O_\delta(h)`$
and Hessians $`O_\delta(h^2)`$ there. Thus (1) holds for large $`N`$.

At zero, if two cluster angles are $`\delta`$ apart, a pair across them
costs at least $`-\log(3\delta)`$ for large $`N`$. Other between-cluster
terms are bounded below by $`-\log4`$ each, and the bound on $`H_N`$
is independent of $`\delta`$. Equal spacing has bounded between-cluster
energy. Thus first choose $`\delta`$ sufficiently small for (2), then
$`N`$ large for all the estimates. The critical point of (11) lifts by
inner stationarity. The rotation, scale and symmetry arguments of
Sections 6–7 apply with scale factor $`\lambda^{1/2}`$, proving the claim.
