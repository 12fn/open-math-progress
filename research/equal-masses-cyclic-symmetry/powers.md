# Other inverse powers

**Theorem 2.** For the pair potential $`V_s(r)=r^{-s}/s`$ with any fixed
$`s>0`$, any fixed $`k\ge2`$, and any fixed nonempty word of positive integers,
the cluster conclusion of Theorem 1 holds for every sufficiently large
multiple $`N`$ of $`k`$. In particular $`C_k`$ occurs as the full group.
The force equation has denominator $`|q_i-q_j|^{s+2}`$.
Section numbers below refer to [proof.md](proof.md). We give asymptotic
estimates here. All constants may depend on $`s,k`$ and the word.

## The core

Use $`\lambda=\frac12\sum_{j>0}d_j^{-s}`$ and replace the exponent 3 in
(4) and $`D_l`$ by $`s+2`$. Again $`D_1=\lambda`$. By the two chord bounds,
```math
 \lambda\asymp
 \begin{cases}N&0<s<1,\\ N\log N&s=1,\\ N^s&s>1.\end{cases}
```
In (6) the first constant becomes $`(s+2)\lambda`$, the first weight
$`1+s b_j^2`$ and the second weight $`1+s-s b_j^2`$. This follows by
replacing the parallel coefficient 2 by $`s+1`$ in the pair Hessian.
In particular a mode with $`D_l\ge 2(s+2)\lambda`$ has a uniform spectral
gap relative to $`Q`$ by the same sign test.

For $`0<s<1`$,
```math
 D_2/\lambda=4\frac{\sum_{j>0} d_j^{-s}\cos^2(\pi j/N)}
                         {\sum_{j>0}d_j^{-s}}
 \longrightarrow \frac{4}{2-s}>s+2 .
```
The Riemann sums converge by truncating endpoint intervals of length
$`\epsilon`$, whose normalized contributions are $`O(\epsilon^{1-s})`$ by
the chord bound. Integration by parts on $`\sin^{2-s}t`$ (or integrating
the derivative of $`\sin^{1-s}t\cos t`$) gives the displayed ratio.
Monotonicity of $`D_l`$ and the sign test suffice on all nonconstant
allowed modes.

For $`s\ge1`$ and any fixed positive $`l`$, $`D_l/\lambda\to l^2`$.
Indeed the measure on the steps proportional to $`d_j^{-s}`$ concentrates
at angular distance zero and the squared sine ratio has limit $`l^2`$.
Hence only bounded frequencies, using the smaller of $`l,N-l`$, remain
to be examined by monotonicity. For fixed $`l`$ the Hessian divided by
$`\lambda`$ has the limiting form on trigonometric modes $`x,y`$ of frequency
$`l`$ (averaging over the sites for the inner product)
```math
 \operatorname{avg}\big[x^2+y^2+(s+1)(y'+x)^2-(x'-y)^2\big]
 =
 \operatorname{avg}\big[(s+2)x^2-(x')^2+(s+1)(y')^2+2sxy'\big].
```
Indeed divide the two components of the displacement difference in
Section 3 by the chord length. At a short step the limits up to a common
sign are $`y'+x`$ and $`x'-y`$. The quotients are uniformly bounded for
fixed frequency. Averaging the pair sum gives the same concentrating
weights $`d_j^{-s}/(2\lambda)`$, proving convergence of the forms by
polarization. The second identity is integration by parts. Completing
the square in $`y'`$ leaves radial coefficient
$`3-1/(s+1)-l^2<0`$ for $`l\ge2`$. Differentiation on a nonzero frequency
is invertible, so each limiting matrix is nonsingular. As
$`Q/\lambda`$ has symbol tending to $`1+l^2`$, the uniform gap follows,
including the separate constant radial mode. This argument allows
large $`s`$ where the radial block by itself need not be negative.

For $`Q(v)\le1`$ we will use
```math
 \sup |v_j|\lesssim U=N^{-(1+\max(1,s))/2},\qquad
 \sup_{i<j}|u_i-u_j|/d_{j-i}\lesssim N^{-s/2}+U.          \tag{10}
```
For $`s\ge1`$ the first bound follows by telescoping as in (5), and
the second follows for all $`s`$ from individual nearest differences
$`O(N^{-(s+2)/2})`$ and the chord bound. For $`0<s<1`$ and
$`1\le l\le N/2`$, summing over $`1\le j\le N/(2l)`$ gives
$`D_l\gtrsim Nl^{1+s}`$ using $`1-\cos(l\theta_j)\gtrsim(lj/N)^2`$.
With Fourier coefficients normalized by $`1/N`$ and
$`Q=N\sum_l(\lambda+D_l)|\widehat v_l|^2`$, Cauchy–Schwarz and
$`\sum_{l\ge1}l^{-1-s}<\infty`$ give the first bound. The last estimate
of (5) still holds with the changed exponent.

## Scales and the satellite template

Take $`W`$ as in Section 4 with $`V_s`$ in the integral. Its average part
per site has expansion $`\sum a_j^2 r^{-s-2j}/s`$ with coefficients
from $`(1-z)^{-s/2}`$. In particular $`W''\ge\lambda`$.
Write $`R=1+g`$ for its minimum. As $`g\downarrow0`$, the negative first
derivative of the average is comparable to $`g^{-s}`$. This follows by
integrating $`(r-\cos t)|r-e^{it}|^{-s-2}`$ on $`|t|\le g`$ for the
lower bound and integrating $`C_s(g+|t|)^{-s-1}`$ on $`[-\pi,\pi]`$ for
the upper bound. At infinity the derivative tends to zero. Thus
```math
 g\asymp
 \begin{cases}
 1 &s<1,\\ 1/\log N &s=1,\\ N^{-(s-1)/s} &s>1.
 \end{cases}
```
Further, $`T=W''(R)\asymp Ng^{-s-1}`$ and $`|W'''|\lesssim Ng^{-s-2}`$
within $`g/2`$ of $`R`$. For the upper estimates integrate the absolute
derivative bounds $`C_s(g+|t|)^{-s-j}`$ of orders $`j=2,3`$. For the lower
estimate when $`g\to0`$, the positive second derivative of the average
is decreasing by the series. Compare the negative first derivatives
at $`1+g`$ and $`1+Cg`$ with fixed $`C`$ so large that the latter is at most
half the former. The resulting secant bound suffices. When $`g\asymp1`$
use $`\lambda`$.

Set $`h=T^{-1/(s+2)}`$, $`\sigma=T^{-1/2}`$, so $`h/g\to0`$. For each cluster
of size $`t`$ first choose the ordered minimizer of
```math
 \frac12\sum X_i^2+\sum_{i<j} V_s(|X_i-X_j|).
```
It exists by coercivity and divergence at collisions and is unique by
strict convexity on the ordered chamber. We use a slight adjustment
$`X^{(N)}\to X`$ to ensure **exact** radial stationarity for the averaged
problem. Replace $`X_i^2/2`$ in the preceding objective by
$`h^s[W(R+h X_i)-W(R)]`$. This converges in $`C^2`$ on bounded sets by
the derivative bounds and $`h/g\to0`$. Minimize on a small closed ball
around $`X`$ inside the chamber. The unique minimum is interior for large
$`N`$ and converges to $`X`$ by compactness and uniqueness. Undoing the
rescaling proves stationarity at the radii $`R+hX_i^{(N)}`$.

Use (7) with these lists. The analogue of (8) has parallel coefficient
$`s+1`$ and denominator $`|X_i-X_j|^{s+2}`$ with the limiting lists.
It has a fixed spectral gap on the given subspace by positivity of the
weights. In any ball $`\|z\|\le2B`$ with $`\sigma B=o(h)`$ the averaged
terms and internal pair terms have zero gradient at zero and Hessian
converging uniformly to this form. Indeed $`W''/T=1+O(h/g)`$ and
$`W'/(rT)=O(h)`$, the radial frame varies by $`O(\sigma B)`$, and
$`\sigma^2=h^{s+2}`$ cancels the scale of the pair Hessian.

## Perturbations and the angular boundary

For transparent power comparisons, use
```math
 a=\max(0,(s-1)/s),\quad d=sa,\quad b=(1+(s+1)a)/(s+2).
```
Then $`b>a`$, $`g=N^{-a+o(1)}`$, $`h=N^{-b+o(1)}`$,
$`\sigma=N^{-b(s+2)/2+o(1)}`$, $`U=N^{-1-d/2}`$.
Choose a sufficiently small fixed $`\epsilon>0`$ and put
```math
 B=N^{d/2+\epsilon},\qquad \delta=N^{-a-3\epsilon/s}.
```
At $`\epsilon=0`$ the following needed inequalities are strict in
powers of $`N`$ and hence persist for sufficiently small $`\epsilon>0`$, giving
```math
 B(N^{-s/2}+U)=o(1),\quad UB=o(g),\quad
 \sigma B=o(h),\quad h=o(\delta).
```
For instance $`d<s`$, $`a<1`$ and $`sb>d`$. The inner Hessian change is
$`o(1)`$ by (10) and the weighted squared-difference bound, as in Section 5.

For the regular core the sum minus $`N`$ times the average, differentiated
$`j=0,1,2`$ times in one satellite, is $`O(g^{-s-j})`$. Use the integral
of the absolute angular derivative as the quadrature error, obtained
by integrating on each cell and applying the fundamental theorem of
calculus. It is bounded by the integral of $`C_s(g+|t|)^{-s-j-1}`$
with the satellite angle as origin. For the change on deforming the
core we use $`\sum_i |q_i-q_{\rm sat}|^{-s-j}\lesssim Ng^{1-s-j}`$
for $`j=1,2,3`$ over core bodies. Indeed undeformed distances are
comparable to $`g+|t|`$ for circular angular offset $`t`$, and deformation
is $`o(g)`$. Sum over intervals of angular length $`g`$ containing
$`O(Ng)`$ sites apiece and use $`s+j>1`$.

Consequently the gradient at zero from all remaining terms is bounded
by a constant times
```math
 \sigma g^{-s-1} + NUg^{-s} + \sigma\delta^{-s-1},
```
and the Hessian error from those terms by
```math
 \sigma^2 g^{-s-2}
 + N(U^2+U\sigma)g^{-s-1}
 + NUB\sigma^2 g^{-s-2}
 + \sigma^2\delta^{-s-2}.
```
These are the quadrature, deformation and between-cluster bounds of
Section 5 with the new derivative exponents. In particular the pure
satellite block of the deformation term uses the third derivative
times the core displacement. The gradient is $`o(B)`$ and the Hessian
bound is $`o(1)`$. To verify the powers, $`NUg^{-s}=N^{d/2+o(1)}`$.
At $`\epsilon=0`$ the other two gradient exponents minus $`d/2`$ equal
$`-(s+2)(b-a)/2`$. The quadrature and between-cluster Hessian exponents
are $`-(s+2)(b-a)`$. The two exponents in the mixed and core terms
$`N(U^2+U\sigma)g^{-s-1}`$ are $`a-1`$ and $`(a-1)/2`$ respectively,
and the pure satellite deformation exponent is $`a-1`$.
All strict margins persist.

At zero the quadrature value error is $`O(g^{-s})`$, while the boundary
cost from a pair across a gap $`\delta`$ is at least a positive constant
times $`\delta^{-s}=N^{d+3\epsilon}`$. This dominates $`B^2`$, the quadrature
error and the $`O(1)`$ between-cluster cost of uniform spacing. Section 2
applies with fixed $`c>0`$. The arguments of Sections 6–7 now prove
Theorem 2, with scaling factor $`\lambda^{1/(s+2)}`$.
