# Cyclic central configurations from a polygon and outer clusters

## 1. Main result

**Theorem 1.** Let $`k\ge2`$, let $`N`$ be a multiple of $`k`$, and suppose
```math
 L=\log N\ge 10000.
```
Choose a nonempty cyclic word $`w`$ on $`\{1,2,3\}`$ with letter sum $`p`$.
Suppose $`P=kp\le N^{1/16}`$. There exists a planar Newtonian central
configuration of $`N+P`$ distinct unit masses invariant under rotation by
$`2\pi/k`$. The outermost $`P`$ bodies can be grouped intrinsically into
clusters whose sizes in cyclic order read $`w`$ repeated $`k`$ times.
If $`w`$ is primitive (no shorter period) and its reversal is not a cyclic
shift of $`w`$, the **full** symmetry group is $`C_k`$. There are $`m=N/k+p`$
orbits of size $`k`$ and no central body.

Taking $`w=123`$ proves existence for **every** $`k\ge2`$,
indeed for every integer $`m`$ with
```math
 k(m-6)\ge\max\{\exp(10000),(6k)^{16}\}.
```
For this word alone, [smaller thresholds](threshold.md) also work.
The large constants keep the estimates elementary. The argument is
analytic and uses no genericity hypothesis. An optional scalar check
appears below. Section 8 gives a multiplicity bound and a two-ring
obstruction. See [few-rings.md](few-rings.md) for a stronger asymptotic
obstruction, [powers.md](powers.md) and [vortices.md](vortices.md) for
other potentials, and [certificates.md](certificates.md) for much
smaller interval-certified examples.

### Idea

We let a large inner polygon deform under the attraction of a small number
of outer bodies. First replace the field felt by an outer body by the circular
average for a perfectly regular polygon. Including the quadratic term that
fixes scale, this averaged potential has a strictly convex radial well just
outside the polygon. Within a small group the bodies can line up radially,
balancing their mutual repulsion in the energy against the well. Such a
chain is unstable to transverse displacements in the energy minimization
problem. We maximize in those directions and in the negative directions
of the polygon. We minimize in the remaining directions, including
the angles between chains. A shrinking lower bound on angular gaps keeps
all estimates uniform. Direct repulsion rules out equality at this bound.

## 2. A saddle argument

Here is the finite-dimensional principle used below. All norms are Euclidean,
possibly with an assigned inner product. Let $`a`$ run over a compact region
in a smooth manifold and $`z=z_++z_-`$ belong to an orthogonal splitting,
with $`\|z_\pm\|\le B`$. Assume $`E(a,z)`$ is smooth on a neighborhood.
Suppose a symmetric form $`H`$ has zero mixed block, $`H_{++}\ge c I`$,
$`H_{--}\le-c I`$ for $`c>0`$, and
```math
 \|\partial_z E(a,0)\|\le cB/100,\qquad
 \|\partial^2_z E(a,z)-H\|\le c/100.                 \tag{1}
```
Norms on derivatives are operator norms. Assume
```math
 \min_{a\text{ on boundary}}E(a,0)>
 \min_a E(a,0)+cB^2/10.                             \tag{2}
```
An empty boundary is allowed. There is an interior critical point.

Indeed, for each $`(a,z_+)`$ maximize over the negative ball. The maximum
is unique by strict concavity. The gradient in $`z_-`$ at $`z_-=0`$ is at most
$`2cB/100`$ by integrating the mixed block, so ascent points inward at the
negative boundary. The maximizer is interior and depends smoothly on the
parameters by the implicit function theorem. Minimize the resulting smooth
function on the remaining compact set. At $`z_+=0`$ it is at most
$`E(a,0)+cB^2/100`$, by concavity and (1). Everywhere it is at least
```math
 E(a,z_+,0)\ge E(a,0)-cB\|z_+\|/100+0.49c\|z_+\|^2.
```
These bounds exclude both boundaries. Differentiation at the minimum
gives the claim because the eliminated gradient vanishes.

## 3. The inner polygon

Put $`\theta_j=2\pi j/N`$ for $`0\le j<N`$, $`d_j=2\sin(\pi j/N)`$ for
$`1\le j<N`$, and $`\lambda=\frac12\sum_{j=1}^{N-1} d_j^{-1}`$.
Our energy for all the bodies is
```math
 E=\frac{\lambda}{2}\sum |q_i|^2+\sum_{i<j}|q_i-q_j|^{-1}.    \tag{3}
```
At $`q_j=e^{i\theta_j}`$ the inner-only energy is stationary, by summing
radial projections and cancelling opposite tangential components. We have
$`NL/8\le\lambda\le NL/2`$. For the lower bound use $`d_j\le 2\pi j/N`$
up to $`\lfloor(N-1)/2\rfloor`$ and pair the ends. For the upper bound
use $`d_j\ge4j/N`$ up to $`N/2`$ and $`1+\log N`$ for the harmonic sum.

Write the deformed polygon as $`q_j=e^{i\theta_j}(1+v_j)`$ with
$`v_j=x_j+i y_j`$, $`v_{j+N/k}=v_j`$ and $`\sum y_j=0`$. The latter condition
fixes rotation. Use the squared norm
```math
 Q(v)=\lambda\sum |v_j|^2+
 \sum_{i<j}d_{j-i}^{-3}|v_i-v_j|^2.                     \tag{4}
```
If $`u_j=e^{i\theta_j}v_j`$, then
```math
 \max |v_j|\le 30 Q(v)^{1/2}/N,\quad
 \max_{i<j}\frac{|u_i-u_j|}{d_{j-i}}\le 30 Q(v)^{1/2}/\sqrt N,
 \quad \sum_{i<j}d_{j-i}^{-3}|u_i-u_j|^2\le 6Q(v).         \tag{5}
```
In fact the sum of squared nearest differences is at most
$`(2\pi/N)^3 Q`$. From a site of at most root mean square size telescope
along at most $`N`$ edges and use Cauchy–Schwarz. For sites $`b\le N/2`$
steps apart, telescope over $`b`$ edges and divide by $`4b/N`$, adding the
frame rotation contribution $`\max |v_j|`$. The last inequality follows
from $`|u_i-u_j|\le |v_i-v_j|+d_{j-i}|v_j|`$ and the definition of $`\lambda`$.

### Spectral gap

The inner Hessian $`H_0`$ at zero, relative to $`Q`$, has all eigenvalues
of absolute value at least $`1/10`$ on this slice. Define
```math
 D_l=\sum_{j=1}^{N-1}d_j^{-3}(1-\cos(l\theta_j)).
```
In particular $`D_1=\lambda`$. The $`D_l`$ increase weakly up to
$`\lfloor N/2\rfloor`$, also with exponent $`3`$ replaced by any $`b>0`$.
Indeed represent $`d^{-b}`$ as the positive integral of $`e^{-t d^2}`$ against
$`t^{b/2-1}\,dt/\Gamma(b/2)`$ by substitution in the gamma integral.
The discrete Fourier coefficients
```math
 A_l(t)=N^{-1}\sum_{j=0}^{N-1}e^{-t(2-2\cos\theta_j)}\cos(l\theta_j)
```
satisfy $`A'_l=A_{l-1}-2A_l+A_{l+1}`$ on the cycle with initial mass one
at zero, and $`A_{-l}=A_l`$. Put $`M=\lfloor N/2\rfloor`$. The differences
$`A_l-A_{l+1}`$ for $`0\le l<M`$ satisfy the same system with left ghost
value minus the first difference and right ghost value zero for odd $`N`$,
minus the last difference for even $`N`$. The matrix has nonnegative
off-diagonal entries, so its exponential is entrywise nonnegative
(add a scalar identity first and use the exponential series). The differences
start nonnegative. Integration of $`N(A_0-A_l)`$ proves the assertion.
Now
```math
 D_2=4\lambda-\tfrac12\sum_{j=1}^{N-1}d_j\ge 4\lambda-N,
```
so $`D_l\ge 3.9\lambda`$ for $`2\le l\le N-2`$.

In the separate real radial and tangential coordinates, the Fourier
diagonal blocks of $`H_0`$ have symbols
```math
 \begin{split}
 H_{xx}(l)&=3\lambda-\sum_{j>0}d_j^{-3}(1+b_j^2)(1-\cos(l\theta_j)),\\
 H_{yy}(l)&=\sum_{j>0}d_j^{-3}(2-b_j^2)(1-\cos(l\theta_j)),
 \qquad b_j=d_j/2.
 \end{split}                                                   \tag{6}
```
Indeed the Hessian of $`|z|^{-1}`$ on a vector is $`|z|^{-3}`$ times twice
the squared parallel component minus the squared perpendicular component.
For a pair with angular difference $`2t`$, the chord is tangential at the
mid-angle. The displacement difference has components
$`\cos t\,(y_i-y_j)+\sin t\,(x_i+x_j)`$ along this tangent and
$`\cos t\,(x_i-x_j)-\sin t\,(y_i+y_j)`$ along the radius, taking
$`2t=\theta_i-\theta_j`$. Summing the two squares with their respective
coefficients gives (6) by orthogonality of the finite Fourier basis.
In this basis $`Q`$ has symbol $`\lambda+D_l`$ in each coordinate.
Only multiples of $`k`$ occur. The constant radial mode has Hessian
$`3\lambda`$ and the constant tangent is removed. There is no coupling
of the constant to nonconstant modes by cyclic invariance in the local frames.
On the other modes the radial block is at most $`3\lambda-D_l`$ and the
tangent block at least $`D_l`$. Test the Hessian on $`v`$ against the isometry
that negates just its nonconstant radial part. The mixed terms cancel
and the result is at least $`Q(v)/10`$. This implies the claimed gap by
Cauchy–Schwarz. We use the eigenspaces of the full form including mixed terms.

## 4. A circular average and the outer chains

For $`r>1`$ let
```math
 W(r)=\lambda r^2/2+\frac{N}{2\pi}\int_{-\pi}^{\pi}|r-e^{it}|^{-1}dt.
```
The integral average is $`\sum_{j\ge0}a_j^2 r^{-1-2j}`$, where $`a_j`$
are the coefficients of $`(1-z)^{-1/2}`$. Expand the two conjugate factors
and integrate, with local uniform convergence of all derivatives for $`r>1`$.
Thus $`W''\ge\lambda`$. Write $`r=1+g`$, $`0<g\le1`$. The negative derivative
of the average is between $`1/(10g)`$ and $`1/g`$. Indeed its integrand is
$`(r-\cos t)/|r-e^{it}|^3`$. Since $`|r-e^{it}|^2=g^2+2r(1-\cos t)`$,
integrate the lower bound $`g/(g^2+2t^2)^{3/2}`$ on $`[-g,g]`$ to get
$`1/(\pi\sqrt3 g)`$
after averaging. For the upper bound integrate
$`(g^2+4t^2/\pi^2)^{-1}`$ over the real line and divide by $`2\pi`$.
Consequently the unique minimum $`R`$ satisfies
```math
 1/(10L)<R-1<10/L.
```
Set
```math
 T=W''(R),\qquad h=T^{-1/3},\qquad \sigma=T^{-1/2}=h^{3/2}.
```
Here $`T\ge N`$, and on $`|r-R|\le3h`$ one has
$`|W'''(r)|\le 10^8 NL^4`$. For this and later bounds, derivatives of
orders $`0,1,2,3`$ of $`|z|^{-1}`$ have operator norms at most
$`1,1,2,24`$ respectively times $`|z|^{-1-j}`$ for derivative order $`j`$,
by differentiation. The distance in the integral is at least $`1/(20L)`$.

For a letter $`t=1,2,3`$ use the respective lists of radial coordinates
```math
 X=(0),\quad (-4^{-1/3},4^{-1/3}),\quad
 (-(5/4)^{1/3},0,(5/4)^{1/3}).
```
In each case $`X_i=\sum_{j\ne i}(X_i-X_j)/|X_i-X_j|^3`$ by substitution.
Gaps are at least 1 and diameters less than 3. At angle $`\alpha`$ put
the satellites of this cluster at
```math
 q_i=e^{i\alpha}\big(R+h X_i+\sigma(\xi_i+i\eta_i)\big),\qquad
 \sum_{i\text{ in cluster}}\eta_i=0.                         \tag{7}
```
The imaginary unit in (7) multiplies the real tangent coordinate.
All copies repeat by rotation. The cluster angle is the argument of the
sum of its positions. Thus (7), including this angle, is a smooth
coordinate chart wherever that sum has positive radial component in the
chosen frame. In particular it does not constrain the tilt of a chain.

Our variable $`z`$ consists of $`v`$ and the $`(\xi,\eta)`$, with squared norm
```math
 \|z\|^2=Q(v)+\sum_{\text{all satellites}}(\xi_i^2+\eta_i^2).
```
We always sum over all copies, also on the symmetry subspace.
Add to $`H_0`$ one form per cluster,
```math
 \sum_i \xi_i^2+
 \sum_{i<j\text{ in cluster}}
 \frac{2(\xi_i-\xi_j)^2-(\eta_i-\eta_j)^2}{|X_i-X_j|^3}.       \tag{8}
```
This defines $`H`$. The radial part is at least the identity,
and on mean-free tangent coordinates the negative of the tangent part
is at least $`t/27`$ times the identity since
$`\sum_{i<j}(\eta_i-\eta_j)^2=t\sum_i\eta_i^2`$.
Hence we can take $`c=1/100`$ in the saddle argument, splitting $`H`$
spectrally. Repetition does not reduce the gap since (8) and the norm
are both multiplied by $`k`$.

## 5. Uniform estimates

Use
```math
 B=N^{1/10},\qquad \delta=N^{-11/50}.
```
The angular region consists of a free first angle on the circle, and
successive gaps in the word at least $`\delta`$ with sum $`2\pi/k`$, including
the gap to the rotated first angle. This compact region contains equal
gaps in its relative interior since the number of clusters is at most $`P`$.
In particular no endpoint is imposed on the common phase relative to
the inner polygon.

Take $`\|z\|\le 2B`$, which contains the product of balls in Section 2.
By (5), core sites move by at most $`60B/N`$, and changes of core chords
are at most $`60B/\sqrt N`$ times their lengths. Satellites have radii
within $`3h`$ of $`R`$, and their angles differ from their cluster angles
by at most $`4\sigma B`$. Distances from the core are at least $`1/(20L)`$,
intracluster distances at least $`h/2`$, and intercluster distances at
least $`\delta/3`$ by the chord inequality. These inequalities follow
from $`\sigma B/h\le N^{-1/15}`$, $`h\le N^{-1/3}`$ and the bounds on $`R`$.
All energies are smooth on a neighborhood.

We verify (1) with margins. Write $`G`$ for an upper bound on the first
derivative norm at $`z=0`$ and $`J`$ for an upper bound on the second
derivative error throughout this region. They are summed over the
following terms. The elementary inequality
```math
 10^{15} L^6\le N^{1/100}                                    \tag{9}
```
holds at $`L=10000`$ and thereafter by logarithmic differentiation.

* **Inner energy.** $`G=0`$. By the third derivative estimate on a chord
of length at least half its initial length, (5) gives
$`J\le 10^6 B/\sqrt N`$. Indeed multiply the relative change bound by
$`24\cdot 16`$ and then by 6 for the weighted sum of squared variations.

* **Averaged satellite terms.** Here take $`\sum W(|q_i|)`$ and the
within-cluster pair interactions, subtracting (8) at the Hessian level.
At the reference point the main radial forces $`Th X_i`$ and
$`-h^{-2}X_i`$ cancel. Taylor's bound per scaled coordinate is at most
$`2\cdot10^8 NL^4 h^2\sigma`$. The tangential force is zero. Thus
$`G\le10^9 P L^4 N^{-1/6}`$. For the Hessian of the well the two
coefficients in the instantaneous polar frame are $`W''(r)/T`$ and
$`W'(r)/(rT)`$. The first differs from 1 by at most $`3\cdot10^8 L^4 h`$,
and the second has absolute value at most $`6h`$ by integration.
Changing the radial projection back to the cluster frame costs at most
$`8\sigma B`$ in norm. The within-cluster Hessian equals its pair part
in (8) at zero since $`\sigma^2=h^3`$. Its change per pair is bounded by
$`24\cdot16\cdot4 B\sigma^3 h^{-4}`$ times the squared difference of the
test coordinates. As there are at most three sites per block, altogether
```math
 J\le 10^{10} L^4 h+10^5 B\sqrt h.
```

* **Deviation from the average.** First keep the core regular. For one
satellite the sum over core sites minus the integral times $`N`$ has
derivatives in its physical position of orders $`j=0,1,2`$ bounded by
$`10^9 L^{j+2}`$. Indeed a sum minus $`N`$ times an average on equally
spaced cells is bounded by $`2\pi`$ times the supremum of the angular
derivative, by integration on each cell. Apply the bounds for the
$`(j+1)`$st derivative at distance at least $`1/(20L)`$. Thus the value
error at zero is at most $`10^9 P L^2`$ and
```math
 G\le10^9 P L^3\sigma,\qquad J\le10^9 P L^4\sigma^2.
```

* **Deforming the core in the cross interactions.** Subtract the same
interactions at $`v=0`$. The difference vanishes there, and its first
derivative there is only in $`v`$, so $`G\le 30(20L)^2P`$ by (5).
For a unit test direction the core and satellite displacements are
bounded by $`30/N`$ and $`\sigma`$, respectively. The core-core and
mixed Hessian contributions to this difference have combined bound
$`2(20L)^3 NP((30/N)^2+60\sigma/N)`$. In the pure satellite block use
the change of the kernel Hessian along the core displacement, giving
$`24(20L)^4 NP(60B/N)\sigma^2`$. Thus one can use
```math
 J\le10^{10}P L^4(N^{-1}+\sigma+B\sigma^2).
```

* **Pairs from different clusters.** For any pair the test displacement
difference is at most $`2\sigma`$. Hence
```math
 G\le 20 P^2\sigma\delta^{-2},\qquad J\le 300P^2\sigma^2\delta^{-3}.
```

Substituting $`P\le N^{1/16}`$ and (9), the sum of $`G`$ is below $`10^{-4}B`$
and the sum of $`J`$ below $`10^{-4}`$. For example the powers of $`N`$ in
the last bounds before constants are $`0.065`$ and $`-0.215`$, and
$`P L^2`$ even multiplied by $`10^{15}`$ is at most $`N^{0.0725}`$.
This proves (1).

An optional check by integer and rational arithmetic is available as
`python3 checks/bounds.py`. It checks the scalar substitutions in the
bounds above and the boundary comparison below. For $`a<0`$, $`j\ge0`$
and $`j\le -10000a`$, the monomial $`L^j N^a`$ decreases for
$`L\ge10000`$. At that endpoint its exponential factor is at most
$`(10/27)^{\lfloor-10000a\rfloor}`$ by the first six terms of the
exponential series at 1. The checker uses this bound separately on
each positive term. It does not encode the analytic derivations.

## 6. The angular boundary and the equations

At $`z=0`$ the energy is a constant independent of the angles, plus the
between-cluster energy, plus an error of at most $`10^9 P L^2`$ by Section 5.
For uniformly spaced angles the between-cluster energy is at most $`P^3`$
by the chord bound. At a boundary at least one gap is $`\delta`$. Two
satellites across it are at distance at most $`2\delta+4h<3\delta`$.
All between-cluster interactions are positive. Hence the difference
between the minimum on the boundary and the minimum overall is at least
```math
 (3\delta)^{-1}-P^3-2\cdot10^9 P L^2>cB^2/10,
```
using (9), $`3/16<1/5<11/50`$. Thus (2) holds. Section 2 gives a critical
point in all our coordinates.

Here is why the full equations follow. On labelled points the rotation
by $`2\pi/k`$ together with the corresponding permutation fixes this
configuration. Its fixed space is precisely the space permitting an
arbitrary representative of every $`k`$-orbit, with the rotated copies
determined. Our coordinates give an open subset of the slice of this space
cut out by $`\sum y_j=0`$ on the core. For the satellite angles, a free
first angle and the gaps with their single sum constraint are local
coordinates for all cluster angles in one sector. The infinitesimal
common rotation changes $`\sum y_j`$ at rate $`\sum(1+x_j)>0`$ by (5).
The energy is rotation invariant, so its differential vanishes on the
whole fixed space. Its gradient belongs to that space by orthogonal
invariance under the rotation-permutation. Thus the gradient vanishes,
or equivalently
```math
 \sum_{j\ne i}\frac{q_i-q_j}{|q_i-q_j|^3}=\lambda q_i.
```
The center of mass is zero by the $`k`$-orbits. Multiplying all positions by
$`\lambda^{1/3}`$ gives multiplier 1. The scale was fixed in (3), and the
full Hessian on the position vector at a solution equals $`3\lambda`$
times that vector by homogeneity. The non-angular block on the slice is
invertible by (1).
The proof does not require the remaining angular critical point
to be isolated.

## 7. Exact symmetry

Every distance-preserving symmetry fixes the centroid, so it is orthogonal.
The $`P`$ satellites are separated in radius from all core bodies by
Sections 4–5. Among them, join consecutive angular positions with
circular gap less than $`\delta/2`$ (ties may be ordered arbitrarily).
Within a cluster the angular spread is at most $`8\sigma B<\delta/2`$,
and between clusters the gap exceeds $`\delta/2`$. This recovers exactly
the clusters, including singletons. Equivalently use connected components
under angular distance less than $`\delta/2`$. The argument of each cluster
sum recovers its angle.

A rotation preserving the set induces a cyclic shift of the repeated
word. Its action on the ordered cluster angles is faithful because even
one fixed angle forces the identity. If $`w`$ is primitive, at most $`k`$
shifts are possible, and the $`k`$ prescribed rotations already occur.
A reflection reverses cyclic order. If it preserves the repeated word,
reducing indices modulo the length of $`w`$ shows that the reversal of
$`w`$ is a shift of $`w`$. This is excluded. This proves Theorem 1.

## 8. Multiplicity and a lower bound on rings

For any integer $`b\ge0`$ take words
```math
 3,\ 1,\ A_1,\ldots,A_b,\ 2,\qquad A_j\in\{12,21\},
```
where each block is expanded into two letters. All have sum $`6+3b`$.
The unique 3 fixes the starting point and its two different neighbors
distinguish orientations. Thus the words are primitive, have no reversal
symmetry, and are pairwise distinct even allowing reversal and shifts.
For
```math
 N=k(m-6-3b)\ge e^{10000},\qquad k(6+3b)\le N^{1/16}
```
there are at least $`2^b`$ configurations with exact group $`C_k`$ up to
unlabelled similarities for the same $`m`$. Indeed $`P,N,\delta`$ are common,
and ordering by radius and using angular gaps works after any similarity
once the centroid is taken as origin. For fixed $`k`$ and sufficiently
large $`m`$ one may take $`b=\lfloor(km/2)^{1/16}/(6k)\rfloor`$.
This is a lower bound of $`\exp(\Omega_k(m^{1/16}))`$.

**At least three noncentral rings are necessary.** The two-polygon
twist restriction for Newtonian gravity is due to [Yu and Zhang, Theorem 1.8](https://arxiv.org/pdf/1110.3375#page=4). A central mass adds only radial forces, so the same exclusion follows from [Lemma 2.11](https://arxiv.org/pdf/1110.3375#page=9). See [prior work](PRIOR_WORK.md). We give
a short proof valid for pair potentials $`r^{-s}/s`$ for every $`s>0`$ and
$`-\log r`$, including a possible body at the center. One ring has mirrors.
For two regular $`k`$-gons of radii $`a,b>0`$ and relative angle $`\theta`$,
the only energy depending on this angle is $`k`$ times
```math
 \sum_{j=0}^{k-1} f(\cos(\theta+2\pi j/k)),\qquad
 f(x)=V\big(\sqrt{a^2+b^2-2abx}\big)
```
where $`V`$ is the pair potential. Each derivative of $`f`$ of positive
order is strictly positive for $`-1<x<1`$, by direct differentiation.
If $`\sin(k\theta)\ne0`$, the cosines are the $`k`$ distinct roots $`x_j`$
of $`T_k(x)-u`$, where $`T_k`$ is the Chebyshev polynomial and
$`u=\cos(k\theta)`$. The derivative of the sum with respect to $`u`$ is
```math
 \sum_j f'(x_j)/T_k'(x_j)
 =2^{1-k}\sum_j\frac{f'(x_j)}{\prod_{i\ne j}(x_j-x_i)}>0.
```
Indeed the last sum without its factor is the leading coefficient of
the degree-at-most-$`(k-1)`$ interpolant to $`f'`$ at the roots. Subtract
the interpolant and apply Rolle's theorem $`k-1`$ times to see that this
coefficient equals $`f^{(k)}(\xi)/(k-1)!`$ for some interior $`\xi`$.
An angular variation preserves the quadratic term, so stationarity
requires $`\sin(k\theta)=0`$. Then both polygons share a reflection axis.
This proves the bound, also when $`a=b`$ since the excluded endpoints
cause no problem at distinct interior roots.
