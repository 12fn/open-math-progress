# A lower bound at large order

**Theorem 5.** For all sufficiently large $`k`$, a planar Newtonian
central configuration of at most four concentric regular $`k`$-gons with
equal unit masses, with or without one unit mass at the center, has
a reflection. Thus at least **five** rings are necessary for exact $`C_k`$
at large order. This argument gives no numerical threshold. At orders
5 and 6, four rings do suffice by [Theorem 3](certificates.md).

The proof proceeds by subsequences. Suppose there is a sequence without
mirrors with $`k\to\infty`$. Pass to a subsequence with fixed number
$`m\le4`$ of rings and fixed center flag $`c`$. Scale the maximum radius
to 1 and denote the multiplier by $`\lambda`$. Use $`r_i`$ for the radii
and $`\phi_i`$ for $`k`$ times the angles of representatives, taken modulo
$`2\pi`$. Throughout we can pass to further subsequences to take limits
of finitely many quantities in compact spaces, allowing infinite limits
for nonnegative quantities.

## 1. No closer than the polygon scale

Write $`R_i`$ for individual noncentral body radii in this paragraph.
There is a constant along our subsequence such that every distance
between noncentral bodies is at least a positive constant times
$`\max(R_i,R_j)/k`$. Otherwise let the smallest relative distance be
$`e=o(1/k)`$ and fix a realizing pair, with one point $`q`$ of radius $`r`$
equal to the larger radius. Form the group at bounded distance from
$`q`$ in units of $`re`$. There is at most one such point per ring, because
adjacent distances on rings at radius comparable to $`r`$ are at least
a constant times $`r/k`$. More precisely, pass to a subsequence for the
scaled nearest distance to each ring and include its nearest site if
the scaled distance stays bounded. The group has at least two sites,
and their positions relative to $`q`$ in these units converge after
subselection to distinct limits by minimality of $`e`$.

In the force equations multiply by $`(re)^2`$. External forces then vanish
in the limit. For a ring outside $`[r/2,2r]`$ use $`O(k/r^2)`$ before
rescaling. For a comparable ring, apart from its nearest angular site
to $`q`$, use the bound $`O(k^2/r^2)`$ obtained by summing the inverse
squares of angular separations of order $`j/k`$. These bounds hold at
each group member since their displacement from $`q`$ is $`O(re)`$.
An omitted nearest site outside the group is at distance $`\gg re`$
with ratio tending to infinity. The central body also contributes
negligibly. Summing the scaled equations over the group cancels
internal forces and shows $`\lambda r^3 e^2\to0`$ since the sites are
all within $`o(r)`$ of $`q`$. Thus the limiting distinct sites have
zero internal forces, impossible by taking the sum of the position
dot products with the forces, which gives a positive sum of reciprocal
distances.

Let $`S=\frac12\sum_{j=1}^{k-1}(2\sin(\pi j/k))^{-1} \sim k\log k/(2\pi)`$. The asymptotic follows by subtracting the
endpoint harmonic terms, with bounded remainder per summand.
The radii are bounded below away from zero and $`\lambda\asymp S`$.
To see this, take limiting radii and sum the position dot products
of the equations over the rings with positive limiting radii. Divide
by $`k`$. Internal pairs contribute their reciprocal distances divided
by $`k`$, totaling $`O(k\log k)`$ by separation and summation over angular
steps, and at least $`S`$ from the outer ring. Interactions with bodies
tending to the origin contribute $`O(k)`$. Hence the multiplier estimate.
Now sum over **all** sites. If the smallest radius tended to zero,
its own ring's contribution $`S/r_{\min}`$ alone would contradict
$`\lambda\sum_i r_i^2=O(S)`$.

## 2. Groups on the logarithmic radial scale

Group rings when $`k|\log(r_i/r_j)|`$ stays bounded, taking subsequences
so that all other such distances diverge. This is an equivalence relation.
In a group of size $`p`$ write the radii as
```math
 r_i=R\exp(x_i/k),\qquad \sum x_i=0,
```
with $`R`$ their geometric mean. The $`x_i`$ and phases have limits after
subselection. In the limit all $`x_i`$ are zero and the phases are equally
spaced.

Here is the force calculation. At a site use radial and tangent axes,
multiply the force by $`R^2/k^2`$ and unwrap the angular differences.
A site on ring $`j`$ in the group contributes in the limit
```math
 \frac{(x_i-x_j,\ \phi_i-\phi_j+2\pi n)}
 {[(x_i-x_j)^2+(\phi_i-\phi_j+2\pi n)^2]^{3/2}},\qquad n\in\mathbb Z,
```
using limiting coordinates and omitting the same site. There are no
collisions by Section 1. Represent angular differences in $`[-\pi,\pi]`$
before scaling. The tail is bounded by a constant times
$`\sum_{|n|>M} n^{-2}`$ by the chord bound. For other groups each fixed
term tends to zero, with the same tail bound. Confinement and the
optional center disappear at this scale. A site of maximum limiting
$`x_i`$ would have strictly positive radial component if any $`x_j`$
were smaller, proving equality. For the phases, in a fixed lifted
cyclic order of span less than $`2\pi`$, the limiting angular forces
are negatives of the gradient of a sum of strictly convex functions
of pair differences. Use for $`0<t<2\pi`$ the function
```math
 |t|^{-1}+\sum_{n\ne0}\left(|t+2\pi n|^{-1}-|2\pi n|^{-1}\right).
```
The differentiated series converge locally uniformly and the second
derivative is strictly positive. Thus modulo translation there is
at most one critical point in that order. Equal spacing works by
opposite-term cancellation.

We also need the relative spacings when the ordered sizes are $`1,2,1`$.
First, any two groups with the same limiting radius have log gap
at least a constant times $`1/\log k`$ for large $`k`$.
For a cut between groups, sum the position dot products over all rings
inside the cut and divide by $`k`$. For a cross pair from inside to
outside the summand before division is
```math
 \frac1{2d}-\frac{r_{\rm out}^2-r_{\rm in}^2}{2d^3},
 \qquad d=|q_{\rm in}-q_{\rm out}|.
```
Since the left side of the summed equations is nonnegative and all
positive contributions together are $`O(S)`$ after division (by the
full virial identity), the sum of magnitudes of these negative terms
after division is $`O(S)`$. If two rings across the cut have log gap
$`g\to0`$ with $`kg\to\infty`$, each inner site sees at least a constant
times $`kg`$ sites at distances $`O(g)`$ on the other ring, and
$`r_{\rm out}^2-r_{\rm in}^2\asymp g`$. This yields $`k/g=O(S)`$ as claimed.
The same bound applies to group means since the within-group log
differences are $`O(1/k)`$.

Consequently the cross potential of distinct groups divided by $`k`$
is $`o(S)`$, by summing $`O((g+j/k)^{-1})`$ per representative, at most
$`O(k(1+\log\log k))`$. Within a group of size $`p`$ and limiting radius
$`r`$ the internal potential divided by $`kS`$ tends to $`p^2/r`$. Indeed
the sites are relative $`o(1)`$ perturbations in all chord lengths
of a regular $`pk`$-gon at the group mean radius, by the scaled limits
just proved and the minimum chord bound. Apply the formula for $`S`$
with $`pk`$ sites. For a consecutive block of all groups sharing one
limiting radius $`r`$, let $`\Lambda=\lim\lambda/S`$ after subselection.
Taking the virial sum over that block gives
```math
 \Lambda r^3=\frac{\sum p_i^2}{\sum p_i}.
```
Other limiting radii contribute only $`O(k)`$ after division by $`k`$.
For any initial segment of the block the corresponding ratio on the
right is at least $`\Lambda r^3`$, since the cross terms to the remaining
groups in the block are bounded above by half their potential.
Thus for sizes $`1,2,1`$ the first group must have a strictly smaller
limiting radius than the second (the initial 1 excludes a shared limit).
The second and third must have the same limit, since otherwise the
successive ratios 2 and 1 contradict increasing radii. The scaled log gaps
$`A,B`$ from the middle to the inner and outer groups therefore satisfy
$`A\asymp k`$, $`B=o(k)`$ and $`B\to\infty`$.

## 3. Uniform elimination of internal coordinates

Use the energy (3) divided by $`k^2`$, including the optional center
and now with multiplier $`\lambda`$ from this sequence. In each group fix
the geometric mean radius, and use angles
```math
 \phi_j=\alpha+2\pi j/p+y_j,\quad 0\le j<p,\qquad \sum y_j=0.
```
The choice of a first label is arbitrary. The true internal variables
$`z=(x,y)`$ of all groups tend to zero. We hold the mean phases $`\alpha`$
free. In the normalized energy two distinct rings interact by
```math
 \frac1k\sum_{j=0}^{k-1}
 |r-r'\exp(i(\phi-\phi'+2\pi j)/k)|^{-1}.                  \tag{12}
```
Take as background $`E_0(z)`$ all terms except the nonconstant angular
Fourier harmonics of (12) **between distinct groups**. Its gradient
at zero in the internal variables vanishes by cyclic permutation
within each group. Its internal Hessian is uniformly invertible at zero.

For details, within a group (12), differentiated in $`x,y`$ at least once,
converges with all fixed positive orders of derivatives on a small
neighborhood to the differentiated strip sum of inverse distances
from Section 2 multiplied by $`1/r`$ for limiting group radius $`r`$.
Indeed each displacement derivative of order $`a`$ costs $`O(k^{-a})`$
and the chord is bounded below by $`c_0(1+|n|)/k`$ for distinct rings
near the template, using centered step indices. The chain rule for
order $`a\ge1`$ gives a summable bound $`C_a(1+|n|)^{-1-a}`$ after division
by $`k`$ (use $`1+|n|\le 2k`$ for lower derivative terms). This also
proves the leading derivative limits by termwise rescaling. Between
groups the derivatives tend to zero by the same estimate with diverging
scaled radial distance, uniformly in the phases, hence also after
angular averaging. The one-ring terms are
$`(\lambda r_i^2/2+(S+c)/r_i)/k`$, whose positive-order $`x`$ derivatives
are $`O(\log k/k)`$. At the template the limiting internal Hessian
on each group is the sum over ring pairs and images of
```math
 \frac{-(\Delta x)^2+2(\Delta y)^2}{r\,|2\pi(i-j)/p+2\pi n|^3}
```
on variations, with $`\Delta`$ denoting the difference of the two
variations. This has a strict gap on the two mean-free subspaces.
There are no internal variables for singletons.

For two different groups write $`D=k|\log(R/R')|\to\infty`$ and
$`F_n(D)=e^{-nD}/\sqrt{nD}`$ for $`n\ge1`$. For one ring pair at the
template the coefficient of $`\cos(n(\phi-\phi'))`$ in (12) is
```math
 C_n=\frac{2}{R_{\rm large}}e^{-nD}
       \sum_{j\ge0}a_j a_{j+nk}e^{-2jD/k},
 \qquad a_j=4^{-j}\binom{2j}{j}.                           \tag{13}
```
This follows by the two binomial expansions used in Section 4 of
proof.md and discrete averaging. Uniformly for $`D\to\infty`$, $`D=O(k)`$,
$`C_n\asymp F_n(D)`$. Indeed $`a_j\asymp(j+1)^{-1/2}`$ by Stirling's
formula. Bound the second factor by $`C/\sqrt{nk}`$ and sum
$`(j+1)^{-1/2}e^{-2jD/k}`$, comparable to $`\sqrt{k/D}`$ by integral
comparison (constants may depend on the upper bound on $`D/k`$).
For a lower bound restrict to $`0\le j\le k/D`$.
For nearby internal coordinates the same formula uses
$`D+O(\|z\|)`$ and perturbed radii. A fixed number of differentiations
costs at most fixed powers of $`1+n+j/k`$ in the summand, so harmonics
$`n\ge l`$ together have norm $`O(F_l(D))`$ for fixed $`l`$ in any fixed
$`C^a`$ norm on a fixed small neighborhood in internal and phase
coordinates. Indeed powers of $`j/k`$ are absorbed by half the
$`j`$-exponential, and the tail in $`n`$ is geometric with ratio at most
$`e^{-D+O(1)}`$ before polynomial factors.


Here are details of the reduction in the presence of several different
exponential scales. Denote the oscillatory interactions by $`V_e`$, one
per group pair $`e`$, of size $`f_e=F_1(D_e)`$ in all the above fixed norms.
For any subset of these terms and multipliers $`t_e\in[0,1]`$, solve the
internal stationarity equations of $`E_0+\sum t_e V_e`$ near zero.
There is a unique solution there with $`z=O(\sum t_e f_e)`$ uniformly
in the phases. Indeed use the inverse of $`E_0''(0)`$ in the fixed-point
map $`z\mapsto z-E_0''(0)^{-1}\partial_z E`$. Uniform third derivative
bounds and the gap give Lipschitz constant at most $`1/2`$ on a fixed
small ball, into which the map takes the center with displacement
$`o(1)`$. The same proof applies on a fixed small neighborhood of zero
in the parameters $`t_e f_e`$ multiplying $`V_e/f_e`$. Thus implicit
differentiation gives uniform bounds through any fixed order in these
parameters and phases for the solution and for the stationary value
after subtracting $`E_0(0)`$. Explicitly, each further derivative of
the stationarity equation is solved using the same bounded Hessian
inverse, applied to products of already bounded lower derivatives and
bounded energy derivatives. We write the resulting function of phases
as the reduced energy. Its phase derivatives at the actual positions
vanish since the actual internal coordinates are small and stationary.

Up to a constant, the reduced energy with a single edge is
$`V_e(0)+O(f_e^2)`$ in $`C^2`$ of phases by Taylor expansion in the
parameter. With several edges, the difference from the sum of their
single-edge changes is $`O(\sum_{e<e'} f_e f_{e'})`$ in $`C^2`$, by
integrating mixed parameter derivatives (add one edge at a time and
compare its increment with its increment from zero). At the template,
summing the phases of the regular groups of sizes $`p,q`$ kills all
harmonics except multiples of $`\ell=\operatorname{lcm}(p,q)`$, multiplying
those retained by $`pq`$.

For all subsets the reduced energy is invariant under common phase
translation, reflection of all phases and independent shifts
$`\alpha_i\mapsto\alpha_i+2\pi/p_i`$. Indeed the shifts are realized by
reindexing the group, and reflection by reversing the indices and
negating the $`y`$ displacements. These operations respect the internal
equations, and uniqueness transports their solution. If the mean phases
satisfy
```math
 2\alpha_i=\beta\pmod{2\pi/p_i}\quad\text{for all groups }i,       \tag{14}
```
reflection acting by $`\phi\mapsto\beta-\phi`$ preserves the full ring
configuration by the same uniqueness. This is a physical axis of
angle $`\beta/(2k)`$. The reduced gradient vanishes at every such phase
point by the reflection invariance.

## 4. All partitions of at most four rings

We use a simple observation repeatedly. In independent relative phase
coordinates $`t_i`$, suppose each energy derivative divided by a positive
scale specific to that coordinate equals
$`-\sin(l_i t_i)+o(1)`$ in $`C^1`$ on the torus, for fixed positive
integers $`l_i`$. If the grid $`l_i t_i\in\pi\mathbb Z`$ is already critical,
then these are all the critical points for large $`k`$. Indeed every
zero must approach the grid by compactness. In a small box about each
grid point the derivative matrix is uniformly close to the invertible
diagonal matrix there for the limiting map. Integration on the segment
from the grid point therefore excludes any second zero.

* **One group.** Internal uniqueness gives the regular group, with a
  mirror.
* **All singletons.** Take successive phase differences ordered radially.
  The leading term on each neighboring edge is $`C_1\cos t_i`$.
  Any nonneighbor term differentiating in $`t_i`$ spans that gap plus
  at least one other diverging scaled gap. Its $`C^2`$ norm is therefore
  $`o(F_1(D_i))`$. The grid with each difference in $`\pi\mathbb Z`$
  satisfies (14), so the observation applies.
* **Two groups, at least one nonsingleton.** For $`\ell=2`$ the term
  $`pq C_2\cos(2t)`$ dominates up to an additive constant because
  $`F_1^2=o(F_2)`$ and $`F_3=o(F_2)`$. The remaining case has sizes
  3 and 1. Here the quadratic correction from harmonic 1 alone could
  exceed $`F_3`$. It is constant in $`t`$. To see this, introduce a
  parameter for that harmonic alone. The quadratic coefficient is
  $`-\tfrac12 \partial_z V_1(0)^\top E_0''(0)^{-1}\partial_z V_1(0)`$,
  where $`V_1`$ here denotes the first harmonic. This follows by
  differentiating the stationary value twice. It has frequencies
  at most 2, and reindexing the triple makes it periodic by $`2\pi/3`$,
  forcing constancy. The other quadratic terms and the cubic remainder
  are $`O(F_1 F_2+F_1^3)=o(F_3)`$ in $`C^2`$ by the parameter estimates.
  Thus the leading phase term is $`3 C_3\cos(3t)`$. In both cases
  $`t\in(\pi/\ell)\mathbb Z`$ is exactly the grid for (14), since
  $`2\pi/p`$ and $`2\pi/q`$ generate $`(2\pi/\ell)\mathbb Z`$. The observation
  gives a mirror.
* **A double at one end and two singletons.** Start at the double,
  and denote successive gaps by $`A,B`$ in scaled log radius (positive
  lengths, in either radial direction), with successive phase differences
  $`t,u`$. The edge of length $`B`$ involves no internal variables, so is
  simply additive. The edge of length $`A`$ by itself contributes
  $`2 C_2(A)\cos(2t)+o(F_2(A))`$ up to a constant, depending only on $`t`$.
  Here $`C_n(D)`$ denotes (13) with the radii of the indicated edge.
  The direct change from the long edge at the template is $`O(F_2(A+B))`$
  by cancellation. Its remaining effect is
  $`O(F_1(A+B)^2+F_1(A)F_1(A+B))`$ by the parameter estimates. These
  bounds are $`o(F_2(A))`$ and $`o(F_1(B))`$, since both gaps diverge.
  Together with $`C_1(B)\cos u+o(F_1(B))`$ from the two singletons,
  this gives the observation's hypotheses with grid $`2t,u\in\pi\mathbb Z`$.
  This satisfies (14).
* **The double in the middle.** Use $`A,B`$ from Section 2 and let $`t`$
  be the outer phase minus the double's phase, $`u`$ the inner minus
  outer phase. Again the singleton interaction is simply additive.
  Its term $`C_1(A+B)\cos u+o(F_1(A+B))`$ and the double-outer term
  $`2 C_2(B)\cos(2t)+o(F_2(B))`$ depend separately on $`u,t`$.
  The remaining single-edge term is $`O(F_2(A))`$ including the quadratic
  error, and the mixed error is $`O(F_1(A)F_1(B))`$. Both are
  $`o(F_1(A+B))`$ since $`A\asymp k`$, $`B=o(k)`$ and
  $`\sqrt{(A+B)/(AB)}\to0`$. Also $`F_1(A+B)=o(F_2(B))`$.
  Thus again $`2t,u\in\pi\mathbb Z`$, giving (14).

All energy errors here are in $`C^2`$, and each leading derivative has
positive scale comparable to the indicated $`F_l`$ by (13). Every case
contradicts the assumed lack of reflections, which proves Theorem 5.
