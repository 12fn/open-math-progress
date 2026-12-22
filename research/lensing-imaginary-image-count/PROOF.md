# Which imaginary images contribute far from a rational lens?

**Result (hand proof).** Shi's counts are eventually 2 and 4 for the rational and order-two simG profiles, respectively. For real rational lenses regular on the real line and bounded at infinity, every configuration of finite poles admits an exact count. Simple poles with distinct lower-half-plane real parts give the proposed equality. Even four simple poles can give only two images.

The counts 2 and 4 themselves were reported before. The [README](README.md) says by whom, and what is new as far as we found.

## 1. The claim and the contour test

**Citation.** Xun Shi, [Stokes Phenomena in Lensing](https://doi.org/10.3847/1538-4357/ad6761), ApJ **972**, 118 (2024), §3.2, [p. 4](https://iopscience.iop.org/article/10.3847/1538-4357/ad6761/pdf#page=4), Fig. 4 discussion, unnumbered statement ([preprint v1, p. 8](https://arxiv.org/pdf/2408.17043v1#page=8)). With normalized mathematical typography the statement reads

> At β → ∞, Nᵢₘ equals the number of poles of the lens.

The next sentence says that these patterns "do not depend on the details of the lens and are likely features of generic lens models." So Shi describes a pattern in the examples and suggests that it is generic. Shi takes ψ to be a positive function (text after Eq. (3)). Our theorem in §3 does not need this, and we say below which examples are outside that class. We take the limit with the lens and real strength κ ≠ 0 fixed. Since this is an integer count, the assertion means equality for all sufficiently large β. We count finite poles of the reduced profile ψ, initially by location. The examples in §6 also test multiplicity.

**Citation.** Eqs. (1), (3) and (4) give the real integration axis, the phase and the function h. The text of §2.3 (journal p. 3) gives the test. An image is a stationary point. An effective imaginary image is a nonreal one whose steepest ascent contour for h has nonzero intersection with the real axis. Frequency is positive and its overall factor can be dropped. We will find either zero intersections or exactly one transverse intersection per nonreal saddle, so the signed and unsigned tests agree on effectiveness. Exponential smallness is no reason to discard an image.

**Hand proof, used throughout.** Put

```math
F(z)=z^2/2-\kappa\psi(z),\qquad
\phi(z)=\beta^2/2-\beta z+F(z),\qquad
g(z)=z-\epsilon F(z),\qquad \epsilon=1/\beta>0.
```
Then $i\phi=h+iH$, with $h=\beta\Im g,\ H=\beta^2/2-\beta\Re g$. In complex notation the gradient of h is $i\beta\overline{g'}$, by the Cauchy–Riemann equations. Along that flow, $dg/dt=i\beta|g'|^2$. Thus ascent is precisely lifting a vertical ray upwards under g, up to speed at regular points. At a simple critical point s, $g(z)-g(s)=(z-s)^2 b(z)$ with b holomorphic and $b(s)\ne0$. Taking a local square root of b gives a conformal coordinate in which the map is squaring. There are two upward arms. Both are genuine ascent trajectories, with s at their backward limit (the gradient vanishes linearly there).

On the real axis h is zero. An ascending arm from $v=g(s)$ with $`\Im v<0`$ can meet it only over $w=\Re v$, and one from $\Im v>0$ never can. At a regular real preimage the gradient is nonzero and vertical. Equivalently one may start at a real preimage of $\Re v$ and follow the inverse **down** to v, checking whether it lands on s. Simple inverses continue uniquely along regular paths. For a rational map this follows also by compactness of the sphere and the local inverse theorem. Below we keep all the relevant lifts in bounded regions. A real preimage can give at most one arm, by uniqueness.

## 2. A direct proof for Shi's two examples

**Citation.** Section 3, Eq. (9) and the preceding text give
```math
\psi_R(z)=1/(1+z^2),\qquad
\psi_G(z)=1/(1+z^2/2+z^4/8).
```
The second uses $k_{\max}=2$. Fig. 4 includes both signs for R and the diverging case for G.

**Hand proof.** Let p be a simple pole with residue r. Write $-F(z)=a/(z-p)+B(z)$, $a=\kappa r$, B regular there. With $t=\sqrt\epsilon$ and $z=p+tu$,
```math
g'(p+tu)=1-a/u^2+t^2 B'(p+tu).
```
The two limiting roots $\pm\sqrt a$ are simple. The holomorphic implicit function theorem gives
```math
s_\pm=p\pm t\sqrt a+O(t^3),\qquad
v_\pm=g(s_\pm)=p\pm 2t\sqrt a+t^2B(p)+O(t^3).
```
For R the lower pole is $-i$ with $r=i/2$. For G the roots satisfy $p^2=-2\pm2i$, so the two lower poles have opposite nonzero real parts. Their residues are $1/(p+p^3/2)=1/(\pm ip)$, nonreal because $\Re p\ne0$. Thus for either sign of κ each pair of values separates horizontally to first order. The upper poles give conjugate saddles with positive h. For $d=\deg(1/\psi)$, clearing $g'=0$ by the squared denominator gives degree $2d+1$, with no pole root. We have $2d$ nonreal simple roots. The remaining one is real by conjugation.

Fix one lower p and set $x=\Re p$. Take the open rectangle
```math
|\Re z-x|<\delta,\qquad \Im p-\delta<\Im z<\delta
```
with δ positive and less than one quarter of the distance from p to the real axis and of every nonzero difference of lower pole real parts. It contains only p among the poles. For small t the segment from either v to $\Re v$ is at least $\delta/2$ from the boundary, and p is at least δ away. Throughout that segment
```math
|(z-p)(z-w)|\ge\delta^2/2
\quad\text{on the boundary},\qquad
|\epsilon(z-p)F(z)|\le \epsilon C
```
with fixed finite C. Rouché's theorem gives exactly two zeros inside, with multiplicity, of $(z-p)(g(z)-w)$. The value at p is $\epsilon a\ne0$. At $w=v$ the two roots coincide at s. There is no further critical point over the segment inside the rectangle. Indeed the partner has different real value coordinate, the other pole clusters are outside, and the remaining real saddle goes to infinity since $F'(z)=\beta$ and the finite pole clusters are exhausted (equivalently solve near infinity as in §3).

The two upward lifts therefore stay inside and reach the two distinct roots at the real endpoint. One is near p and the other near x, by applying the same comparison on disjoint small circles about p and x as $w=\Re v\to x$. The root near x is real by conjugation and uniqueness. This gives exactly one transverse crossing for each lower saddle. There are **2 for R and 4 for G**. This proves the examples independently of the general classification.

**A conflicting count in the literature.** Feldbrugge, Pen and Turok, [arXiv:1909.04632](https://arxiv.org/abs/1909.04632), pp. 28–29, Eq. (30), study the same rational lens. Their phase is twice Shi's, with $\mu=\beta$ and $\alpha=-2\kappa$. A positive factor does not change the contours, and their test is the same: the ascent contour must meet the real axis. They assign **one** relevant complex saddle to the region outside the caustic for $\alpha>1$, and to large $|\mu|$ for $`\alpha<1`$. By the proof above the count at large offset is **two** for every fixed nonzero strength. One complex saddle is right only at moderate offset. Numerically (not proved) the count changes from one to two at $\beta\approx2.170$ for $\kappa=-1$ ($\alpha=2$), at $1.887$ for $\kappa=-1/2$, at $1.664$ for $\kappa=-1/4$, and at $1.619$ for $\kappa=+1$. For $\kappa=-1$ this is outside the caustic at $\beta\approx0.207$. A check without ascent contours agrees: at $\kappa=-1$, $\beta=3$, unit frequency, the diffraction integral on the real line equals the sum of the real saddle and **both** complex saddles to about $10^{-16}$, while with only one of them the error is 0.008. The second term is exponentially small but needed. We have read those pages only in part, so we do not say why they give one.

## 3. General count and separation of critical values

**Theorem (hand proof, §§3–5).** Let ψ be any rational function real on the real line, without real poles, with
```math
F(z)=A z^2/2+D z+E+O(1/z),\qquad A\ne0
```
at infinity. This includes every bounded rational profile, and also polynomial parts of degree at most two provided the quadratic term of the phase survives. Coefficients here are real by reflection. No restriction is imposed on the orders, residues or relative positions of the nonreal poles. For each sufficiently large positive β use the following rule in the **g-value plane**.

1. At each lower pole p of order m collect the $m+1$ nearby critical values. Form their convex hull $K_p$, a segment if $m=1$ and a strictly convex polygon in the sense of all vertex angles less than π otherwise. Put $I_p=[L_p,R_p]$ equal to its horizontal projection.
2. Keep the vertices on the upper boundary, including the leftmost and rightmost. Equivalently, the upward vertical ray from a kept vertex meets its hull only at that vertex. Both ends of a segment qualify.
3. Discard a kept vertex v if $\Re v\in I_q$ for any lower pole q with $\Im q>\Im p$.

The total number left is $N_{\rm im}$. The rule is eventually constant. Only poles on the same vertical line can interact. There are no endpoint ties for sufficiently large β. One may order the coordinates by their convergent series at $\epsilon=0^+$, including higher terms when leading terms agree.

**Hand proof of the critical point assertions.** Write $R=F'$. It has a simple pole at infinity and a pole of order $m+1$ at each p of order m. It is a rational map of degree $1+\sum_p(m_p+1)$, by its polar divisor, or by clearing denominators. The saddle equation is $R=\beta$. There is one simple real solution near infinity, $s_\infty=(\beta-D)/A+O(\beta^{-2})$ by local inversion, with $g(s_\infty)=\beta/(2A)+O(1)$.

At p put $a=\lim_{z\to p}(z-p)^m\kappa\psi(z)\ne0$ and $t=\epsilon^{1/(m+1)}$. The scaled map
```math
f_t(u)=\frac{g(p+tu)-p}{t}
=u+\frac{a}{u^m}+O(t)
```
is holomorphic in t near zero on compact u-sets away from zero, with convergence of derivatives, by the Laurent expansion. The limiting critical points and values are
```math
u_j^{m+1}=ma,\qquad V_j=(1+1/m)u_j .
```
They are simple critical points with distinct values. The implicit function theorem gives $s_j=p+t u_j+O(t^2)$ and $v_j=p+t V_j+O(t^2)$, with convergent series. This accounts for every saddle. Lower clusters have negative h, upper ones positive h. The limiting regular polygon for $m\ge2$ has no three collinear vertices, so all its vertices and their cyclic order persist. All real coordinate comparisons are analytic in a common positive root of ε (take the root of order $\operatorname{lcm}_p(m_p+1)$).

**Hand proof that ties break, even to arbitrarily high initial order.** Suppose two different lower critical values had identical real parts as germs for real large β. Set $T_s(\beta)=\beta s-F(s)=\beta g(s)$. Then $T_s'=s$, since $F'(s)=\beta$. Adding conjugates and differentiating gives the analytic identity
```math
s_1+s_{\bar1}-s_2-s_{\bar2}=0
```
among four distinct inverse branches of R, where the barred labels are the conjugate branches on the real β-axis. The identity extends holomorphically near a regular large base value.

Remove the finitely many branch values of R and infinity from its target sphere and their full preimages from its source sphere. The source remains path connected. Join the point on sheet 1 over the base value to the point on the infinity sheet over that same value by a path there. Its projection is a loop along which the inverse branches permute, taking sheet 1 to the infinity sheet. Continue the identity around this loop and then along the positive real ray to infinity, taking the base beyond all finite branch values. Exactly one term diverges, since R has just one inverse tending to infinity. This is impossible. Thus every pairwise real difference has a first nonzero series coefficient. Finiteness now gives simultaneous strict ordering for small positive ε. This argument needs neither a generic choice of κ nor a nonvertical leading split.

## 4. The inverse branches near one pole

**Hand proof.** We give the details because the number of saddles alone gives no intersection count.

Take a small fixed radius r so the closed disks $|z-p|\le 4r$ about all poles are disjoint and miss the real line. For $|w-p|\le r$, the equation $g(z)=w$ has exactly $m+1$ roots in $`|z-p|<2r`$. Indeed, multiply by $(z-p)^m$ and compare to $(z-p)^m(z-w)$ on the boundary as in §2. At p the product is $\epsilon a$. The only branch values of this local inverse system are the $v_j$ in §3. The root count and boundary separation make continuation within the disk possible up to those values, with one double and all other roots simple at each branch value.

For $M t\le |w-p|=\rho\le r$, with M sufficiently large and fixed, there is a distinguished **outer root** in $`|z-w|<\rho/2`$. On its boundary,
```math
|\epsilon F(z)|\le C t^{m+1}\rho^{-m}<\rho/2
```
by increasing M, using the pole bound on the fixed disk. Rouché gives existence and uniqueness. Enlarge M so all $v_j$ lie strictly inside $\rho=Mt$. This root extends single-valuedly to the part of $|w-p|\le r$ outside $K_p$. Indeed the exterior of a convex polygon or segment in the disk retracts onto a surrounding circle (use radial rays from a relative interior point, with a circle inside the disk enclosing the hull). Along that circle in the annulus the selected inverse comes back to itself. Homotopy invariance of continuation along regular paths proves the assertion. One can equally work with an open disk slightly enlarged, since the same estimates hold with slack.

For a segment the two boundary limits of the outer root at any interior point of the slit are different. Going once around one endpoint interchanges the only two roots by the square-root coordinate. A path between the two banks going around that endpoint, closed by a short crossing of the slit, realizes this interchange. At either endpoint both local roots coalesce. In particular a transverse crossing of the open slit takes the outer branch to a different branch on the far side.

For a polygon, over its open interior label all $m+1$ analytic inverse branches by their values at the center p, which is strictly inside by convergence to the regular polygon. The interior is simply connected and contains no branch value. At any open edge, continuation of the outer root across the edge picks one such label. This label is constant along the edge by local uniqueness.

**Key fact. Different edges pick different labels.** Work in the scaled coordinate $W=(w-p)/t$. At $t=0$ the limiting map is $f_0(u)=u+a/u^m$. Its inverse has $m+1$ roots over $W=0$, the solutions of $u^{m+1}=-a$. For each edge go radially from a large circle $|W|=M$ through the midpoint of the edge to 0, starting on the root near W. These paths miss all vertices. With $\zeta=\exp(2\pi i/(m+1))$, the relation $f_0(\zeta u)=\zeta f_0(u)$ rotates each chosen path and starting root to the next. Thus the $m+1$ terminal roots are successive rotations of one nonzero root, all distinct.

For small positive t, use the corresponding actual scaled edge midpoints and the same construction. Convexity and the interior center guarantee entry through that edge. The paths converge to the limiting paths. The limiting lifted paths are compact, avoid zero and have nonvanishing derivative of $f_0$ throughout. In particular the inverse cannot escape to infinity over the bounded paths since $f_0(u)\sim u$ there. The inverse function theorem along finitely many overlapping neighborhoods of each path gives continuations close to those lifts, starting on the unique outer root by the annular comparison (also valid at scale M for $f_0$). At 0 the endpoints therefore remain distinct. This proves the key fact for the original map without assuming any rotational symmetry of the lens.

At a vertex, the **two incident edge labels** are precisely the two branches meeting the saddle. To see this, take a small disk around that vertex free of other branch values. The local roots split into separate neighborhoods of the simple preimages and one square-root pair. In the connected exterior sector the outer root belongs to one such neighborhood throughout. If it belonged to a simple root, it would extend across the vertex, giving the same interior label on both edges, a contradiction. Thus both edge labels belong to the pair. They are different and exhaust it, since the interior sector is connected as well.

These facts give two tests for vertical lines, with no vertical edges by §3.

* From above, a vertex on the upper boundary is reached on the outer branch at the saddle. For a vertex strictly below the upper boundary, the line first enters through the interior of an upper edge. Neither endpoint of that edge is the target, so its label is outside the ramified pair there. It arrives at a regular preimage instead.
* A line traversing the hull away from all vertices crosses two different open edges. It enters on the outer branch and leaves on a different one, by the distinct labels. Along the remaining exterior path that branch cannot become the outer one again, by uniqueness. For a segment use the slit argument above. A line missing the hull stays outer.

## 5. Putting the pole neighborhoods together

**Hand proof.** All vertical paths of interest lie in a fixed bounded w-disk. On this disk the rational equation $g(z)=w$ has degree $2+\sum m_p$ after clearing denominators, with none of the poles as solutions. For completeness we describe the separation of its sheets.

* Uniformly for bounded w there is one simple distant root $z=2/(A\epsilon)+O(1)$. Indeed put $y=\epsilon z$ and multiply the equation by ε. Near $y=2/A$ the limiting equation $y-Ay^2/2=0$ has a simple root. The perturbation is analytic and uniformly $O(\epsilon)$. This branch is real over real w by conjugation.
* Off the open value disks $`|w-p|<r`$, there is one root close to w, and $m_p$ near each p. For instance use circles of radius $r/4$ about w and each p and the same uniform Rouché estimates as before, multiplying away the pole on each pole disk. The radii can be decreased arbitrarily for small enough ε. These counts and the distant root exhaust the degree. At real w only the root near w and the distant one are real.
* On entry to or exit from the value disk at p the root near w is the outer root of §4 by uniqueness in the larger comparison circle. The other m local roots are the roots near p there. For every other q, as long as $|w-q|\ge r$, the $m_q$ roots near q remain confined to $`|z-q|<r/4`$, by the same boundary comparison regardless of other clusters.

Fix a lower target value v. The distant real branch over $\Re v$ cannot reach its saddle. Follow the other real branch down from $\Re v$. No other critical value lies on the open path by §3, conjugation and the size of the distant critical value. A different pole with different real part cannot interfere, since its hull shrinks to that pole. We can take r still smaller than a quarter of every nonzero difference of pole real parts. Along a common vertical line, the pole disks occur in order of decreasing imaginary part. If the path meets an earlier hull, it traverses it away from vertices and leaves the disk on a root near that earlier pole. This root stays there for the rest of the path, since a straight vertical path never reenters a disk it has left. Otherwise the lift stays on the branch near w between disks and enters the target disk on the outer root. The first test of §4 now gives precisely the upper boundary rule. In all positive cases the single real lift gives one transverse intersection by §1. All comparisons stabilize by §3 and the polygon order, proving the theorem.

## 6. Sharp consequences and counterexamples

**Hand proof.** For simple poles the exact criterion for equality is especially short. In each group of lower poles with the same real part, list them from nearest to farthest from the real axis. Both endpoints of each new interval must be outside **every** earlier interval. This is necessary because there are only two candidate saddles per lower pole and exactly twice as many pole locations as lower poles. It is sufficient by the theorem. Hence distinct real projections within the lower half-plane always suffice, with **no exception for real residues**. Vertically aligned poles are not all excluded. The criterion says exactly which arrangements with their specified principal parts and regular terms fail. In the usual coefficient space of proper real fractions of fixed even denominator degree, simple roots and distinct lower projections are open and dense among reduced fractions with no real poles. One can perturb the conjugate root pairs slightly and independently, preserving nonreality and coprimality. Thus the equality does hold generically there. "Generic" depends on the class, however. Shi's two lenses are even, and among even real lenses the failure is stable too: a small even real perturbation keeps simple imaginary poles on the imaginary axis, and a strict inequality between widths (as in the next example) persists.

For a simple lower pole write $c_p=2|\Re\sqrt{\kappa r_p}|$. By §2 the endpoints are
```math
\Re p\ \pm c_p\sqrt\epsilon+\epsilon\Re B_p(p)+O(\epsilon^{3/2}),
\qquad B_p(z)=-F(z)-\kappa r_p/(z-p).
```
When the widths $c_p$ are positive and pairwise distinct in a group, the contributing poles are exactly those setting a new record high width, with two images each. The first pole always counts. For equal widths compare the next terms, using §3 if necessary.

**Four simple poles, two images.** Set
```math
\psi(z)=\frac{4}{(1+z^2)(4+z^2)}
=\frac43\left(\frac1{1+z^2}-\frac1{4+z^2}\right).
```
This smooth positive even profile has a single maximum at zero and decreases for positive real z. It belongs to the class that Shi considers. The lower poles $-i,-2i$ have residues $2i/3,-i/3$. For either sign of fixed nonzero κ their squared widths are $4|\kappa|/3,2|\kappa|/3$. Both deeper endpoints are strictly inside the first interval eventually. Exactly **two** images contribute despite **four** poles, even counting multiplicity. With only one simple conjugate pair a counterexample is impossible. The limit is reached late: numerically the count is still **three** at offsets such as $\beta=10$, for $\kappa=\pm1$, and becomes two at $\beta\approx17.6$ for $\kappa=1$ and $22.9$ for $\kappa=-1$. In general two simple poles a small horizontal distance $\Delta x$ apart need β well above $|\kappa r|/\Delta x^2$.

**The same locations, three or four images.** Take $\kappa=1$ and
```math
\psi(z)=\frac1{1+z^2}+\frac{b}{4+z^2}.
```
At $b=4$ the deeper width is larger, giving four. At $b=2$ both residues are $i/2$. At $-i$ the constant term of $-F$ is $1/2+1/4+2/3=17/12$. At $-2i$ it is $2+2/16-1/3=43/24$. (The regular term of $1/(z^2+d^2)$ at $-id$ is $1/(4d^2)$.) The second interval shifts to the right relative to the first by $3\epsilon/8+O(\epsilon^{3/2})$ at each endpoint. Its left endpoint is inside the first, its right endpoint outside. Exactly **three** contribute. Pole locations alone cannot characterize equality.

**A vertical leading split.** This example is odd, so ψ is not positive. It illustrates the theorem of §3 and is not a test of Shi's statement. With $\psi=-2z/(1+z^2)$ and $\kappa=1$, the residue at $-i$ is $-1$. In §2 the next term in $v_\pm$ after $t^2B(p)$ is $`\pm t^3\sqrt a\,B'(p)`$, with error $O(t^4)$. Indeed the shift of the scaled critical point by $O(t^2)$ affects the stationary leading term only quadratically. Here $B(z)=-1/(z-i)-z^2/2$, so $B'(-i)=-1/4+i$. The real separation is $2t^3+O(t^4)$. Both still contribute.

**Repeated poles.** The rule covers them without changing the phase or counting any saddle twice. For each p let $n_p$ be its number of upper vertices and $d_p$ the number of those discarded in step 3. For distinct pole counting, equality holds exactly when $\sum d_p=\sum(n_p-2)$, summed over lower poles. For multiplicity counting it is impossible if any pole is multiple, since $n_p\le m_p+1\le 2m_p$ with the second inequality strict for $m_p>1$. For example with $\kappa=1$,
```math
\psi(z)=\frac{1-z+z^2}{(1+z^2)^2}
```
has a double lower pole at $-i$ with $a=-i/4$. The limiting triangle has vertex angles about its center $-\pi/6,\pi/2,7\pi/6$. All three are on its upper boundary with distinct real parts. There are **three** effective imaginary images, versus two locations or four poles with multiplicity.

For two additional checks, write $U=1+z^2,\ V=4+z^2$, take $\kappa=1$ and consider $1/U^2$ and $4/(U^2 V)$. At $-i$ the first two principal coefficients in descending order of pole order are $(a,b)=(-1/4,i/4)$ and $(-1/3,i/9)$, respectively, by expansion in $z+i$. The latter b follows from $(4/V)'(-i)=8i/9$. For a double pole the critical values are
```math
p+\tfrac32 t u_j + t^2 b/u_j + O(t^3),\qquad u_j^3=2a,
```
by applying stationarity to the scaled map as above. The two right-hand vertices at arguments $\pm\pi/3$ tie horizontally at first order. The upper one moves farther right since $\Re(b/u_j)$ has the sign of $\Im u_j$. The third vertex is leftmost, so only two are upper vertices. In the second example the simple pole at $-2i$ has both endpoints strictly inside the first projection since $\sqrt\epsilon=o(\epsilon^{1/3})$ and the first projection straddles zero to leading order. Both counts are two. For $1/U^3$ the leading coefficient at $-i$ is $-i/8$. The square has angles $-\pi/8+j\pi/2$ and three upper vertices, giving three.

**Scope.** The empty pole set gives zero under the theorem. For large negative β reflect $z\mapsto-z$ and replace ψ by $\psi(-z)$. The result gives no uniform threshold as a function of lens parameters. Real-axis singularities would require specifying the integration contour. Phase functions whose quadratic term at infinity cancels or whose polynomial part has higher degree fall outside the theorem. For example the uniqueness of a diverging inverse of $F'$ was used essentially. We do not treat nonrational lenses, complex phase screens, or a simultaneous scaling of κ and β. At κ = 0 only the real saddle of the unlensed quadratic remains.

All deductions above are hand proofs using standard complex analysis. No floating-point output, computer algebra or formal verification is needed. [Numerical checks](NUMERICS.md) are independent tests of the interpretation and the conclusions.
