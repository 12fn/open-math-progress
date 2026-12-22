# A logarithmic cusp rules out an exactly constant magnification sum

**Theorem.** For the circular lens of Torres-Ballesteros and Castañeda with any real outer slope $n>2$ and any strength $`0<\kappa_0<\infty`$ (the characteristic convergence, also called the density below), the sum $I(y)$ of all signed point-image magnifications is nonconstant on the open three-image region. In fact it cannot be constant on any open subinterval. With $A=\kappa_0\Gamma(n-1)/\sqrt{\pi}$ and $t=\log(1/y)$,
```math
I(y)=V+\frac{1}{A^2t^2}+O\!\left(\frac{\log t}{t^3}\right)
\qquad(y\downarrow0).
```
Section 2 gives explicit errors and a broader local theorem. Section 3 proves the image count and gives an explicit positive lower bound for the full range at **every** density. Sections 4–6 give much sharper certified numerical bounds for the three named profiles.

All deductions below are hand proofs unless marked as citations or interval computations. No Lean verification is claimed. The analytic result is independent of the programs.

**What is not new here.** That the sum varies with the source position at most strengths is the authors' own observation. Version 1 of their preprint says so without any exception (§1). The leading behaviour of the central image, $1/(A^2t^2)$, is a change of variables in Karamazov, Timko and Heyrovský ([arXiv:2103.16965](https://arxiv.org/pdf/2103.16965#page=3), 2021, Eqs. 15–17 and A2–A4), who give the Jacobian of the NFW lens at small image radius, together with the source paper's own small-radius series for general $n$. New as far as we found are the proof that no strength at all makes the sum constant, for every $n>2$, the certified bounds, and the general local theorem of §2 under its stated hypotheses. Before this, only the three named lenses had been treated, numerically.

## 1. Statement and conventions

**Citation.** D. A. Torres-Ballesteros and L. Castañeda, [MNRAS 540 (2025), 3150–3169](https://doi.org/10.1093/mnras/staf922). The abstract (journal p. 3150, [author version v2, p. 1](https://arxiv.org/pdf/2406.07695v2#page=1), math retypeset) says

> Additionally, $I$ is constant only for a specific $\kappa_0$, which is different for each model.

This is an unnumbered assertion. The intended existence is explicit in [§5.2, pp. 13–14 and Fig. 10, p. 15](https://arxiv.org/pdf/2406.07695v2#page=14) and §6, p. 16. In §5.2 it is worded as an observation: "we observe that $I$ is constant only for one $`\kappa_0`$". The caption of Fig. 10 adds

> $I$ is constant for $\kappa_0=\kappa_0^c$, however, the small deviations from a constant line that can be observed, are the result of the uncertainties in finding $\kappa_0^c$.

So the authors saw the remaining variation at the quoted strengths and gave a reason for it. The theorem answers this directly: no choice of $\kappa_0$ removes the deviation, because it covers every $\kappa_0$. Section 4 gives the smallest spread that tuning can reach. The exception entered with version 2. [Version 1](https://arxiv.org/pdf/2406.07695v1#page=9) (June 2024, §§5.2 and 6) says that for a fixed $\kappa_0$ the sum "is not constant (strictly speaking)". The theorem proves that earlier statement.

The claim concerns maximum multiplicity, three images at $`0<y<y_{\mathrm{c2}}`$. The authors compare extrema as the ordering near the two ends appears to reverse. Even equality of the two limiting values would leave all intermediate values to be checked. In fact our expansion precludes the alignment limit being a global maximum at any fixed finite positive density. The effect can be far too small to see: for NFW at $\kappa_0=100$, where the authors describe the maximum as occurring for $y\to0$, the excess over the limit is only $1.8\cdot10^{-6}$ at $y=0.001$ (floating point). The separate question of approximation is treated below. Equation and page references to the source use v2 throughout. There is a [published correction](https://doi.org/10.1093/mnras/staf2238), which the author and the referee of this proof have not read. The prior-work audit, also an AI system, compared the corrected article with v2. It reports typographical changes in Eqs. (75), (77), (80) and (C5) and one added reference, and none in the lens equation, in Eqs. (92)–(95) or in the reported sums. We have not checked that report. The correction cannot affect the theorem, which is derived from the density. As a check of the normalization, the referee's independent curves reproduce the end values plotted in Fig. 10 at $\kappa_0=1$ and $100$ for all three lenses to plotting accuracy (for NFW at $\kappa_0=1$, 1.049 at one percent of the caustic radius and 1.436 at the fold).

**Hand derivation from (5)–(10), p. 2 and (92)–(94), p. 11.** Write $r=|x|$, use the authors' dimensionless radii, take $y>0$, and set
```math
K(r)=\frac{2}{r^2}\int_0^r s\kappa(s)\,ds,\quad
f(r)=r(1-K(r)),\quad
rK'=2(\kappa-K),\quad g=f'=1+K-2\kappa .
```
The vector map multiplies the image vector by $1-K$, so every image is on the source axis. Its radial and tangential eigenvalues are $g$ and $1-K$. Thus
```math
y=\operatorname{sgn}(x)f(r),\qquad
\mu(x)=\frac{1}{(1-K)g}=\frac{x}{y g(r)} .
```
These are signed inverse determinants. Alignment, the Einstein ring itself and the radial caustic are excluded. For a function on the open region use $\Delta=\sup I-\inf I$, whether or not extrema are attained.

## 2. Local theorem with errors

### 2.1 Geometry and regularity

**Hand proof.** Assume circular symmetry, locally integrable $r\kappa(r)$ including at zero, and continuity of $\kappa$ on the punctured central interval and in the ring neighborhoods used below. Put $H=K-1$, $J=2\kappa-K-1=-g$. Start with the general conditions

* On $`0<r\le\rho`$, $H,J>0$ and $rH\to0$.
* Outside this interval all zeros of $f$ are finitely many simple rings $R_i$ with $C^2$ neighborhoods. Choose disjoint closed inverse neighborhoods there on which $g$ never vanishes. Assume $|f|$ stays bounded away from zero on the remaining set. This last property follows by compactness if $f$ is continuous and $\liminf_{r\to\infty}|f(r)|>0$.

Take $y>0$ less than $\rho H(\rho)$, the absolute endpoint values of $f$ on those neighborhoods and the positive lower bound on the remaining set. The central radius $w$ solves $y=wH(w)$ uniquely, since $(rH)'=J>0$. Its image is negative in position and positive in parity. For each inverse $h_i$ of $f$ at $R_i$, there are precisely the two images $h_i(y)$ and $-h_i(-y)$. Define
```math
q_i(z)=h_i(z)h_i'(z),\quad
V=2\sum_i q_i'(0)=2\sum_i\frac{g(R_i)-R_i f''(R_i)}{g(R_i)^3}.
```
Then
```math
I(y)=\frac{1}{H(w)J(w)}+\sum_i\frac{q_i(y)-q_i(-y)}{y},\qquad
\left|I(y)-V-\frac1{H(w)J(w)}\right|\le E(y).                 \tag{1}
```
One may take
```math
E(y)=\sum_i\sup_{0\le z\le y}|q_i'(z)+q_i'(-z)-2q_i'(0)|
```
by integration. For $C^4$ rings Taylor's theorem allows instead
```math
E(y)=\tfrac13 y^2\sum_i\sup_{|z|\le y}|q_i'''(z)|.             \tag{2}
```
If $HJ\to\infty$ and $E(y)H(w)J(w)\to0$, then $I\to V$ strictly from above. Each such test source gives $\Delta\ge 1/(HJ)-E$ on any region containing that source and arbitrarily small positive sources. The result concerns the local image count unless maximality is established separately.

In particular it suffices that $H,J$ be bounded above and below by positive multiples of $\log(1/r)$ near zero and $E(y)=o(1/\log^2(1/y))$. Indeed $\log(1/y)=\log(1/w)-\log H(w)\sim\log(1/w)$. Even just the upper bounds, positivity and $HJ\to\infty$ suffice, since then $H$ is also bounded below by a positive constant divided by $\log(1/r)$ eventually. No rate of approach of the cusp coefficient, global monotonicity, differentiability at the center or finite total mass is required. A Hölder continuous $f''$ near the rings with any positive exponent suffices by the formula for $q_i'$ and local Lipschitz continuity of $h_i$. Smoothness can also be tested just on the summed symmetric difference in (1).

### 2.2 A quantitative logarithmic asymptotic

Suppose $\kappa(r)/(A\log(1/r))\to1$ for some finite $A>0$. Write $L=\log(1/r)$ and
```math
\epsilon(r)=\sup_{0<s\le r}\left|\frac{\kappa(s)}{A\log(1/s)}-1\right|.
```
Since the disk average of $L$ is $L+1/2$,
```math
|K-A(L+1/2)|\le A(L+1/2)\epsilon(r),\quad
\max(|H-AL|,|J-AL|)\le B(L)=1+A/2+A(3L+1/2)\epsilon(e^{-L}).
```
For the stronger hypothesis $|\kappa-AL|\le b$ one can use $B=1+A/2+3b$. Choose $`\rho<1`$ small enough that for every $L\ge\log(1/\rho)$, $B(L)\le AL/2$, $AL/2\ge1$ and $3AL/2\le e^{L/2}$. These explicit inequalities ensure the central assumptions. Assume also that $y$ is small enough for §2.1, that is, below the endpoint values of $|f|$ on the ring neighborhoods and its lower bound on the remaining set. Without that $E(y)$ is undefined and the image count can differ. At $r=w$, $t=L-\log H$, so $t\le L\le2t$ and $0\le L-t\le\log(3At)$. Put
```math
\eta=\frac{A\log(3At)+\sup_{t\le u\le 2t}B(u)}{At}.
```
Use $t\ge\log(1/\rho)$ and $`\eta<1`$, possible since $B(u)=o(u)$. Both $H$ and $J$ lie between $At(1-\eta)$ and $At(1+\eta)$. Consequently
```math
\frac{1}{A^2t^2(1+\eta)^2}-E(y)
\le I(y)-V\le
\frac{1}{A^2t^2(1-\eta)^2}+E(y).                             \tag{3}
```
This proves the stated expansion for bounded remainder and smooth rings and supplies a two-sided error even for unbounded sublogarithmic remainders.

The hypothesis on $\kappa$ also follows for many three-dimensional cusps. In dimensionless units write the projection as $`\int_r^\infty a(s)\,ds/\sqrt{s^2-r^2}`$, so $a(s)$ is proportional to $s$ times the spatial density. If $a(s)\to A$ at zero and $`\int_\delta^\infty |a(s)|ds/s<\infty`$ for every $\delta>0$, then for $`r<\delta/2`$
```math
|\kappa(r)-A\operatorname{arcosh}(\delta/r)|
\le \sup_{0<s\le\delta}|a(s)-A|\operatorname{arcosh}(\delta/r)
+\frac{2}{\sqrt3}\int_\delta^\infty |a(s)|\,ds/s .
```
This follows by splitting at $\delta$. Divide by $L$, let $r\to0$ and then $\delta\to0$. Continuity and the off-center hypotheses in §2.1 are still required.

### 2.3 Why some condition at the ring matters

A logarithmic cusp alone cannot force this local conclusion. Here is a construction showing the scale of the possible cancellation. Start with $f=r\log r$ up to $r=5/4$, so $\kappa=1/2-\log r$ and $K=1-\log r$. Continue $\kappa$ positively and decreasingly to zero at infinity, for instance exponentially. There is one ring at 1 and a single minimum of $f$ at $1/e$ since beyond 1 we have $`K<1`$ and $K>\kappa$. Let $h$ be the inverse at 1 and let $w(y)$ be the small solution of $-w\log w=y$.

Near $z=0$ replace $h(z)^2$ by
```math
h(z)^2+\chi(z/\delta)
\left[1+\tfrac12 V z^2-\tfrac12(h(z)^2+h(-z)^2)-\tfrac12 w(|z|)^2\right]
```
where $V=(h^2)''(0)$, $\chi$ is a smooth even cutoff equal to one on $[-1/2,1/2]$ and zero outside $(-1,1)$, and $w(0)=0$. Take the positive square root and invert back. This is a small $C^2$ perturbation as $\delta\downarrow0$. Indeed the smooth part in brackets vanishes through order three and $w'=1/(\log(1/w)-1)$, $w''=1/[w(\log(1/w)-1)^3]$ for $y>0$. Thus $w(|z|)^2$ is $C^2$ with zero two-jet at zero. The bracket and its first two derivatives are uniformly $o(\delta^2),o(\delta),o(1)$ on the support, absorbing cutoff derivatives. The inverse derivative stays positive and the usual first and second inverse derivative formulas give the asserted smallness for $f$ as well. Recover $\kappa=1-(f'+f/r)/2$, which remains positive and strictly decreasing there. Integration of $(r f)'=2r(1-\kappa)$ recovers the disk relation. The number of images is unchanged.

For $`0<y<\delta/2`$ the sum of the three squared radii is now $2+V y^2$. Its derivative divided by $2y$ is $I(y)$ by the signed formula. Hence this $C^2$ ring allows **local** exact constancy. This example makes no assertion of global constancy.

### 2.4 A version without circular symmetry

There is another local case where no Einstein ring analysis is necessary. Let the planar lens map $F$ be continuous, $F(0)=0$ after translation, and $C^1$ off zero. Assume the symmetric matrix $-DF(x)$ has eigenvalues between $a\log(1/|x|)$ and $b\log(1/|x|)$ for $`0<|x|\le\rho<1`$, with $`0<a\le b`$. This includes a convergence that lies between two positive multiples of $\log(1/|x|)$ with shear bounded by a fixed fraction, strictly less than 1, of the convergence sufficiently close to zero, since the eigenvalues are $\kappa-1\pm|\gamma|$. Suppose all other preimages of zero are finitely many regular points with bounded $C^2$ inverse neighborhoods and the map is bounded away from zero outside these neighborhoods and the central disk.

Shrink the disk if needed. Integration along a segment gives strict monotonicity of $-F$ there (the logarithm is integrable even across zero). Thus the central image is unique if present. For $r=|x|$ and $L=\log(1/r)$, integration radially gives
```math
a r(L+1)\le |F(x)|\le b r(L+1).
```
The lower bound follows by taking the radial component of $-F$. The image of the disk contains the ball of radius $a\rho(\log(1/\rho)+1)$ about zero. Indeed $-F$ has a potential on the disk given by $`\int_0^1 -F(tx)\cdot x\,dt`$, with gradient $-F$ by symmetry and differentiation (the derivative bound gives integrable domination, and the potential is differentiable at zero by continuity). Add the linear term $y\cdot x$ for a vector source $y$ in that ball. The outward derivative on the boundary is strictly positive, so a minimum on the closed disk is interior and $F(x)=y$.

For small $|y|>0$ take $t=\log(1/|y|)$ and $r$ the central radius. Once $a(L+1)\ge1$ and $b(L+1)\le e^{L/2}$, one has $t\le L\le2t$. Write $V$ for the sum of the regular contributions at zero, and $C$ for the sum of suprema of the gradient norms of the corresponding signed inverse determinants as functions of source on a small closed source ball. These are finite by local inversion. With neighborhoods restricted to inverse branches (compactness covers leftover annuli), the determinant bounds give
```math
\frac{1}{4b^2 t^2}-C|y|\le I(y)-V\le\frac{1}{a^2 t^2}+C|y| .
```
Again the sum approaches its limit from above. This result requires the stated restrictions on shear and other preimages and makes no maximum-multiplicity claim for a general asymmetric lens.

## 3. Application to the whole family and a bound at every density

### 3.1 Projection

**Citation and hand derivation.** Equation (1), p. 1, has density proportional to $1/[s(1+s)^p]$ at three-dimensional radius $r_0 s$, with $p=n-1>1$. Its coefficient is $(n-2)\phi_0/(4\pi G r_0^2)$. Equations (31), (32), (39), p. 4 and $\kappa_0=\Sigma_0/\Sigma_{\rm cr}$ give
```math
\kappa(r)=A F_p(r),\qquad A=\frac{(n-2)\phi_0}{2\pi G r_0\Sigma_{\rm cr}}
=\frac{\kappa_0\Gamma(p)}{\sqrt{\pi}},\qquad
F_p(r)=\int_r^\infty\frac{(1+s)^{-p}\,ds}{\sqrt{s^2-r^2}}
=\int_0^\infty(1+r\cosh v)^{-p}dv .                    \tag{4}
```
Indeed the two sides of the line of sight supply $2r_0$, the factor $s$ in the projection cancels the density's $1/s$, and $s=r\cosh v$. Thus $A/\kappa_0$ is $1/\sqrt{\pi},3/4,2/\sqrt{\pi}$ for $p=2,5/2,3$ respectively.

For $`0<r<1`$ the deficit from replacing the integrand on $[0,L]$ by 1 is at most $pr\sinh L\le p/2$ by the tangent bound. The remaining tail is at most $2^p/p$ by $\cosh v\ge e^v/2$. Thus use $b=A\max(p/2,2^p/p)$ in (3). On every compact positive radius interval all differentiated integrands are bounded by constants times $(\cosh v)^{-p}$. In fact on complex disks of radius less than half the positive center radius the same domination of the integrand gives analyticity by integrating its analytic power series on smaller disks (or by Morera's theorem). $K$ is analytic there by its differential equation. The integral strictly decreases to zero, as does $K$ by averaging, and $K>\kappa$. Hence there is exactly one $R$ with $K(R)=1$, $g(R)=2(1-\kappa(R))>0$, and $f\to+\infty$ at infinity. This already proves local nonconstancy.

### 3.2 Maximum multiplicity

**Hand proof.** The function $u\mapsto\log\kappa(e^u)$ is concave. Here are details to avoid needing a marginal log-concavity assumption. The log of $W(u,v)=(1+e^u\cosh v)^{-p}$ is concave jointly, since the log of a sum of exponentials of affine functions is convex by Hölder's inequality. For fixed $u_0,u_1$, let $a_i=\int_0^\infty W(u_i,v)dv$ and $b_i(v)=W(u_i,v)/a_i$. Match cumulative probabilities by the increasing bijection $T$ of the half-line with $b_1(T)T'=b_0$. For $`0<\theta<1`$ integrate at $u_\theta=(1-\theta)u_0+\theta u_1$ using $v_\theta=(1-\theta)v+\theta T(v)$. The integrand including its Jacobian is at least
```math
W(u_0,v)^{1-\theta}W(u_1,T(v))^\theta(T')^\theta
=a_0^{1-\theta}a_1^\theta b_0(v)
```
by weighted AM–GM. This proves the assertion.

Thus for each $`0<s<1`$, $\kappa(rs)/\kappa(r)$ is nondecreasing in $r$ by comparing log derivatives. So is $K/\kappa$, its average with weight $2s$. Now
```math
1-g=2\kappa-K=\kappa(2-K/\kappa)
```
has strictly negative derivative wherever positive, since $`\kappa'<0`$. It tends to $+\infty$ at zero and is below 1 at $R$. Therefore $g$ has exactly one zero $c$, $`0<c<R`$, and $f''(c)>0$. The map $f$ decreases from 0 to $-Y=f(c)$ and then increases to infinity. This proves there are exactly three simple images for $`0<y<Y`$ and one for $y>Y$. Their radii satisfy
```math
f(u)=y,\quad f(v)=f(w)=-y,\quad 0<w<c<v<R<u .
```
Their signs of magnification in order $u,v,w$ are $+,-,+$. The sum is analytic on the connected interval $(0,Y)$ by analytic inversion. Constancy on any open part would imply constancy throughout by the identity theorem, contradicting (3). No assumptions on the positions of sampled extrema enter this argument.

### 3.3 An explicit, conservative lower bound without computers

**Hand proof.** Define $\lambda=g(R)$, $`B_*=A/\lambda`$, $P=\max(1,(p+1)/4)$ and $`T=15+3\log(B_*P)`$. Then
```math
\boxed{\displaystyle
\Delta\ \ge\ I(A R T e^{-T})-V\ >\ \frac{0.9}{A^2 T^2}.}       \tag{5}
```
Only the unique Einstein radius and its slope are needed besides the inputs. This is a density-dependent guarantee. The numerical results below are sharper at the densities of interest.

For the details, set $D=-r\kappa'$ and $\gamma=K-\kappa$. Differentiating (4) and using $x=r\sinh v$ gives
```math
D=A p\int_0^\infty(1+\sqrt{r^2+x^2})^{-p-1}dx\le A,\qquad
\gamma=r^{-2}\int_0^r sD(s)ds .
```
The second identity follows by parts, with the endpoint controlled by the logarithmic bound. Thus $D$ decreases, $D\le2\gamma\le A$, $\lambda=2\gamma(R)\le A$, and $`B_*\ge1`$. On $[R/2,3R/2]$ one has $\gamma\le 2\lambda$ by the integral for $r\le R$ and the decrease of $\gamma=\int_0^1 sD(rs)ds$ for $r\ge R$. Hence $D\le4\lambda$.

Normalize $F(x)=f(Rx)/(R\lambda)$. On $[1/2,3/2]$,
```math
|F''|\le16,\quad |F'''|\le208P,\quad |F''''|\le2176P^2.
```
Indeed $rf''=2(D-\gamma)$, $r^j|\kappa^{(j)}|\le D\prod_{i=1}^{j-1}(p+i)$ by differentiating (4). Also $|rK'|\le4\lambda$, $|r^2K''|\le20\lambda$, $|r^3K'''|\le(8(p+1)+80)\lambda$ by $rK^{(j)}=2\kappa^{(j-1)}-(j+1)K^{(j-1)}$. Substitute in $g=1+K-2\kappa$ and use $p+1\le4P$ and $p+2\le5P$.

Since $F'(1)=1$, $F'\ge1/2$ on $|x-1|\le1/32$, covering source offsets $|z|\le1/64$ in scaled units. Write $Q(F(x))=x/F'(x)$ on this branch. With $a=F'$, $b=F''$, $d=F'''$, $e=F''''$, differentiated using $a^{-1}d/dx$,
```math
Q'''=-4d/a^5+15b^2/a^6+x(-e/a^5+10bd/a^6-15b^3/a^7).
```
The bounds just given and $x\le3/2$ give $|Q'''|/3\le10^7P^2$. Magnifications in these units are multiplied by $\lambda^{-2}$ to return to original units. The pair error is therefore at most $10^7P^2 z^2/\lambda^2$ by (2).

Take $y=A R T e^{-T}$, $`z=y/(R\lambda)=B_* T e^{-T}`$. Then $`z<1/64`$ and
```math
10^7 P^2 B_*^4 T^4 e^{-2T}<0.1 .
```
For both checks replace $`B_*`$ in the first expression by $`B_*P`$ and $`P^2B_*^4`$ in the second by $`(B_*P)^4`$. The resulting bounds decrease as $`\log(B_*P)\ge0`$ increases, by log differentiation. At zero use $e^{15}>3\cdot10^6$ (sum the exponential series through degree 21). Thus the pair error is below $0.1/(A^2 T^2)$, and $y$ lies strictly inside the caustic.

At $`r_*=R e^{-T}`$, $`H(r_*)=\int_{r_*}^R 2\gamma(s)\,ds/s\le AT`$, so $`r_*H(r_*)\le y`$. The saddle lies in the scaled inverse neighborhood, hence $`r_*<v`$. On $(w,v)$ the product $rH(r)$ exceeds $y$, so $`r_*\le w`$. Since $H$ decreases and $`0<J(w)=H(w)-2\gamma(w)<H(w)`$, the central contribution is at least $1/(AT)^2$. This proves (5).

One can eliminate even $R$ and $\lambda$ from the guarantee. Since $\sqrt{r^2+x^2}\le r+x$, we have $D(R)\ge A(1+R)^{-p}$. Also $(1+r\cosh v)^{-p}\le1/(r\cosh v)$ gives $\kappa(r)\le A\pi/(2r)$, hence $1=K(R)\le A\pi/R$. So $`B_*\le (1+\pi A)^p`$. For the three requested lenses $P=1$ and
```math
\boxed{\displaystyle \Delta>\frac{0.9}{A^2[15+3p\log(1+\pi A)]^2}.}     \tag{6}
```
For general $p>1$ add $3\log P$ inside the square brackets.

## 4. Numerical conclusions

**Outward-rounded interval computation, justified in §§5–6.** The program is [certify.py](certify.py), with [output at 144 bits](certify.out) and [at 208 bits](certify-208.out). All input decimals and endpoints of claimed bounds below denote exact numbers. In the first table $d=\kappa_0$ is fixed at the reported rounded value. The columns headed $V$ and $`I(y_*)`$ have error less than $10^{-8}$. The last column bounds the full range on the **entire open** three-image interval, including arbitrarily close approaches to both caustics. At these three inputs $\inf I=V$.

| Lens | $d$ | $`y_*`$ | $V$ | $`I(y_*)`$ | Bounds on $100\Delta/V$ |
|---|---:|---:|---:|---:|---:|
| NFW | 5.9 | 0.54 | 1.35601488 | 1.36346808 | $(0.5496,0.5500]$ |
| super-NFW | 4.5 | 0.42 | 1.24914899 | 1.25636224 | $(0.5774,0.5780]$ |
| Hernquist | 3.1 | 0.35 | 1.18217451 | 1.18887769 | $(0.5670,0.5680]$ |

In particular the absolute ranges exceed $0.00745,0.00721,0.00670$ respectively. All percentages in this table are relative to the alignment limit $V$. The authors compare with the mean over their sample. For every density throughout the following **closed** bands, the listed fixed source is interior, $V>0$ and
```math
\Delta\ge I(y_*)-V>\max(0.002,\ 0.0018V).
```

| Lens | Band of $d$ | $`y_*`$ | Density cells certified |
|---|---:|---:|---:|
| NFW | $[4.5,7.8]$ | 0.45 | 129 |
| super-NFW | $[3.5,6.0]$ | 0.35 | 128 |
| Hernquist | $[2.4,4.3]$ | 0.28 | 137 |

**Interpretation by hand.** The authors' §5.2, p. 14, considers a full spread at most 1% of the average, gives the open versions of these bands and explicitly allows the tolerance to depend on observational uncertainties. For any normalized nonnegative weighting of source positions at the three nominal inputs, $V\le\langle I\rangle\le V+\Delta$. Thus if $`l<\Delta/V\le u`$, then $`l/(1+l)<\Delta/\langle I\rangle\le u`$. All three pass 1% and even 0.58%. Exact nonconstancy is compatible with high practical accuracy.

**Tuning does not help (floating point, not certified).** The referee scanned $\kappa_0$ for the smallest spread, here as a percentage of the average over the sources.

| Lens | Smallest spread | At $\kappa_0$ | Spread at the quoted $\kappa_0$ |
|---|---:|---:|---:|
| NFW | 0.495% | 6.107 | 0.547% at 5.9 |
| super-NFW | 0.508% | 4.693 | 0.575% at 4.5 |
| Hernquist | 0.490% | 3.255 | 0.565% at 3.1 |

The certified bound of 0.18% of $V$ on the bands above is true but well below this.

There is a qualification to taking the **entire** proposed bands as pointwise guarantees. The following interior examples use actual sources, with displayed magnifications accurate to $10^{-8}$.

| Lens | $d$ | $`y_*`$ | $I(10^{-5})$ | $`I(y_*)`$ |
|---|---:|---:|---:|---:|
| NFW | 4.55 | 0.585 | 1.37019993 | 1.38543657 |
| super-NFW | 3.55 | 0.455 | 1.26238528 | 1.27617950 |
| Hernquist | 2.45 | 0.364 | 1.19505487 | 1.20771346 |

The program checks $`I(y_*)-I(10^{-5})>0.0104 I(y_*)`$ and $`I(y_*)-V>0.011 I(y_*)`$. If $M=\sup I$, then $`M\ge I(y_*)>0`$, so $\Delta/M\ge 1-V/M>0.011$. Finiteness at the fold follows from the local change of variable in §6.3 for any $f''(c)>0$ here. Hence the continuum spread exceeds 1.1% of any positive average. Even just the displayed pair forces more than 1.04% for any sample containing both, by the same argument with its own maximum. The excess over 1% comes only from sources very close to alignment (floating point): for all sources further out than 0.29%, 0.18% and 0.07% of the caustic radius $Y$, respectively, the spread is at most 1% of the average. These inner discs are about $9\cdot10^{-6}$, $3\cdot10^{-6}$ and $5\cdot10^{-7}$ of the caustic area. A source grid that starts further out sees less than 1%.

The lower ends of the 1% bands are therefore sensitive to how close to alignment one samples. With all sources included the bands are 4.790–7.782, 3.716–5.970 and 2.541–4.284. The upper ends agree with the authors' 7.8, 6 and 4.3. With a grid that starts at $0.003Y$ the lower ends become 4.55, 3.53 and 2.41, against the authors' 4.5, 3.5 and 2.4. So the authors' bands look like correct results for a finite grid. Their public notebook samples from $0.01Y$ to $0.99Y$, according to our prior-work audit. That would put the lower ends at 4.45, 3.44 and 2.36. These results neither estimate the sampling of the published plots nor say what a telescope can resolve. Finite source sizes, selection effects, flux uncertainties and missing central images would require different tests. We do not determine optimal endpoints of any tolerance band.

## 5. How the interval certificate works

### 5.1 Functions and enclosures

**Hand proof of formulas.** For $q>0$, put $z=(1-r)/(1+r)$. In (4) substitute $s=\tanh^2(v/2)$ to obtain
```math
F_q(r)=\frac{1}{(1+r)^q}\int_0^1
\frac{s^{-1/2}(1-s)^{q-1}}{(1-zs)^q}ds
=\frac{\sqrt\pi\,\Gamma(q)}{\Gamma(q+1/2)(1+r)^q}
{}_2F_1(q,1/2;q+1/2;z).
```
The last equality follows by the binomial series and beta integral since $`|z|<1`$. For $K=2A m/r^2$ we need $`m=\int_0^r s F_p(s)\,ds`$. The program uses
```math
m=\begin{cases}
\log(r/2)+F_1(r),&p=2,\\
\big[1/(p-2)-F_{p-2}(r)+F_{p-1}(r)\big]/(p-1),&p>2 .
\end{cases}
```
For $p>2$, reverse the nonnegative integrals in (4). This gives $\int_0^\infty t(1+t)^{-p}dt-\int_r^\infty\sqrt{t^2-r^2}(1+t)^{-p}dt$. Integrate the second term by parts to obtain the formula. For $p=2$, differentiating gives $r F_1'=F_2-F_1$. Integrating the $v$ derivative of $r\sinh v/(1+r\cosh v)$ gives $1=F_1+(r^2-1)F_2$. Thus the proposed expression has derivative $rF_2$. Its zero limit follows from $F_1=\log((1+\sqrt{1-r^2})/r)/\sqrt{1-r^2}$ for $`r<1`$ by elementary integration after $\tanh(v/2)$ substitution. The program has no singular formula at $r=1$.

For the derivatives of $\kappa$, repeated forward differences of the list $A F_{p+i}$ give the derivatives after multiplying the $`j`$th difference by $(p)_j/r^j$, where $(p)_j$ is the rising factorial. This follows under the integral since each difference introduces $-r\cosh v/(1+r\cosh v)$. Each derivative has constant alternating sign and is monotone, by the next derivative. Thus **cover** encloses $K,\kappa,\kappa',\ldots$ on an interval of radii by taking interval hulls of endpoint evaluations with $d$ itself a ball. **jet** uses the recurrence in §3.3 to enclose $f'$ through the requested order. **Q** computes the $`j`$th derivative in the inverse argument of $q(f(r))=r/f'(r)$ by applying $(f')^{-1}d/dr$ to the monomials $j$ times. It works identically for another input map.

**Interval computation conventions.** The trusted numerical library is python-flint 0.9.0 with Arb real balls, 144-bit midpoint precision (or more, by argument) and outward error bounds, including gamma, logs, powers, $\pi$ and the hypergeometric function. The Python exponents $2.5$ and $0.5$ are exactly representable. Non-dyadic decimals use strings or integer ratios with a ball operand. All final inequalities require strict separation of the enclosures. A Newton midpoint is used only to **propose** a bracket. At the two ends about $10^{-20}$ from the proposal **solve** checks strict opposite signs for $f(r)-t$ in the specified orientation. By §3.2 this encloses the unique root on the requested branch, even if the proposal was poor. The critical radius is checked the same way with $g$ and a ball of radius at least $10^{-30}$. All roots used in a source interval are monotonic in the source, so hulls of the endpoint brackets cover the full interval. No tolerance on a Newton residual is accepted as a proof.

### 5.2 Uniform density test

**Hand proof of the certificate.** At fixed positive $y$, $Y(d)=\max_r r(K-1)$ is strictly increasing in $d$ by testing the old maximizer. Once the lowest-density brackets work, the images exist on the whole band. A dot denotes $`d\,\partial_d`$ along a branch. Implicit differentiation gives
```math
\dot r=rK/g,\qquad \dot g=g-1+f''\dot r,\qquad
\dot{(r/g)}=(\dot r-r\dot g/g)/g.
```
The sign of $\dot r$ is fixed, including for $R$ where $\dot R=R/g(R)$. Hence **band** can use hulls of endpoint roots throughout each density cell. For the ring let $G=g(R)=2(1-\kappa(R))$, $L_1=R\kappa'(R)$. Then
```math
V=4(G+L_1)/G^3,\quad
\dot G=-2(\kappa(R)+L_1/G),\quad
\dot L_1=L_1+(\kappa'(R)+R\kappa''(R))R/G .
```
This uses $R f''(R)=-G-2L_1$. **calc** differentiates the displayed expression for $V$ and sums the signed terms for $I$ and $\dot I$.

On $[a,b]$ the program bounds $U=V$ and $U=I-V$ separately by
```math
U((a+b)/2)+[-1,1]\frac{b-a}{2[a,b]}\,\dot U([a,b])
```
by the mean value theorem. If the lower bounds in §4 do not follow, it bisects and checks **both** halves, aborting on depth exhaustion. This explains why the cell counts certify continua of real densities.

## 6. Full source interval at the three nominal densities

**Hand proof of the interval tests in the function full.** Let $U$ denote the relative cap in the first table divided by 100. The goal is $`V<I(y)<V(1+U)`$ at every interior source, alongside the lower bound from the interior test source. A pointwise strict upper bound implies the weak bound for the supremum in §4.

### 6.1 Close to alignment

Take $a=Y/1024$. The increasing inverse around $R$ for $|z|\le a$ lies in $[v(a),u(a)]$. Use (2) there to obtain the bound $C y^2$ with $C=\sup|q'''|/3$ or an interval upper bound. Write $\mu_c=1/(HJ)$ on the central branch. Both factors decrease with $r$ up to $c$, by §3.2 and $`K'<0`$, so $`0<\mu_c(y)\le\mu_c(a)`$ for $`0<y\le a`$. For the lower bound,
```math
\frac{\mu_c(y)}{y^2}=\frac{1}{w^2 H(w)^3 J(w)} .
```
The logarithmic derivative of the denominator with respect to $\log w$ is $2-6\gamma/H-w f''/J$. This is at least $2-3A/H-2A/J$ by §3.3. The program checks that this lower bound is positive at $w(a)$, hence on the entire preceding interval by monotonicity of $H,J$. It checks $\mu_c(a)>Ca^2$ and $`V+Ca^2+\mu_c(a)<V(1+U)`$. This proves both inequalities all the way down to arbitrarily small $y$.

### 6.2 Middle interval

Take $b=Y(1-2^{-16})$ and write $N(y)=yI(y)$. In terms of the three separate inverses,
```math
N=q_u(y)-q_v(-y)-q_w(-y),\qquad
N'=q_u'(y)+q_v'(-y)+q_w'(-y).
```
For a cell $[s,t]\subset[a,b]$ of width $h$, sum the three upper bounds on $|q_i^{(4)}|$ over the respective root hulls to get $S$. If a derivative denominator includes zero, subdivide. The cubic interpolating $N,N'$ at both ends differs from $N(x)$ by at most
```math
S(x-s)^2(x-t)^2/24\le S h^4/384 .
```
Indeed subtract that cubic and a multiple of $(X-s)^2(X-t)^2$ chosen for zero at $x$. Four applications of Rolle's theorem give the coefficient bound, with endpoints immediate. In the degree-three Bernstein basis on the cell the cubic has coefficients
```math
N(s),\quad N(s)+hN'(s)/3,\quad N(t)-hN'(t)/3,\quad N(t).
```
This follows by checking values and slopes. The coefficients of the identity function are $s,s+h/3,t-h/3,t$. Enlarge every numerator coefficient by $\pm Sh^4/384$ and test each against the two desired multiples of its positive denominator coefficient. Since the basis is nonnegative and sums to one, success bounds $N(x)/x$ everywhere. Otherwise bisect and verify both children. The three runs used 110, 105 and 104 accepted middle cells respectively.

### 6.3 At the radial fold

Here the central and saddle terms separately diverge. Set
```math
D_c(r)=\int_0^1(1-t) f''(c+t(r-c))\,dt,\qquad
L_c(r)=(r-c)\sqrt{D_c(r)} .
```
Taylor's integral formula gives $L_c^2=f(r)+Y$. On $[w(b),v(b)]$ bound $D_c^{(j)}$, $0\le j\le4$, by the range enclosure for $f^{(j+2)}$ on the hull with $c$, divided by $(j+1)(j+2)$ from the integrated weight. **folded** differentiates $(\sqrt{D_c})^2=D_c$ by the product rule to order four and then forms derivatives of $L_c$. The test verifies a real square root and $L_c'>0$. Let $Q(L_c(r))=r/L_c'(r)$ and $\sigma=\sqrt{Y-y}$. Then $L_c(v)=\sigma$, $L_c(w)=-\sigma$ and $f'=2L_c L_c'$, so
```math
N(y)=q_u(y)-\frac{Q(\sigma)-Q(-\sigma)}{2\sigma}.
```
The fraction differs from $Q'(0)$ by at most $(Y-b)\sup|Q'''|/6$, again by Taylor. Evaluate $Q'(0)$ using the critical-radius bracket and enclose $q_u$ on $[u(b),u(Y)]$. Divide the combined enclosure by $[b,Y]$. The resulting **end** ball lies strictly within the required bounds. This also explains why $I$ has a finite one-sided limit there. Together the three tests leave no unsampled gaps.

### 6.4 Cross-checks and limits

**Floating-point tests only.** [brute.py](brute.py) uses midpoint quadrature on $`0<v<48`$ with two mesh widths in (4) and integrates the disk weight $2s(1+s r\cosh v)^{-p}$ in $s$ directly. It scans for slope changes, uses bisection for each image, checks parity and finite-differences the radial map. The six [runs at both resolutions](brute.out) reproduce the interior witnesses to the displayed accuracy in §4 and test sources at fractions $10^{-5},0.5,0.999$ of $Y$. This is an independent diagnostic and contributes no rigorous digits.

At zero normalization there is no three-image interval. For arbitrarily small positive normalization the logarithm still forces a ring. Neither (3) nor (5) interchanges $y\downarrow0$ with varying $\kappa_0$. Infinite density, absolute magnification sums, averages over extended sources and omission of an image are outside the theorem. A constant best fit to the point-source sum has worst-case absolute error at least $\Delta/2$, by the triangle inequality.

