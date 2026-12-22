# Two shear zeros for an ellipsoidal NFW halo

**Theorem (hand proof).** For each projected eccentricity $`0<e<1`$ and strength $\kappa_s>0$, the shear of the isolated ellipsoidal NFW lens vanishes at exactly two finite points of the punctured lens plane. They are $`(0,\pm q a_*)`$, with $q=\sqrt{1-e^2}$ and one $`a_*>0`$ independent of strength. Both are simple zeros of the component map $(\gamma_1,\gamma_2)$, and $\gamma_1$ changes sign there along the minor axis. (The magnitude $\gamma\ge0$ itself has a corner at such a point, so “simple” always refers to the components.)

**Citation and scope.** HK denotes Heyrovský and Karamazov, [arXiv:2404.00169v2](https://arxiv.org/pdf/2404.00169v2), [A&A 690, A19 (2024)](https://doi.org/10.1051/0004-6361/202450189). In [§4.3.3, p. 13](https://arxiv.org/pdf/2404.00169v2#page=13), the unnumbered sentence immediately preceding the reduction to (46) says, in part (math typeset here),

> the zero-shear points are located at $\boldsymbol{x}_{0\gamma}=(0,\pm x_{0\gamma})$, where $x_{0\gamma}$ is the positive root of $\gamma_1(0,x_{0\gamma})=0$.

See also the sentence spanning pp. 12–13, Figs. 4–6 and §6, p. 31. HK infer the locations from contour patterns and solve numerically. They already state the pair for every nonzero eccentricity. We prove what their use of a single positive root leaves implicit: there are no other zeros. This is ordinary shear for elliptical **surface density**. A critical umbilic requires also $\kappa=1$. There is no external shear.

All deductions below, including the appendix, are by hand. The cited physical formulas specify the model. The numerical tests in [checks.py](checks.py) play no part in the proof. An optional exact check follows the appendix. In exponential expressions such as $e^s$ with a log-radius variable, the base is Euler’s number. Everywhere $e^2=d$ denotes the squared eccentricity.

## 1. Obtain the convergence from the spatial density

**Citation.** Write $x=x_1,\ y=x_2,\ d=e^2=1-q^2$. HK (6), (17)–(23) give $a^2=x^2+y^2/q^2$ in projected scale units. In HK (10), take the upper limit infinite, substitute the density (14), and divide by (20).

**Hand proof.** In the variable $r=\hat a/\hat a_s$ the lower limit is $a$. The numerator's factor $r$ cancels the cusp $1/r$, and the orientation and scale factors in (22) give
```math
K(a)=\kappa(a)=2\kappa_s k(a),\qquad
k(a)=\int_a^\infty\frac{dr}{(1+r)^2\sqrt{r^2-a^2}}
=\int_0^\infty\frac{du}{(1+a\cosh u)^2}.
```
Here $r=a\cosh u$. To check (15), (16), (21), put $F(a)=\int_0^\infty(1+a\cosh u)^{-1}du$. With $w=\tanh(u/2)$ this becomes $2\int_0^1[1+a+(a-1)w^2]^{-1}dw$. Integration and the double-angle identities give $\mathrm{artanh}\,\sqrt{1-a^2}/\sqrt{1-a^2}$ below 1, 1 at 1 and $\arctan\sqrt{a^2-1}/\sqrt{a^2-1}$ above 1. Differentiation gives $k=F+aF'$ and $(1-a^2)k=F-1$. At 1 the $w$ integral for $k$ is $\int_0^1(1-w^2)dw/2=1/3$.

On compact positive $a$ intervals the integrands for $F$ and $k$ and their first two $a$ derivatives are bounded by constant multiples of $\mathrm{sech}\, u$ and $\mathrm{sech}^2 u$, respectively. In particular $`k'<0`$ and $`0<-ak'<2k`$ by differentiating the squared denominator. As $a\downarrow0$, $F=\log[(1+\sqrt{1-a^2})/a]/\sqrt{1-a^2}$ gives $k(a)=\log(2/a)-1+o(1)$. As $a\to\infty$, $`a^2 k(a)\to\int_0^\infty\mathrm{sech}^2 u\,du=1`$ by domination. Thus the center has divergent convergence.

## 2. From the complex kernel to the Hessian

**Citation.** For now let $K$ be any positive $C^1$ radial convergence with $`K'<0`$ and
```math
K(r)+r|K'(r)|=O(r^{-b})\quad(r\downarrow0),\qquad 0\le b<2.\qquad\text{(A)}
```
Use the elliptical lens integral HK (12)–(13), (24) with $\Sigma=\Sigma_{\rm cr}K$ and their reduction (27). This integral specifies the deflection convention even for infinite profiles. Put $z=x+iy$, $A=\alpha_{01}-i\alpha_{02}$. The minus sign accounts for the conjugation in (12). The factor $2\pi\tilde a_s q\Sigma_{\rm cr}$ multiplied by $4G D_{ls}D_l/(c^2 D_s\tilde a_s)$ equals $2q$ by (20). Hence
```math
A=2q\int_0^a\frac{K(r)r\,dr}{R(r)},\qquad
R(r)=z\sqrt{1-dr^2/z^2},\quad R(0)=z.\qquad\text{(B)}
```

**Hand proof.** In (B) set $D=1-du$ and
```math
r^2=u(x^2+y^2/D),\qquad 0\le u\le1.
```
This increases from 0 to $a^2$, with derivative $x^2+y^2/D^2$. Now $R^2=(x\sqrt D+iy/\sqrt D)^2$. The expression inside this square starts at $z$ and never vanishes, fixing the branch even on the negative axes. Indeed the radicand in (B) stays off the negative real axis (on either coordinate axis it is positive). Dividing the derivative by $R$ gives $x/\sqrt D-iy/D^{3/2}$. Thus
```math
\alpha_{01}=qx I_0,\quad \alpha_{02}=qy I_1,\qquad
I_n=\int_0^1 K(r)D^{-n-1/2}du.
```
Define
```math
B_n=\int_0^1 \frac{u K'(r)}{r D^{n+1/2}}du,\qquad
H_{ij}=\partial_{x_j}\alpha_{0i}.
```
Since $r_x=ux/r$ and $r_y=uy/(Dr)$,
```math
H_{11}=q(I_0+x^2B_0),\qquad H_{22}=q(I_1+y^2B_2),\qquad
H_{12}=H_{21}=qxy B_1.\qquad\text{(C)}
```
Locally away from the origin $r$ is bounded above and below by positive multiples of $\sqrt u$, and $D\ge q^2$. All integrands here and the first deflection derivatives are dominated by $C u^{-b/2}$ by (A), justifying differentiation. This agrees with [Keeton (2002 version), p. 5, (7)–(15)](https://arxiv.org/pdf/astro-ph/0102341#page=5), where $J_n=I_n$ and $K_n=B_n/2$ because the derivative is in $r^2$.

The trace integrand before multiplication by $q$ is
```math
(D^{-1/2}+D^{-3/2})K+
\frac{u K'}{r\sqrt D}(x^2+y^2/D^2)
=\frac{d}{du}\left(\frac{2uK(r)}{\sqrt D}\right).
```
The boundary values are 0 by (A) and $2K(a)/q$. Thus HK (33), (34), (38) give
```math
\gamma_1=H_{11}-K(a)=K(a)-H_{22},\quad
\gamma_2=H_{12},\qquad \gamma^2=\gamma_1^2+\gamma_2^2.
```
In particular $`B_1<0`$. The mixed component is strictly negative for $xy>0$, strictly positive for $`xy<0`$, and zero only on the axes.

## 3. The two transverse derivatives

**Hand proof.** On the major axis $a=|x|$, $r=a\sqrt u$. In $H_{22}=qI_1$ use $t=\sqrt u$ to obtain
```math
\frac{H_{22}}{K(a)}
=\int_0^1\frac{2qt}{(1-dt^2)^{3/2}}\frac{K(at)}{K(a)}dt
>\frac{2}{1+q}>1.
```
The integral of the weight alone here is $(2q/d)(1/q-1)$, and the profile ratio exceeds 1 for $`0<t<1`$. Thus $`\gamma_1<0`$ there, including at $x=\pm e$, where HK's closed forms have removable singularities.

On the minor axis $a=|y|/q$, $r/a=t=q\sqrt{u/D}$, so $u=t^2/(q^2+dt^2)$, $D=q^2/(q^2+dt^2)$ and $`du=2q^2t\,dt/(q^2+dt^2)^2`$. This time $H_{11}=q I_0$, so
```math
J_q(a)=\frac{H_{11}}{K(a)}
=\int_0^1 W_q(t)\frac{K(at)}{K(a)}dt,\qquad
W_q(t)=\frac{2q^2t}{(q^2+dt^2)^{3/2}}.\qquad\text{(D)}
```
Its mass is $`(2q^2/d)(1/q-1)=2q/(1+q)<1`$. Here $\gamma_1=K(a)(J_q(a)-1)$. Both axis weights include the derivative transverse to the axis. Differentiating only the axial deflection would give the other diagonal entry. The appendix checks (D) against (46).

## 4. Strict monotonicity for NFW

**Hand proof, using the transport idea in the first proof of [Saumard and Wellner, Theorem 3.3](https://pmc.ncbi.nlm.nih.gov/articles/PMC4847755/) (Prékopa's theorem).** We give the strict argument since mere nondecrease need not imply uniqueness.

Let $h(s,u)=(1+\exp(s)\cosh u)^{-2}$. Its logarithm is $-2$ times the logarithm of a sum of three exponentials with affine exponents $0,s+u-\log 2,s-u-\log 2$. Along direction $(v,w)$, the second derivative of the log of the sum is the weighted mean of the squares of $0,v+w,v-w$ minus the square of their weighted mean, by the quotient rule. The weights are the three exponentials divided by their sum. All are positive, so this variance vanishes only for $v=w=0$. Thus $\log h$ is strictly concave.

Here is the marginal argument, also valid on the whole line in the integration variable. Fix $s_0\ne s_1$, $`0<\lambda<1`$ and $s_\lambda=(1-\lambda)s_0+\lambda s_1$. Write $h_i(u)=h(s_i,u)$, $m_i=\int h_i>0$ for $i=0,1,\lambda$. On $(0,\infty)$ let $T$ match the cumulative integrals of $h_0/m_0$ and $h_1/m_1$. These are strictly increasing from 0 to 1, with continuous positive derivatives, so $T$ is increasing, onto, and
```math
T'(u)=\frac{h_0(u)m_1}{m_0 h_1(T(u))}>0.
```
The map $U=(1-\lambda)\mathrm{id}\,+\lambda T$ is also increasing onto the interval, by its endpoint limits. Changing variables and using strict log-concavity together with $U^\prime=(1-\lambda)+\lambda T^\prime\ge(T^\prime)^\lambda$ gives
```math
m_\lambda=\int h_\lambda(U)U'\,du
>\int h_0(u)^{1-\lambda} h_1(T)^\lambda (T')^\lambda du
=m_0^{1-\lambda}m_1^\lambda.
```
The first inequality is strict at every interior $u$ because the two $s$ coordinates differ. The integrals are finite by §1. This proves strict concavity of $L(s)=\log K(e^s)$ since the normalization adds only a constant.

For a differentiable concave function the derivative is nonincreasing by the secant inequalities. Equal derivatives at two distinct points would force a constant derivative on the intervening interval, contradicting strict concavity. Hence the positive logarithmic slope $p(a)=-L'(\log a)=-aK'(a)/K(a)$ is strictly increasing. For every $`0<t<1`$,
```math
\frac{d}{d\log a}\log\frac{K(at)}{K(a)}=p(a)-p(at)>0.\qquad\text{(E)}
```
By (A) and $W_q(t)\le 2t/q$, differentiation in (D) on compact positive $a$ intervals has integrable majorant $Ct^{1-b}$. Thus $J_q'(a)>0$ everywhere.

The small-$`a`$ asymptotic in §1 gives ratio limit 1 for fixed $t>0$. By (E), for $a\le1$ the ratio is bounded by $K(t)/K(1)$, integrable against the weight by (A). Hence $`J_q(0+)=2q/(1+q)<1`$. At infinity the ratio tends to $t^{-2}$ by §1. Since $W_q(t)\ge2q^2t$, monotone convergence gives $J_q(\infty)=+\infty$. Continuity, strict increase and the two limits prove the theorem. At the positive root the derivative of $\gamma_1$ with respect to $y$ equals $`K(a_*)J_q'(a_*)/q>0`$. The NFW shear is $C^1$ off the center since $r^2|k^{\prime\prime}(r)|\le6k(r)$ by §1, so another differentiation of (C) retains the local majorant there. Also $\partial_x\gamma_2=qy B_1\ne0$ there by continuity in (C), and $\partial_y\gamma_2=0$ on that axis. Hence the Jacobian of $(\gamma_1,\gamma_2)$ is nonsingular, and the zero is simple. Reflection gives the other simple zero.

**Boundaries (hand proof).** At the NFW center the trace diverges and along the minor axis $\gamma_1\to-\infty$. No zero is supplied by an extension there. For $e=0$ both transverse weights become $2t$, of mass 1, so strict decrease excludes any noncentral zero. At $e=1$ the elliptical coordinate and positive-axis-ratio model degenerate. Setting $\kappa_s=0$ would give zero deflection everywhere. For fixed nondegenerate $e$ the two points reach unit convergence together at exactly $`\kappa_s=1/(2k(a_*))`$. We make no assertion about the number of extrema of the separation in HK Fig. 6.

## 5. Which other profiles have exactly one pair?

### 5.1. A sharp criterion for profiles that steepen

**Hand proof.** Retain (A), positivity and $`K'<0`$. For $`0\le p<2`$ define
```math
M_q(p)=\int_0^1 W_q(t)t^{-p}dt.
```
This is finite, continuous and strictly increasing in $p$ by domination on compact subintervals and strict pointwise increase. It diverges for $p\ge2$. We have $`M_q(0)<1`$ and $M_q(1)=2$ by integrating $2(d/dt)[t/\sqrt{q^2+dt^2}]$. Thus there is exactly one $c_q\in(0,1)$ with $M_q(c_q)=1$. Moreover $w=t/\sqrt{q^2+dt^2}$ gives
```math
M_q(p)=2\int_0^1 w^{1-p}
\left(\frac{q}{\sqrt{1-w^2+q^2w^2}}\right)^{1-p}dw.
```
For fixed $`0<p<1`$ this increases strictly with $q$ from 0 to $2/(2-p)>1$, by pointwise comparison and domination by $2w^{1-p}$. Consequently $c_q$ decreases strictly from 1 to 0 as $q$ increases from 0 to 1. Continuity follows by bracketing the unique root between nearby exponents.

Suppose $p(a)=-aK'(a)/K(a)$ is nondecreasing. Write $p_0,p_\infty$ for its endpoint limits, allowing $p_\infty=\infty$. Then **there is exactly one pair if and only if**
```math
p_0<c_q<p_\infty.\qquad\text{(F)}
```
Indeed,
```math
K(at)/K(a)=\exp\left(\int_{at}^a p(r)\frac{dr}{r}\right).
```
For fixed $`0<t<1`$ the ratio increases weakly from $t^{-p_0}$ to $t^{-p_\infty}$ by bounding $p(r)$ between the endpoint slopes on $[at,a]$. Use $M_q(+\infty)=+\infty$. As in §4, domination at 0 by (A) and monotone convergence at infinity give limits $M_q(p_0),M_q(p_\infty)$ for $J_q$. At any $a$ the derivative in (E) is nonnegative. The integrated derivative is strictly positive unless $p$ is constant on $(0,a]$, since a strict inequality at one $t$ persists on an interval. When (F) holds, an initial constant segment would give $`J_q=M_q(p_0)<1`$ there. Thus $J_q$ crosses 1 with positive derivative, and monotonicity gives uniqueness. The two zeros of the shear are simple as well. Here $K$ is only $C^1$, so we do not use the $C^1$ property of the shear from §4. Near $(0,y)$ we have $\gamma_1=qI_0-K(a)+qx^2B_0$ and $\gamma_2=qxyB_1$, with $I_0,K\in C^1$ and $B_0,B_1$ continuous. So both components are differentiable at $(0,y)$, and the Jacobian there is nonsingular as in §4.

For the converse, if $p$ stays on either side of $c_q$ (weakly), comparison with $t^{-c_q}$ shows that equality $J_q(a)=1$ holds precisely when $p\equiv c_q$ on $(0,a]$. Any deviation there gives strict comparison for an interval of $t$. Thus the remaining cases give either no roots or an entire initial segment on each minor half-axis, possibly the whole axis except the origin. In particular a pure power $K=a^{-c_q}$ realizes the latter case. The necessary and sufficient condition for one pair **for every** $`0<q<1`$ within this class is $p_0=0,\ p_\infty\ge1$. For example $K=(1+a^2)^{-1/2}$ qualifies, while $K=a^{-1}$ never has a zero away from the center. For a finite positive core continuous at 0 the deflection integrals also give the derivative at 0 by continuity of $I_n$, with diagonal entries $2qK(0)/(1+q)$ and $2K(0)/(1+q)$, so the center adds no zero for $`q<1`$.

### 5.2. A weaker sufficient condition at a fixed shape

**Hand proof.** The slope may fluctuate. Suppose there are limits $`p_0<c_q<p_\infty`$ and some $a_0>0$ with $`p(a)<c_q`$ before $a_0$ and $p(a)>c_q$ after it. Then there is still exactly one pair. In particular, given these strict limits, a single passage through the threshold suffices, even without monotonicity of $J_q$. The strict outer limit matters: a slope that crosses $c_q$ once but tends to $c_q$ at infinity can give no pair at all.

Put $c=c_q$, $s=\log a$, $s_0=\log a_0$ and $g(s)=e^{cs}K(e^s)$. Since $g'=(c-p(e^s))g$, it increases strictly up to $s_0$ and decreases strictly thereafter. Also $g(-\infty)=0$ by the uniform positive gap $c-p$ sufficiently far left. In (D) substitute $t=e^{-v}$ and define the probability density
```math
h(v)=\frac{2q^2 e^{-(2-c)v}}{(q^2+d e^{-2v})^{3/2}},\qquad
S(v)=\int_v^\infty h(w)dw,\quad v\ge0.
```
Its mass is $M_q(c)=1$. Integrating $g(s-v)-g(s)$ using $g'$ and exchanging integrals gives
```math
(J_q(e^s)-1)g(s)=-\int_{-\infty}^s S(s-u)g'(u)du=-I(s).
```
Absolute integrability follows from $S\le1$ and the finite variation of $g$ on $(-\infty,s]$ by its two monotone pieces. Hence $I(s)>0$ for $s\le s_0$.

For each $\delta>0$, $h(v+\delta)/h(v)$ decreases strictly with $v$ since $`(\log h)''=-6dq^2 e^{-2v}/(q^2+d e^{-2v})^2<0`$. The ratio $S(v+\delta)/S(v)$ also decreases strictly. It is the average of that decreasing ratio with weights $h$ on $[v,\infty)$, and removing the left part strictly lowers the average. If $s>s_0$ and $I(s)\le0$, then for $u\le s$ the multiplier $S(s+\delta-u)/S(s-u)$ increases with $u$. Replacing it by its value at $u=s_0$ can only raise the old integral, since $g'$ is positive to the left and negative to the right. The new part $(s,s+\delta]$ contributes strictly negatively. Thus $`I(s+\delta)<0`$. There can be at most one root. For existence, the fixed-$`t`$ limit at infinity in §5.1 still follows from the slope limit alone, and Fatou gives $\liminf_{a\to\infty}J_q(a)\ge M_q(p_\infty)>1$. Now use continuity.

**The deflection convention does not matter here.** The elliptical integral (B) could differ from the ordinary two-dimensional shear integral only if $K$ tended to a positive constant. In §5.1 the slope is positive and nondecreasing, and in §5.2 its outer limit exceeds $c_q>0$, so $K\to0$ in both. The shear left over between a large ellipse and a circle of comparable radius $R$ is then $O(K(cR))\to0$ for a constant $c>0$. So the criteria hold for the ordinary shear.

### 5.3. Spatial profiles before projection

**Hand proof.** Consider an untruncated positive $C^1$ spatial profile $\rho(r)$ stratified on similar ellipsoids as in HK (10). Assume the spatial logarithmic slope $m(r)=-r\rho'(r)/\rho(r)$ is positive, bounded and nondecreasing with limits $`0\le\alpha<3`$ at zero and $`1<\beta<\infty`$ at infinity. Its projected profile, up to positive scale factors, is
```math
K(a)=\int_0^\infty \rho(\sqrt{a^2+z^2})\,dz.
```
This follows by $r^2=a^2+z^2$ in the Abel integral. Then $p$ is nondecreasing and
```math
p_0=\max(\alpha-1,0),\qquad p_\infty=\beta-1.\qquad\text{(G)}
```

To see this, integrate the slope bounds. For any sufficiently small $\epsilon>0$ and suitable positive constants, near 0 one has
$C_1 r^{-\alpha}\le\rho(r)\le C_2 r^{-\alpha-\epsilon}$, and near infinity
$C_3 r^{-\beta}\le\rho(r)\le C_4 r^{-\beta+\epsilon}$. In particular the integral converges. On compact $a$ intervals away from 0 differentiation is dominated by a constant times the integrable profile at the smallest $a$, since $m$ is bounded and $\partial_{\log a}\log\sqrt{a^2+z^2}=a^2/(a^2+z^2)$. This gives $`0<p(a)\le\beta`$.

Set $a=e^s,z=e^v$. The log integrand including the Jacobian is
```math
v+\log\rho\left(\exp\left(\tfrac12\log(e^{2s}+e^{2v})\right)\right).
```
The inner half log-sum-exp is convex by the variance calculation in §4. The outer function $w\mapsto\log\rho(e^w)$ is concave and decreasing since its derivative is $-m(e^w)$. Applying decrease and then concavity proves joint concavity. The transport argument of §4 on $\mathbb R$ with weak inequalities proves $p$ nondecreasing.

For clarity, $L(s)=\log K(e^s)$ satisfies $L(s)/s\to-p_0$ at $-\infty$ and $\to-p_\infty$ at $+\infty$ by averaging $L'$. At infinity $z=au$ in the two tail bounds gives positive constant multiples of $a^{1-\beta}$ and $a^{1-\beta+\epsilon}$ as lower and upper bounds, since both power exponents in $\rho$ exceed 1. At zero a fixed interval $1\le z\le2$ gives a positive lower bound, improved for $\alpha>1$ to a multiple of $a^{1-\alpha}$ by $0\le z\le a$. For the upper bound take $z$ below a fixed small cutoff, splitting at $a$. Use $r\ge a$ below $a$ and $r\ge z$ above it. The rest is uniformly bounded by the tail integral of $\rho(z)$. This gives $O(1)$ if $`\alpha+\epsilon<1`$ and $O(a^{1-\alpha-\epsilon})$ if $\alpha+\epsilon>1$. Taking arbitrarily small $\epsilon$ avoiding equality proves (G), and choosing $`\alpha+\epsilon<3`$ proves (A) together with $p\le\beta$.

Thus this spatial class gives one pair for all shapes exactly when $\alpha\le1$ and $\beta\ge2$. It includes, for example, $\rho=r^{-\alpha}(1+r^\eta)^{-(\beta-\alpha)/\eta}$ with $`0\le\alpha\le1,\ 2\le\beta<\infty,\ \eta>0`$, by direct differentiation. NFW has $(\alpha,\beta,\eta)=(1,3,1)$.

### 5.4. Strictly decreasing density alone allows arbitrarily many pairs

**Hand proof.** Fix $q$ and use the linear functional
```math
T[K](a)=\int_0^1 W_q(t)K(at)dt-K(a).
```
For $P(a)=e^{-a^2}$, $`T[P](0+)=2q/(1+q)-1<0`$. At large $a$ the part $`0<t<1/a`$ contributes at least $q^2\exp(-1)/a^2$ before subtraction, so $T[P]>0$ eventually. Also $T[P]\to0$ by dominated convergence.

Suppose a finite positive sum of scaled Gaussians $K$ has alternating strict signs of $T[K]$ at a finite increasing list of radii, beginning negative and ending positive. Choose $\varepsilon>0$ small enough that adding $\varepsilon P(a/R)$ preserves every old sign for every $R$ (the absolute change is bounded by $2\varepsilon$). Choose $`0<b<B`$ with $`T[P](b)<0<T[P](B)`$. At $Rb,RB$ the new contributions are exactly $\varepsilon T[P](b),\varepsilon T[P](B)$, whereas the old ones tend to zero as $R\to\infty$. Taking $R$ sufficiently large appends two more signs, negative then positive. Induction and continuity give arbitrarily many distinct positive roots, each giving a pair. These are smooth finite-mass profiles, strictly decreasing for $a>0$, and are projections of positive sums of spatial Gaussians by the integral in §5.3. Thus even enforcing a single center, common axis ratio and strict spatial decrease cannot replace the slope restriction.

## Appendix. Direct check against the NFW closed forms

**Hand proof.** This verifies the agreement of the integral route with HK (25)–(37), (46), including which square root occurs in (25). Work off the foci first. Write
```math
C=z^2-d,\quad B=R(a)=qx+iy/q,\quad
\ell=\log\frac{az}{z+B},\qquad N=BF(a)+z\ell .
```
The log argument $a/(1+R(a)/z)$ has positive real part. The first radical in (25) must use $B$, continuous from $R(0)=z$ as the integration radius increases. Taking a fresh principal square root of $z^2-da^2$ can reverse the sign.

At fixed $z$ the primitive identity is
```math
\frac{d}{dr}\left(R(r)F(r)+z\log\frac{rz}{z+R(r)}\right)
=\frac{C r k(r)}{R(r)}.
```
Indeed $R'=-dr/R$, $rF'=k-F$ and the log derivative is $z/(rR)$. Multiplying the derivative of the whole expression by $rR$ gives $R^2k+z^2(1-F)=Cr^2k$. At 0 the two logarithmic terms cancel by §1 and $R=z+O(r^2)$. Hence (B) gives $A=4\kappa_s q N/C$, HK (25) after reduction. Since $z+B=(1+q)(x+iy/q)$,
```math
F=q f_1,\quad \ell=f_2-i f_3,\quad
f_2=\log(|z|/(1+q)),\qquad
f_3=\arctan\frac{(1-q)xy}{qx^2+y^2}
```
as in (32). For $q=1$ one obtains $A=4\kappa_s(F+\log(a/2))/z$ in reduced units, (26)–(27). On the respective axes the nonzero components are
```math
\frac{4\kappa_s x}{x^2-d}\big[q^2 F(|x|)+q f_2\big],\qquad
\frac{4\kappa_s y}{y^2+d}\big[F(|y|/q)+q f_2\big],
```
confirming (28)–(29) with nonnegative radius. For the full (30)–(31) set $X=x^2,\ Y=y^2,\ m=X+Y,\ P=X-Y-d,\ U=2xy,\ \Delta=P^2+U^2=[(x-e)^2+Y][(x+e)^2+Y]$. The real and negative imaginary parts of $N\bar C$ have coefficients
```math
\begin{array}{c|cc}
&\Re &-\Im\\ \hline
f_1 &x[q^2(X-d)+(1+d)Y]&y[(1-2d)X+Y+d]\\
f_2 &x(m-d)&y(m+d)\\
f_3 &-y(m+d)&x(m-d)
\end{array}
```
by multiplying $(q^2 x+iy)f_1+z(f_2-i f_3)$ by $P-iU$. The common factor is $4\kappa_s q/\Delta$.

To check the shear, let $\partial_z=(\partial_x-i\partial_y)/2$. By (33)–(34), $\partial_z A=\gamma_1-i\gamma_2$. In the primitive at fixed $r$, $\partial_z R=z/R$ and $\partial_z\log(rz/(z+R))=1/z-1/R$. Including the upper limit derivative $a_z=(x-iy/q^2)/(2a)$ gives
```math
N_z=1+\ell+\frac{z(1-a^2)+C a a_z}{B}k
=1+\ell+\left[\frac{q+q^{-1}}2(1-a^2)
+\frac{a^2-dX}{2q}\right]k.
```
For the last step use $C=B^2-d(1-a^2)$, $z-d a a_z=B(q+q^{-1})/2$ and $B a a_z=(a^2-dX)/(2q)$. In (37), substituting $F=1+(1-a^2)k$ gives
```math
f_0=1-q/2+(1-dX)k/(2q).
```
Thus $N_z=\ell+f_0+qF/2$, valid also at $a=1$. Differentiating $N/C$ gives
```math
\gamma_1-i\gamma_2=\frac{4\kappa_s q}{C^2}
\left[C f_0 + V f_1 -(z^2+d)(f_2-i f_3)\right],\qquad
V=\frac{q^2 C}{2}-2qzB.\qquad\text{(H)}
```
For an explicit coefficient check of (35)–(36), write $V=v+iw$ with
$v=2d(X-1)-(3+d)P/2,\ w=(d-3)U/2$.
After multiplying the bracket by $\bar C^2=P^2-U^2-2iPU$, the common factor becomes $4\kappa_s q/\Delta^2$. The $f_0$ coefficients are $\Delta(P,U)$. The $f_1$ coefficients are
```math
\begin{aligned}
v(P^2-U^2)+2PUw
&=2d(X-1)(P^2-U^2)-(3+d)P^3/2+6XY(d-1)P,\\
2PUv-w(P^2-U^2)
&=xy\{(m+d)[(5d-3)X-3(1+d)Y+(5-3d)d]-4dX(1+d)\}.
\end{aligned}
```
Finally $(z^2+d)\bar C^2=E-iU L$ with
$E=P(m^2-d^2)-8dXY$ and $L=(m+d)^2-4d(Y+d)$, so the pairs for $f_2,f_3$ are $(-E,-UL),(UL,-E)$. These reproduce both printed components.

On $x=0$ we have $C=-(Y+d)$, $f_3=0$, and $2V=(3+d)Y-dq^2$. Consequently
```math
K(|y|/q)(J_q(|y|/q)-1)
=\gamma_1(0,y)=\frac{2\kappa_s q}{(Y+d)^2}
\big[-2(Y+d) f_0+((3+d)Y-dq^2) f_1+2(Y-d) f_2\big].
```
The bracket is exactly the left side of HK (46) and the multiplier is strictly positive. This also explains how to use (46) if $a=1$. At either focus $C=0$ the continuous integral formulas (B)–(C) apply directly, so no roots were lost by division.

## Optional verification of the expansions

**Exact computation outside Lean.** Running `python3 -B coefficients.py` ([source](coefficients.py)) checks the deflection coefficient table, the real and negative imaginary coefficients of (H) against (35)–(36), and the minor-axis specialization to (46). It uses pairs of integers for complex multiplication, substitutes $q^2=1-d$ and doubles the $V$ coefficient to clear the fraction. The identities after clearing denominators are polynomials of degree at most 6 in each of $x,y$ and 4 in $d$ (each $C$ factor contributes at most $2,2,1$ and $2V$ at most $2,2,2$). The program tests all triples in $`\{0,\ldots,6\}^2\times\{0,\ldots,4\}`$, including the full two-variable grid at $x=0$ for (46). Success proves the polynomial identities by the univariate root bound applied successively in each variable. The grid extends outside the physical domain because only polynomial identities are checked. This supplements the hand expansions and cannot check the physical model, the calculus or transcription from the source.
