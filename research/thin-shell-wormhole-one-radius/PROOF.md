# One exceptional radius for a Schwarzschild thin-shell wormhole

**Hand result.** With the radial pressure derivative of (42), a positive finite response giving strict radial linear stability exists at every exterior equilibrium in the stated family except the Schwarzschild–Minkowski pair at radius $9M/4$. There the quadratic term vanishes for every response. **No upper bound is placed on the response $`\beta^2`$**, and the statement depends on this (see the end of Section 3). Sections 1–4 give a hand proof independent of the programs.

## 1. Statement and conventions · citation and interpretation

S. Danial Forghani, S. Habib Mazharimousavi and Mustafa Halilsoy, [*Asymmetric thin-shell wormholes*, Eur. Phys. J. C **78**, 469 (2018)](https://doi.org/10.1140/epjc/s10052-018-5776-2), [§4, p. 7, immediately after (42)](https://inspirehep.net/files/aa1692e5d4bb3efbc3cdbb75c71fb6ca#page=7), discussing Fig. 7, write

> The most important notion here is that now, for any radial distance, there are always positive values that β² could adopt.

This is an unnumbered observation. Read it as existence in the stable region marked S, using the strict test $V_{\rm eff}''(a_0)>0$ on p. 4 after (22). The caption on p. 8 explicitly includes $\epsilon=-1$ in panel (a). If one asks only whether a positive partial derivative can be assigned, that is possible even at the exception. If both masses must be positive, the stability assertion holds everywhere in the exterior.

Write $a$ for the equilibrium radius $a_0$ and $r$ for a nearby shell radius. By (40) and §4, p. 6, take

```math
m_1=M>0,\qquad m_2=(1+\epsilon)M,\quad \epsilon\ge-1,\qquad
2\max(m_1,m_2)<a<\infty,\qquad f_i(r)=1-2m_i/r.
```

By (27), (28) and (42), at equilibrium the equation of state $p=p(\sigma,r)$ has

```math
b=\beta^2=p_\sigma>0,\qquad \gamma=-p_r=1/(\pi M^2 x_0^2)=1/(\pi a^2),\qquad x_0=a/M.
```

The derivatives are partial. We allow any finite $b>0$, separately at each equilibrium, without a sound-speed cap. A local $C^1$ law through the required static stresses suffices. For instance $p=p_0+b(\sigma-\sigma_0)+(1/r-1/a)/\pi$ realizes any such data. The theorem concerns the authors' radial potential test only.

## 2. Deriving the curvature from the two junction conditions · hand proof

In the 2018 units $G=c=1$, put $A_i=\sqrt{f_i+\dot r^2}$, with proper-time dots. The wormhole orientation adds the two exterior contributions. Equations (12)–(13), p. 3, give

```math
4\pi r\sigma=-\sum_i A_i,\qquad
8\pi p=\sum_i\frac{f_{i,r}+2\ddot r}{2A_i}-4\pi\sigma .
```

Taking a time derivative of the first equation and using the second gives
$4\pi(r\dot\sigma+\dot r\sigma)=-\dot r(8\pi p+4\pi\sigma)$.
Use the resulting radial conservation equation (15) as the local ODE through the static data. This avoids division by a vanishing speed at equilibrium.

Use $t=r/a$, $S=4\pi a\sigma$, $P=4\pi a p$ and $V(t)=V_{\rm eff}(at)$, with $a$ fixed. Primes on scaled functions denote $d/dt$. The notation $V_{\rm eff}''(a)$ retains the physical radius derivative. Write $P(t)=\mathcal P(S(t),t)$ along the ODE. Then

```math
tS'=-2(S+P),\qquad
\mathcal P_S\big|_0=b,\qquad \mathcal P_t\big|_0=-4\pi a^2\gamma=-4.
```

Here $`\mathcal P(S,t)=4\pi a\,p(S/(4\pi a),at)`$. The subscript 0 means $t=1$ at the static stresses. For comparison, let $S_s(t),P_s(t)$ be the stresses required to hold the shell static at each $t$, with masses fixed. Put

```math
z_i(t)=\sqrt{1-2m_i/(at)},\qquad g=z_1+z_2,\qquad u=z_1(1),\quad v=z_2(1).
```

Setting speed and acceleration to zero in the junction conditions yields

```math
S_s=-g/t,\qquad P_s=(g'+g/t)/2,\qquad tS_s'=-2(S_s+P_s).
```

The static comparison curve need not obey the chosen equation of state. Choose $S(1)=S_s(1)$ and $P(1)=P_s(1)$. Their density difference $E=S-S_s$ satisfies

```math
tE'=-2(E+P-P_s),\qquad E(1)=E'(1)=0.\qquad\text{(1)}
```

The energy normalization in (16) is $\dot r^2/2+V=0$. Thus the first junction condition gives the unsquared equation

```math
F(t,V)=\sum_i\sqrt{z_i(t)^2-2V}+tS(t)=0.
```

Here $F(t,0)=tE(t)$, and $F_V(1,0)=-L$, where $L=1/u+1/v>0$. The radicands are strictly positive nearby. The implicit function theorem gives the local branch $V(1)=0$. More explicitly, rationalizing each square-root difference gives

```math
tE=V\sum_i\frac{2}{z_i+\sqrt{z_i^2-2V}}.\qquad\text{(2)}
```

The multiplier of $V$ tends to $L$. Thus $V'(1)=0$, $LV''(1)=E''(1)$, and at any higher first nonzero order the same rule relates the leading Taylor coefficients. This derivation uses neither the lengthy expression (23) nor a division by the response coefficient.

For each $z=z_i$, $tz'=(1-z^2)/(2z)$. Consequently
$P_s=\sum_i(z_i+z_i^{-1})/(4t)$ and

```math
P_s'=-\frac{H(t)}{2t^2},\qquad H(t)=\frac14\sum_i(z_i^{-3}+3z_i).
```

Indeed the derivative of $(z+z^{-1})/(4t)$ times $8t^2$ is
$-(1-z^2)^2/z^3-2(z+z^{-1})=-z^{-3}-3z$.
Set $H=H(1)$ and

```math
D=g'(1)-g(1)=\tfrac12(1/u+1/v-3u-3v)
=\frac{(u+v)(1-3uv)}{2uv}.
```

Then $S'(1)=-D$ and $P'(1)=-bD-4$. Differentiating (1) gives $E''(1)=-2(P'(1)-P_s'(1))$, so

```math
\boxed{L a^2 V_{\rm eff}''(a)=8-H+2bD.}\qquad\text{(3)}
```

For general equilibrium $\gamma$ the 8 is $8\pi a^2\gamma$. Increasing $\gamma$ at fixed geometry and response strictly raises the curvature. The slope of $a^2 V_{\rm eff}''$ with respect to $b$ is $1-3uv$ and can have either sign.

## 3. All exterior masses and radii · hand proof

The parameters fill exactly $`0<u<1`$, $`0<v\le1`$. The inverse is $a/M=2/(1-u^2)$ and $1+\epsilon=(1-v^2)/(1-u^2)$. This includes equal masses and either ordering of unequal positive masses.

If $`uv<1/3`$, then $D>0$. Any $b>\max(0,(H-8)/(2D))$ works. In particular the pressure response may need to be large. On the flat side $v=1$, the threshold grows as $1/(4u^2)$ as $u\downarrow0$. No single finite cap works throughout the family.

For $uv\ge1/3$ we claim $H\le8$, with equality only at $(1/3,1)$. The function $z^{-3}+3z$ decreases strictly on $(0,1]$ since its derivative is $3(1-z^{-4})$. Reducing $u$ to $1/(3v)$ increases $H$ strictly if $uv>1/3$. On $uv=1/3$, put $s=u+v$. Then

```math
2/\sqrt3\le s\le4/3,\qquad
4H=27(u^3+v^3)+3s=27s^3-24s .
```

The lower bound follows from the arithmetic-geometric mean inequality, the upper from $(1-u)(1-v)\ge0$. The polynomial has derivative $81s^2-24>0$ there and value 32 at $4/3$. Equality requires $u=1$ or $v=1$, hence $v=1$ because $`u<1`$. This proves the claim.

* If $uv>1/3$, then $`D<0`$ and the full interval is $`0<b<(8-H)/(-2D)`$.
* If $uv=1/3$ and both masses are positive, every $b>0$ works.
* If $uv=1/3$ and $v=1$, then $D=0$ and $H=8$. Equation (3) gives zero for **every** finite $b$. Now $u=1/3$ means $a=9M/4$, safely outside $2M$, and $v=1$ means $\epsilon=-1$.

This proves the classification.

**With a cap the statement fails on a band.** With a cap such as $\beta^2\le1$ the statement fails on a whole band of radii. On the flat side every stabilizing value for $`2M<a<9M/4`$ exceeds 5, since there $D>0$ and the threshold $`b_*=(H-8)/(2D)`$ satisfies
```math
b_*-5=\frac{(1-3u)(1+6u+7u^2)}{4u^2(1+u)}>0\qquad(0<u<1/3).
```
So with $`0<b\le1`$ the test fails for all $`2M<a\le9M/4`$ at $\epsilon=-1$. For equal masses it fails for $`2M<a\le2.2938\ldots M`$, where $`b_*=1`$ (numerically). The 2018 paper relates $\beta$ to the speed of sound, so a reader may well want such a cap.

**The edge of the family.** For $`\epsilon<-1`$, which the paper excludes, $H>8$ on $uv=1/3$ and the curvature there is negative for every $b$. So the exception sits at the edge of a region where the statement fails outright.

A non-strict $V''\ge0$ test would include the exceptional point, but would leave the linear restoring term zero.

### Relation to the 2019 continuation · citation and hand check

In [*Discontinuity Problem in the Linear Stability Analysis of Thin-Shell Wormholes*](https://doi.org/10.1140/epjp/i2019-12771-2), Eur. Phys. J. Plus **134**, 342 (2019), the same authors already identify the vanishing denominator $\sigma'_0$ and its connection to $\sigma_0+p_0=0$ for areal radius. See [v1, (13)–(16), pp. 3–4](https://arxiv.org/pdf/1903.02035v1#page=3) and [v2, (13)–(17), pp. 3–4](https://arxiv.org/pdf/1903.02035v2#page=3). In our notation $S_s(1)+P_s(1)=D/2$. Squaring $uv=1/3$ in the exterior gives

```math
4x_0^2-9(2+\epsilon)x_0+18(1+\epsilon)=0,\qquad
x_{0,+}=\tfrac38\left[3(2+\epsilon)+\sqrt{9\epsilon^2+4\epsilon+4}\right].
```

The product $uv$ increases strictly from 0 to 1 as $a$ runs through the exterior, and the quadratic is negative at the outer horizon, so only the larger root applies. This reproduces their formula for $\epsilon\ge0$. Interchanging mass labels covers the other positive ratios. Its continuous extension to $\epsilon=-1$ gives $9/4$ directly.

Section IV in both versions already explains cancellation of the numerator by tuning the radial pressure derivative, with a symmetric Schwarzschild example and credit to [Varela (2015)](https://doi.org/10.1103/PhysRevD.92.044002). In (3) cancellation on $D=0$ means $8\pi a^2\gamma=H$, in 2018 units. At every radius tuned this way, including the authors' example $a=3m$, the curvature vanishes for all $\beta^2$. What is new here is that (42), which was not tuned for this purpose, meets the condition at exactly one point of the family.

On the flat slice $v=1$ the marginal value for $u\ne1/3$ simplifies to

```math
b_* = \frac{H-8}{2D}
=\frac{1-28u^3+3u^4}{4u^2(1+u)(1-3u)}
=\frac{1+3u+9u^2-u^3}{4u^2(1+u)} .
```

It tends to 5. This finite continuation of a plotted curve cannot decide the strict inequality at the missing radius. At that radius the entire vertical line is marginal in the quadratic test.

## 4. Beyond quadratic order at the exception · hand proof

**Extra assumption here only.** Suppose (42) holds as a local law $-p_r(\sigma,r)=1/(\pi r^2)$ in a neighborhood, with an equation of state of class $C^3$ for the cubic term below and $C^4$ for the quartic. Then $\mathcal P(S,t)=B(S)+4/t$ for a function $B$ of the same class with $B'(S_0)=b$. No linearity of $B$ is needed. The cubic term needs only $p_{rr}=2/(\pi a^3)$ at the equilibrium. The quartic term at $b=5$ also needs $p_{rrr}=-6/(\pi a^4)$ and $p_{\sigma r}=0$ there. Second and higher density derivatives never enter through this order. Put $x=t-1=(r-a)/a$.

At $u=1/3,v=1$ we have $L=4$, $S_0=-4/3$, $P_0=4/3$, $S'(1)=0$, $P'(1)=-4$. Differentiating $tS'=-2(S+P)$ once and twice yields

```math
tS''=-3S'-2P',\qquad tS'''=-4S''-2P'' .
```

All subsequent derivative values are at 1. Thus $S''=8$, $P''=8b+8$, $S'''=-48-16b$ and $P'''=bS'''-24$. Terms involving higher derivatives of $B$ contain a factor $S'$ through this order.

For the comparison curve, $z_2=1$ and $z_1^2=1-8/(9t)$, giving $z_1'=4/3$ and $z_1''=-8$. Hence $H=8$, $H'=-60(4/3)=-80$ and $H''=729(4/3)^2+(-60)(-8)=1776$. Using $P_s'=-H(t)/(2t^2)$ gives

```math
P_s''=H-H'/2=48,\qquad P_s'''=-H''/2+2H'-3H=-1072.
```

Since $E=E'=E''=0$, differentiating (1) twice gives $E'''=-2(P''-P_s'')=80-16b$. Equation (2) now gives

```math
V(1+x)=\frac{2}{3}(5-b)x^3+O(x^4).
```

For $`b<5`$ the potential is negative just inside and positive just outside, with signs reversed for $b>5$. For $b=5$, $E'''=0$, $S'''=-128$ and $P'''=-664$. A third differentiation of (1) gives $E''''=-5E'''-2(P'''-P_s''')=-816$. Thus

```math
V(1+x)=-\tfrac{17}{2}x^4+O(x^5)\qquad (b=5).
```

This is a flat local maximum.

**The other natural law: $`\gamma`$ constant.** If instead $`\gamma`$ is held constant near the throat, the leading term is $`\tfrac23(6-b)x^3`$, and at $`b=6`$ it is $`-\tfrac{19}3x^4`$. Neither law gives a local minimum. The 2019 paper writes its relation for constant $`\gamma_0`$, so this version is at least as natural as the first. The critical response, 5 or 6, is therefore a property of the chosen law and not of the throat. Both cases follow from the general expansion, computed symbolically by the referee ([audit/derive.py](audit/derive.py)). With the derivatives of $`\mathcal P(S,t)`$ taken at the exception,
```math
V=-\tfrac1{12}(\mathcal P_{tt}+8b-48)x^3
-\tfrac1{48}(\mathcal P_{ttt}+24\mathcal P_{St}+11\mathcal P_{tt}-2b\mathcal P_{tt}-16b^2+56b+544)x^4+\cdots .
```
The law $1/(\pi r^2)$ has $\mathcal P_{tt}=8$, $\mathcal P_{ttt}=-24$, $\mathcal P_{St}=0$. Constant $\gamma$ has all three equal to zero.

Under either local law none of these potentials has a local minimum at the exception. These are local shape statements. We make no nonlinear dynamical stability claim.

**If (42) specifies only the equilibrium derivative**, the higher orders are undetermined. Add $kx^2$ to the scaled pressure law. The same $b,\gamma$ and quadratic test remain, while $P''$ increases by $2k$ and the cubic coefficient of $V$ changes by $-k/6$. With $b=5$ and $k=0$, adding $\ell x^3$ changes the quartic coefficient by $-\ell/8$, and a mixed derivative $\mathcal P_{St}$ changes it by $-\mathcal P_{St}/2$. Both signs are possible. Thus the extra assumption matters even for a qualitative interpretation.

## 5. Independent checks

**Exact computation.** [exact.py](exact.py) uses fractions and ordinary series coefficients, with the density ODE and the explicit 2018 potential (17). For $W=tS$, $f_i=z_i^2$ that expression is

```math
8V=2(f_1+f_2)-W^2-(f_1-f_2)^2/W^2 .
```

It follows also by taking the sum and difference of the radicals in the first junction condition. The program forms the series by multiplication and long division. The first 242 comparisons check (3) as a rational identity. Here is why this small grid suffices for that algebraic check.

Let $q=uv$ and $s=u+v$. In powers of $x$, $W_0=-s$ and $W_1,W_2$ have denominator $q$ up to constants and numerators of total degree at most 3 in $u,v$. Indeed $S_0=-s$, $P_0=(s+s/q)/4$, $S_1=-2(S_0+P_0)$ and $2S_2=-3S_1-2(bS_1-4)$, where numbered terms here denote ordinary series coefficients. Then $W_j=S_j+S_{j-1}$ for $j=1,2$. Only $W_2$ depends on $b$, affinely. Through order two the reciprocal square has terms with denominators $s^2,s^3,s^4$ multiplying respectively constants, $W_1$ or $W_2$, and $W_1^2$. The coefficients of $(f_1-f_2)^2$ have degree at most 4. Multiplying the curvature difference by $q^2 s^4$ therefore gives a polynomial of total degree at most 10, affine in $b$. The same bound for the predicted curvature follows from $(8-H)q/s+b(1-3q)$. The 11 distinct values of each variable in a Cartesian grid and two distinct responses force this polynomial to vanish by univariate interpolation successively in each variable.

A second grid checks the stability intervals on 210 pairs, including five with zero slope. At the endpoint the script expands through degree four, including changes of the pressure law. See [exact.out](exact.out). The continuum inequalities and general higher-order conclusions above are hand proofs.

**Numerical evidence only.** [numerical.py](numerical.py) starts afresh with masses, radii and the static junction conditions. It integrates for $\pi\sigma$ by fourth-order Runge–Kutta in physical radius and bisects the unsquared equation for $V$ at each displaced radius with 76-digit decimal arithmetic. The analytic curvature enters only for comparison. The tests include both sides of the flat exception, a small positive second mass, unequal and equal masses on $D=0$, reversed mass ordering, the near-horizon regime and large radii. For the endpoint the script also doubles the integration steps and changes the nonlinear density dependence. See [numerical.out](numerical.out). These are convergence checks without rigorous rounding bounds. Neither program uses Lean.
