# The two isothermal Schwarzschild wedges

## Statement and notation

Mitra, Chakraborty, Tarafdar and Das, [arXiv:2111.13592v2, §§5.1–5.2](https://arxiv.org/pdf/2111.13592v2#page=20), mark the region with three critical points between OA and OB on pp. 20 and 22. We make this precise for **distinct critical radii** outside the horizon. This resolves which part of the boundary to include and extends the calculation beyond the plotted window.

Write $`s=c_s^2,\ L=\lambda^2,\ x=r-2`$. Take $`0<s<1/20,\ 0<L<27`$. Use $`k=1`$ for constant height and $`k=2`$ for conical (quasi-spherical) flow. Set

```math
 a=1-s,\qquad b=ks,\qquad c=1-b,\qquad
 N=(x+2)^3(a-bx),\quad V=x(cx-s),\quad P=LV-N.
```

The quartics in Eqs. 60 and 65 are $`2P`$. In descending powers of **r** the coefficients of $`P`$ are

```math
 (A,B,C,D,E)=
 (ks,-1-(2k-1)s,L(1-ks),L((4k-1)s-4),L(4-(4k-2)s)).
```

The common radial denominator factor in Eqs. 57 and 62 is safe since

```math
 r^3-L(r-2)=(r-3)^2(r+6)+(27-L)(r-2)>0\quad(r>2).
```

At $`u=c_s`$, the remaining numerator condition there is exactly $`P=0`$. At $`r=3`$ the denominator factor equals $`27-L`$, which gives the converse. This is a local algebraic condition only. See also the [extension through one third](higher-sound.md).

**Direct test.** Put

```math
 I=12AE-3BD+C^2,\qquad
 J=72ACE+9BCD-27AD^2-27B^2E-2C^3,\qquad
 Q=(4I^3-J^2)/(27L^2).
```

Then the complete list of exterior multiplicities, without regard to order, is

| Condition | Multiplicities |
|---|---|
| $`Q>0`$ | 1, 1, 1 |
| $`Q<0`$ | 1 |
| $`Q=0,\ I\ne0`$ | 1, 2 |
| $`Q=I=0`$ | 3 |

**Wedge description.** Define $`F=N/V`$ on $`x\ge1`$ and the cubic

```math
 H=ux^3+vx^2+wx+z,\quad
 (u,v,w,z)=(-2bc,(a+2b)c+3bs,-2a(s+2c),2as).
```

Here $`u`$ denotes a coefficient only. Let $`t`$ and $`h`$ be the respective unique zeros in $`(0,1/20)`$ of the following polynomials in $`s`$.

| $`k`$ | $`T_k`$ for the tip $`t`$ | $`E_k`$ for the edge $`h`$ |
|---|---|---|
| 1 | $`4-122s+165s^2-133s^3+32s^4`$ | $`16-1560s+2307s^2-1712s^3+588s^4`$ |
| 2 | $`4-242s+819s^2-1017s^3+432s^4`$ | $`16-3096s+11043s^2-13554s^3+6075s^4`$ |

For $`s<t`$ let $`x_-<x_+`$ be the two roots of $`H`$ above 1, and put $`L_\pm=F(x_\pm)`$. There are three distinct roots precisely when

```math
 s<t,\qquad L_-<L<\min(27,L_+).
```

At either fold lying in the domain there is a double and a simple root. The double root is the smaller radius at $`L_-`$ and the larger at $`L_+`$. The lower fold is always in the domain. The upper fold enters through 27 at $`s=h<t`$, lying in the domain only for $`h<s<t`$. Both levels decrease strictly to the same limit at $`t`$.

At $`s=t`$ put

```math
 m=\frac{9uz-vw}{2(v^2-3uw)},\quad r_*=m+2,\quad L_*=F(m).
```

The point $`(t,L_*)`$ is an ordinary cusp with a triple exterior root. All remaining cases have one simple exterior root.

The following are **strict lower endpoints**. Add one unit in the final displayed place for the strict upper endpoint. The positive angular momentum is shown. Negative angular momenta reflect the diagram.

| model | $`h`$ | $`t`$ | $`r_*`$ | $`L_*`$ | $`\sqrt{L_*}`$ |
|---|---|---|---|---|---|
| constant | 0.010415607094758048 | 0.034337773350117197 | 9.548505932289 | 11.230505875172 | 3.351194693713 |
| conical | 0.005266241583920613 | 0.017548588567670424 | 9.507203563706 | 11.388917201555 | 3.374746983339 |

## Proof of the direct test

For $`r\le0`$ all terms of $`P`$ are nonnegative with positive constant term. For $`0<r<2`$, $`V'=2cx-s<0`$ and $`N'=r^2(3a+6b-4br)>0`$ since $`3a-2b>0`$. Hence $`P`$ decreases strictly with strictly negative derivative from positive to negative, giving one simple interior root. At infinity $`P`$ is positive, giving at least one exterior root. This argument also holds at $`L=27`$ for the polynomial.

The discriminant in $`r`$ equals $`(4I^3-J^2)/27=L^2 Q`$, by expanding the quartic resultant with its derivative and dividing by the leading coefficient. Every term contains $`L^2`$, and the coefficient of $`L^5`$ is $`-4ks(1-ks)^3s^2`$, so $`Q`$ is a cubic in $`L`$. For simple roots the squared Vandermonde product times the sixth power of the leading coefficient is positive for four real roots and negative for two real roots and one conjugate pair (the difference within that pair contributes a negative square). These are the only possibilities. If the discriminant vanishes, the simple interior root leaves room only for a real exterior double or triple root. Translate the multiple root to zero. Expansion shows that $`I`$ is unchanged by translation. Now $`D=E=0`$, so $`I=C^2`$ vanishes exactly at order three. This proves the direct test.

## Proof of the fold geometry

For $`0<x\le1`$ we have

```math
 P=(L-27)V-\{27x(1-x)+(a-bx)(1-x)^2(x+8)\}.
```

If $`V\le0`$, use $`P=LV-N<0`$ directly. Otherwise this display gives strict negativity for $`L<27`$. Thus the exterior roots are exactly the intersections $`F=L`$ above 1. Here $`F(1)=27`$, $`F(a/b)=0`$, and $`F<0`$ thereafter.

Differentiation gives

```math
 V^2 F'=(x+2)^2 H,\qquad
 H=2(x-1)(a-bx)(cx-s)-(x+2)x(1-s-b).
```

In particular any stationary point above 1 has $`x<a/b`$. Also $`H(0)>0,\ H(1)=-3(1-s-b)<0`$. In fact $`H<0`$ throughout $`[1,4]`$, since

```math
 H=acx(x-4)+bx^2[3s-2c(x-1)]-2as(x-1).
```

On $`[2,4]`$ the bracket is negative. On $`[1,2]`$ it is below 1, and $`ac(x-4)+bx<0`$ by $`ac>1/2,\ b<1/10`$.

Take a real root $`e\in(0,1)`$. Factor

```math
 H=(-u)(x-e)\big[W-(x-M)^2\big],\qquad M=(-v/u-e)/2.
```

We have $`v\ge ac> 3(-u)`$ since $`a>6b`$, hence $`M>1`$. The sign at 1 implies $`W<(1-M)^2<(e-M)^2`$, so $`e`$ is simple and any remaining real roots are above 1. Expansion yields

```math
 \operatorname{disc}_x H
 =4u^4((e-M)^2-W)^2 W
 =4(1-s)(1-(k+1)s)^2 T_k(s).
```

Consequently $`W`$ has the sign of $`T_k`$. Both $`T_k`$ decrease strictly on the stated interval and change sign there. For example, their derivatives are bounded above by
$`-122+330/20+128/20^3`$ and $`-242+1638/20+1728/20^3`$, both negative. Their signs at 0 and $`1/20`$ are respectively positive and negative.

Below $`t`$, the three successive intervals cut out by $`M\pm\sqrt W`$ give strict decrease, increase, decrease of $`F`$. Both stationary levels are positive and $`L_-<27`$. The intermediate value theorem gives exactly the asserted counts, including equality by counting each endpoint once. Above $`t`$ the graph strictly decreases, and at $`t`$ it still does so, with a single horizontal tangent. At that tangent $`H=u(x-e)(x-m)^2`$, which by comparing coefficients gives the formula for $`m`$ and $`v^2-3uw=u^2(m-e)^2>0`$. Since $`P=V(L-F)`$ and $`F'`$ is a nonvanishing factor times $`H`$, each simple stationary zero gives order two at its level, and the double stationary zero gives order three. This also proves $`0<L_*<27`$.

The root $`e`$ varies smoothly by simplicity and uniqueness. Thus $`M,W`$ are continuous through the tip and both folds tend to it. On each smooth branch differentiation of its level gives

```math
 \frac{d L_\pm}{ds}=F_s(x_\pm)
 =-\frac{(x+2)^3(1+kx)x(x-1)}{V^2}\bigg|_{x=x_\pm}<0.
```

As $`s\downarrow0`$, $`H\to x(x-4)`$ on compact intervals. The simple root at 4 continues to the first fold (positive slope there), so $`L_-\to 27/2`$. The second root tends to infinity by the sum of roots. For any fixed $`X>4`$, eventually $`L_+\ge F(X)\to(X+2)^3/X^2`$, so $`L_+\to\infty`$. In particular the infimum of positive angular momenta admitting three distinct roots in this box is $`\sqrt{L_*}`$, unattained.

For the exact cutoff, substitute $`L=27`$ into the discriminant of $`P`$, obtaining $`19683 E_k(s)`$. At this excluded edge the polynomial has a simple root at $`x=1`$ by $`H(1)<0`$, none in $`(0,1)`$ by the previous identity and still one simple interior root. Thus a discriminant zero here can only occur at the upper fold. Conversely that fold at level 27 forces a zero. Strict monotonicity and the limits prove exactly one crossing. This argument concerns the polynomial at the edge, where the physical denominator does vanish at 3. It does not add the edge to the domain.

## Cusp rank and local type

At the triple point $`P=P_x=P_{xx}=0,\ P_{xxx}\ne0`$ by the order computation. The parameter determinant, columns $`(L,s)`$, is

```math
 P_L P_{xs}-P_s P_{xL}=V P_{xs}-V'P_s=-(x+2)^2H_s
```

there, by differentiating $`VP_x-V'P=-(x+2)^2H`$ at fixed $`L,x`$. The extra product-rule terms $`V_s P_x-V_{xs}P`$ vanish here. For $`x>4`$, the two upper bounds for $`H_s`$ obtained by differentiating the displayed coefficients are respectively

```math
 -1.8x^3+0.2x^2+6x+2,\qquad -3.2x^3+x^2+10x+2.
```

Both are negative by division by $`x^3`$ and comparison at 4. Thus the determinant is positive.

For completeness, the simple interior root continues analytically by the implicit function theorem. Divide out its linear factor and the leading coefficient. Depress the remaining monic cubic by a parameter-dependent translation to $`y^3+p y+q`$, with $`y=p=q=0`$ at the triple root. Write $`P=U(y^3+p y+q)`$ with $`U\ne0`$ there. Differentiating at fixed $`x`$ in the parameters gives $`dP=U\,dq`$ and $`dP_x=U_x\,dq+U\,dp`$ there since $`y_x=1`$. The rank just proved makes $`(p,q)`$ local coordinates. The multiple-root locus is therefore the ordinary semicubical cusp $`4p^3+27q^2=0`$, parametrized by $`(-3v^2,2v^3)`$. Away from it each double root is an ordinary fold since $`P_L=V>0`$ and $`P_{xx}\ne0`$.

## Exact finite verification

All enclosures above use rational endpoints. The [certificate](checks/certificate.json) and [standalone checker](checks/check.py) verify the identities by coefficient formulas and interpolation, isolate the indicated roots by Sturm's theorem and evaluate rational functions there by exact signs. The interpolation grids cover degrees at most eight in $`s`$, seven in $`L`$, and six in $`x`$ where used. The derivative and mapping checks are polynomial identities, with the latter affine in $`L`$. The checker compares the expanded discriminant to the invariant expression and computes the Sylvester determinant by rational elimination.

At an algebraic parameter, coefficients are reduced modulo its defining polynomial. For signs the checker encloses each remainder by rational interval arithmetic, bisecting the isolator if necessary. A vanishing remainder is exact. A common factor can also be certified by a gcd and a Sturm count on the isolator. No division in a possibly reducible quotient ring is required. In the radial Sturm chain each elimination multiplies the dividend by the absolute leading coefficient of the divisor before canceling the top term. This gives positive multiples of the usual signed remainders. Variation at 2 minus variation at positive infinity counts distinct exterior roots, including for a nonsquarefree polynomial (divide the chain by its final gcd, which changes neither endpoint variation). The last degree also checks the total multiplicity excess.

The following are the verified distinct-root counts for **each** model. Fold entries use the exact level at an isolated root of $`H`$. At the tip the level is the rational function of the isolated $`t`$ above.

| $`s`$ | levels in increasing order | counts |
|---|---|---|
| $`1/250`$ | $`10,L_-,14`$ | 1,2,3 |
| $`h`$ | $`10,14,27`$ | 1,3,2 |
| $`1/(50k)`$ | $`10,L_-,324/25,14,L_+,18`$ | 1,2,3,3,2,1 |
| $`t`$ | $`10,L_*,14`$ | 1,1,1 |
| $`1/25`$ | 14 | 1 |

The 27 entry is solely an edge check. These specializations exercise the cells and boundary types. The preceding graph proof covers every real parameter, independently of the samples.

## Temperature and scope

Equation 55 uses natural units. Restoring the speed of light for dimensionless $`s`$, let $`C_T=\mu m_H c_{\rm light}^2/k_B`$, so $`T_{\rm Kelvin}=C_T s`$. Each tip temperature is $`C_T t`$. The test slices $`s=1/50`$ and $`1/100`$ are rational test values and are not identified with the paper's example temperatures. The drawn right edges of Figs. 5 and 6 match the upper fold for $`\mu=1/2`$, or $`C_T\approx5.44\times10^{12}`$ K with the proton mass for $`m_H`$. No proof step uses this value.

Independently of that conversion, the authors' own examples give approximate angular momentum intervals 3.48–3.63 and 3.50–3.67 at temperatures inside their respective [Table 2](https://arxiv.org/pdf/2111.13592v2#page=27) windows. Both contain 3.6 below the tabulated lower entries 3.67 and 3.66. Those entries are the foot of the drawn left edge, not lower bounds over the whole wedge. The rational tests verify three roots at 3.6 in the specified sound-speed slices. Neither these counts nor the cusp classification constructs a global transonic branch, determines a shock, or tests stability.
