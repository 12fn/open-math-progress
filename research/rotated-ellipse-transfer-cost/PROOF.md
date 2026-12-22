# How much can the simple two-impulse transfer cost?

**Results.** The simple transfer is compared with the best coplanar transfer that uses two impulses and one intermediate ellipse. The ratio of the two costs is $`R`$.

1. On an explicit path to eccentricity 1 and rotation 0, $`R\sim1/(2x)`$, where $`1-e\sim x^2/2`$ (§3).
2. For fixed eccentricity $`0<e<1`$ the ratio tends to an explicit limit $`M(e)/2`$ as the rotation tends to zero (§5).
3. Rigorous bounds at finite angles, evaluated in [NUMERICS.md](NUMERICS.md).

That $`R`$ is unbounded is a short consequence of known ingredients. At a fixed rotation of 60° let $`e\to1`$. Then the simple cost stays positive: in the units of §1 it tends to $`3-\sqrt6`$ for the elliptic branch and to $`\sqrt2-1`$ for the cheaper formula, whose transfer orbit is not an ellipse there. Circularizing at apoapsis and restoring the eccentricity at the rotated apoapsis is a publicly described maneuver, see [this discussion](https://space.stackexchange.com/questions/19910/optimal-change-of-argument-of-periapsis). It costs $`2(\sqrt{1-e}-(1-e))\to0`$. The content here is the rate, the limit at small rotations and the bounds.

Avendaño, Martín-Molina, Martín-Morales and Ortigas-Galindo correctly describe their **finite scan** in §6.1. Their sentence is about the plotted comparison on that grid. Here we study the limit outside it, with an explicit elliptic transfer and a matching bound for every in-plane two-impulse competitor. Nothing here is checked in Lean and no human expert has reviewed it.

## 1. Model and comparator [citation and hand derivation]

The reference is [Algebraic Approach to the Minimum-Cost Multi-Impulse Orbit-Transfer Problem](https://doi.org/10.2514/1.G001598), *J. Guidance, Control, and Dynamics* **39** (2016), 1734–1743. All numbering here uses [arXiv:1508.02243v1](https://arxiv.org/pdf/1508.02243v1). The exact comparison clause in the unnumbered last paragraph of §6.1, p. 15, concerning (30) and Fig. 4, reads

> they are no more than 10% worse for eccentricities below 0.6 and up to a 55% worse for higher eccentricities

Page 14 specifies eccentricities 0.1 through 0.9 by tenths, rational approximations to 5° through 175° by fives and a separate 180° case. [The numerical comparison](NUMERICS.md) distinguishes the plotted formula from an ellipticity check. The limiting example satisfies that check on **both** branches.

Take ordinary Kepler motion, a common focus, prograde initial and final ellipses of the same size and eccentricity, and free contact points and time. Use one nondegenerate coplanar transfer ellipse, in either sense. There are exactly two velocity jumps, possibly zero. The cost is the sum of their Euclidean lengths. For common semilatus rectum $`p`$ and gravitational parameter $`\mu`$, lengths and velocities below are in units of $`p`$ and $`\sqrt{\mu/p}`$ respectively. The ratio is scale independent.

By §§2–3, (6)–(18), and the specialization on p. 10, in these units an orbit has a signed scalar $`L`$ (reciprocal signed angular momentum) and a vector $`S`$ in the plane, with $`|S|<|L|`$. Its eccentricity is $`|S|/|L|`$. At radial direction $`(X,Y)`$, put $`t=(-Y,X)`$. The inverse radius and velocity are

```math
q=L^2+L S\cdot t,\qquad V=S+Lt.
```

The two endpoint orbits have $`L=1`$ and

```math
s_\sigma=(\sigma a,b),\qquad
a=e\sin(\alpha/2),\quad b=e\cos(\alpha/2),\quad
0<e<1,\quad 0<\alpha\le\pi.
```

Use $`\sigma=+1`$ first, then $`-1`$. Their eccentricity vectors are $`(b,-\sigma a)`$, so the rotation is indeed $`\alpha`$. A transfer uses the same $`L,S`$ at both contacts but may use independent unit vectors $`t_\sigma`$. Suppress the index at one contact. The conditions and the difference “transfer velocity minus endpoint velocity” are

```math
q=1+s_\sigma\cdot t=L^2+L S\cdot t,
\qquad D=S-s_\sigma+(L-1)t.
\qquad\text{(1)}
```

The second actual jump has opposite sign to this convention. Write $`C=|D_+|+|D_-|`$, and let $`C_*`$ be its infimum. Equation (1) suffices for contact. A nondegenerate ellipse with a specified sense of motion visits both directions in the required order, adding a revolution if necessary. No rendezvous, coast-time, minimum-altitude or perturbation constraint is imposed.

For the simple solutions of (30), p. 11, take $`t_\sigma=(\eta\sigma,0)`$, $`S=(0,b)`$, $`L=\sqrt{1+\eta a}`$, where $`\eta=\pm1`$. Direct substitution in (1) gives

```math
B_\eta=2|1+\eta a-\sqrt{1+\eta a}|
      =\frac{2a\sqrt{1+\eta a}}{1+\sqrt{1+\eta a}}.
\qquad\text{(2)}
```

This computes the cost from the stated **positive** $`L`$ on both branches. In reading the linked signs on the printed cost line, the velocity calculation fixes the subtraction of the root even for $`1+a`$. The next line on p. 11 prints $`|s_{0x}|>f_1`$, where $`2|s_{0x}|>f_1`$ is meant. The conclusion there, that these transfers beat (29), is right. The plus branch is always elliptic. The minus branch is cheaper by monotonicity of $`z/(1+z)`$ for $`z>0`$, and elliptic exactly when $`b^2<1-a`$. Define $`B`$ as the cheaper admissible cost, and $`R=B/C_*`$. Both formulas have $`B_\eta/a\to1`$ as $`a\to0`$. Neither is the single intersection burn (29), which costs $`2a`$.

## 2. A uniform bound from the two contacts [hand proof]

Taking the scalar product in (1) gives

```math
D\cdot t=q(1/L-1),\qquad
S-s_\sigma=D+\frac{L}{q}(D\cdot t)t .
\qquad\text{(3)}
```

Write $`x=\sqrt{1-b^2}`$, so $`0<a<x`$. For $`t=(u,v)`$, Cauchy–Schwarz applied to $`(x,-b)`$ and $`(|u|,v)`$ gives $`1+bv\ge x|u|`$. Consequently

```math
q\ge 1-e>0,\qquad q\ge(x-a)|u|,\qquad
|S_x-\sigma a|\le \left(1+\frac{|L|}{x-a}\right)|D|.
\qquad\text{(4)}
```

At the cheaper burn, $`|D|\le C/2`$. If $`C\le T<2(1-e)`$, then

```math
|1/L-1|\le\epsilon:=\frac{T}{2(1-e)}<1,
\qquad 0<L\le\frac1{1-\epsilon}.
\qquad\text{(5)}
```

Thus retrograde competitors were included. Summing (4) and using $`|S_x-a|+|S_x+a|\ge 2a`$ yields

```math
C_*\ge \min\left\{T,\frac{2a}{1+1/((1-\epsilon)(x-a))}\right\}.
\qquad\text{(6)}
```

Indeed any more expensive transfer already costs more than $`T`$. Taking $`T=1-e`$ proves strict positivity for each nontrivial pair. The argument covers coincident or antipodal directions and makes no stationary-point or symmetry assumption.

## 3. Sharp construction [hand proof]

**Theorem.** Choose $`0<x<1/2`$, $`b=\sqrt{1-x^2}`$ and $`a=x^3`$. Then

```math
e=\sqrt{1-x^2+x^6}\to1,\qquad
\alpha=2\arctan(x^3/b)\sim2x^3,\qquad
C_*\sim2x^4,\qquad
R\sim\frac1{2x}\sim\frac1{2\sqrt{2(1-e)}} .
\qquad\text{(7)}
```

Here and below asymptotics are for positive parameters tending to zero, and angles in asymptotic expressions are in radians. The endpoints are elliptic since $`x^6<x^2`$. Both branches of (2) are elliptic since $`x^3<x^2`$.

Choose

```math
L=1+x^2,\qquad S=(0,1/b),\qquad t_\sigma=(\sigma x,-b).
```

These are unit directions and the transfer is strictly elliptic since

```math
b^2 L^2-1=x^2(1-x^2-x^4)>0.
```

At each contact, the endpoint inverse radius is $`1+x^4-b^2=x^2+x^4`$, and the transfer gives $`L^2-L=x^2+x^4`$. The first component of $`D`$ vanishes since $`(L-1)x=a`$. Its second component is $`1/b-b-x^2 b=x^4/b`$. This gives $`C_*\le T=2x^4/b`$.

Now $`1-e=(x^2-x^6)/(1+e)\sim x^2/2`$, hence (5) has $`\epsilon\sim2x^2`$. In (6) the second entry equals

```math
\frac{2a(1-\epsilon)(x-a)}{1+(1-\epsilon)(x-a)}\sim2x^4 .
```

Both bounds match, and (2) gives (7). In particular this is also the sharp asymptotic if one always uses the plus branch. The large factor accompanies **vanishing absolute costs**.

**A mirror image with the same cost.** In the printed construction the prograde coast is almost a full revolution through periapsis, and the transfer periapsis is lower than that of the endpoints. The following transfer costs exactly the same, coasts over apoapsis and raises the periapsis.

```math
\begin{gathered}
L=1-x^2,\qquad S=\big(0,(1-2x^2)/b\big),\qquad t_\sigma=(-\sigma x,-b),\\
q=x^2-x^4,\qquad D=(0,-x^4/b),\qquad b^2(L^2-S_y^2)=x^2(1-x^2-x^4)>0.
\end{gathered}
```

These identities are checked symbolically in [audit/mirror.py](audit/mirror.py).

The geometric reason for the gain is visible in (3). Near apoapsis the inverse radius can be of order $`x^2`$ while the horizontal component of the tangent is of order $`x`$. A small transverse velocity change can then produce a change of order $`1/x`$ times as large in the horizontal orbit parameter. The simple contacts on the perpendicular diameter miss that gain.

## 4. Other approaches to the corner [hand proof]

The exponent in (7) describes a specified path. In fact $`R\to\infty`$ on **every** joint approach $`e\to1,\ \alpha\to0^+`$ under the stated branch convention.

First suppose $`a=o(x)`$, which includes all approaches with the minus branch admissible, since then $`a<x^2`$. Take the same directions as in §3 but put

```math
L=1+a/x,\qquad S=(0,b+a/(bx)).
```

Here $`L-S_y=(1-b)(1-a/(bx))>0`$ eventually. The common inverse radius is $`x^2+ax`$ since $`L-bS_y=x^2`$. Equation (1) gives $`D=(0,ax/b)`$. As $`1-e=(x^2-a^2)/(1+e)\sim x^2/2`$, (5) with $`T=2ax/b`$ has $`\epsilon=o(1)`$. Equation (6) now gives $`C_*\sim2ax`$ and $`R\sim1/(2x)`$.

For a bound without any relative-rate assumption, set

```math
u=\max\{x,(2a)^{1/3}\},\quad w=\sqrt{1-u^2},\quad
d=-a/u,\quad L=1+d,\quad t_\sigma=(-\sigma u,-w).
```

Eventually $`0<u<1`$, $`|d|\le u^2/2\le1-w`$ and $`L\to1`$. Put $`q=1-au-bw>0`$ and $`S=(0,(L^2-q)/(Lw))`$. This enforces contact. We have $`S_y\to1`$ and, expanding with $`-au=du^2`$,

```math
Lw(S_y-L)=(b-1)w+d(1-w)(1-w+d)<0 .
```

Thus $`0<S_y<L`$ eventually. The horizontal velocity difference is zero, so by (3) $`D_y=dq/(Lw)`$. Since $`q\le(1-b)+(1-w)\le x^2+u^2\le2u^2`$, the total cost is $`O(au)=o(a)`$. This suffices because $`B\sim a`$. We claim no single matching rate in this last generality.

## 5. Small rotations at fixed eccentricity [hand proof]

The map has a finite left edge for every fixed $`0<e<1`$. Define for $`0\le c<1`$

```math
M(c)^2=\max_{-1\le v\le1}\left[1+(1-v^2)\left(\frac2{1+cv}+\frac1{(1+cv)^2}\right)\right].
\qquad\text{(8)}
```

Then $`\lim_{\alpha\downarrow0} R=M(e)/2`$. A useful finite-angle certificate, when $`\epsilon=B/[2(1-e)]<1`$, is

```math
1\le R\le \max\left\{1,\frac{B M(b)}{2a(1-\epsilon)(1-a/x)}\right\}.
\qquad\text{(9)}
```

Indeed the horizontal component in (3) is the scalar product of $`D`$ with $`(1,0)+(Lu/q)t`$, whose squared norm is $`1+u^2(2L/q+L^2/q^2)`$. For $`C\le B`$, (5) and $`q\ge(1-a/x)(1+bv)`$ bound its norm by $`M(b)/[(1-\epsilon)(1-a/x)]`$. Sum as in (6). Cost above $`B`$ needs no bound. This proves (9), and continuity of (8) gives the desired upper limit.

For the reverse limit, the derivative of the bracket in (8) is $`-2F_c(v)/(1+cv)^3`$, where

```math
F_c(v)=c^2v^3+3cv^2+(3+c^2)v+2c.
```

Its polynomial factor is strictly increasing since $`F_c'=3(1+cv)^2+c^2`$. For $`c>0`$, $`F_c(-1)=-(1-c)(3-2c)<0<F_c(0)`$. Thus the maximizer is the unique root in $`(-1,0)`$. For $`c=0`$ it is zero. This cubic also occurs in [Marchal, §3.5.3.5(I), p. 130](https://orbi.uliege.be/bitstream/2268/206013/1/ST_Veubeke_098.pdf#page=139) for the **intermediate** eccentricity. Here it follows directly from the endpoint bound. Since one can restrict to $`v\le0`$, $`M(c)`$ is nondecreasing.

Fix the maximizing $`v`$ for $`c=e`$, put $`u=\sqrt{1-v^2}`$, $`Q=1+ev`$, $`N=M(e)`$. Take $`t_\sigma=(\sigma u,v)`$ and

```math
d=\frac{a u(1+1/Q)}{Q N^2},\quad L=1+d,\quad
q=1+au+bv,\quad S=(0,(q-L^2)/(Lv)).
```

This satisfies (1) and tends to the strict ellipse $`L=1,S=(0,e)`$. At the first contact let $`W=(1,0)+(u/Q)t_+`$, so $`|W|=N`$. From (8),

```math
D_x=du-a=-a W_x/N^2,\qquad
D\cdot t_+=-dq/L=-a(W\cdot t_+)/N^2+O(a^2),
```

using $`b=\sqrt{e^2-a^2}=e+O(a^2)`$. Since $`v\ne0`$ is fixed these two projections determine $`D=-aW/N^2+O(a^2)`$. Reflection gives the same norm at the other end. Thus $`C_*\le 2a/N+O(a^2)`$, proving the limit. At zero rotation itself, or for a circle, both costs vanish and the quotient is undefined.

All proofs above are by hand. [Numerical tests and exact interval checks](NUMERICS.md) provide independent examples. No global finite-angle symmetry result, general multi-impulse optimum or formal proof assistant verification is used.
