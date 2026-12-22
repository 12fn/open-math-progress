# Stable planar equilibria of a restricted concave kite

The [README](README.md) gives the status, the earlier work and how to rerun the programs. Stable points in concave axisymmetric configurations were already claimed by Muhammad, Duraihem, Chen and Zotos (2021). This note is about explicit parameters, proofs and area bounds.

**Result.** For $a=1/10$, $b=503/500$ and the Case I masses in (5), there is a linearly stable equilibrium of the infinitesimal body on $x=0$, $`y<-a`$, in each of the two systems defined below. The primaries are prescribed: they are treated as moving exactly in rigid rotation. Both results hold throughout the open set

```math
0<a<\sqrt3/8,\qquad 1/10000<t<11/1000,\qquad
t=\frac{b-\sqrt{1+a^2}}{\sqrt3-a-\sqrt{1+a^2}}.
```

Section 5 bounds the area of **all parameters admitting a linearly stable equilibrium on that half-line**, as a share of the region where all masses are positive, which requires $`a<\sqrt3`$. It also gives larger sufficient strips for each system separately. Section 6 proves stability elsewhere by a second kind of certificate. All proof steps below are hand arguments or exact computations outside Lean. The separate floating searches play no role in the proofs.

## 1. What claim is being tested? [Citation and interpretation]

A. R. Kashif and M. Shoaib, [Restricted Concave Kite Five-Body Problem](https://doi.org/10.1155/2023/9434141), *Advances in Astronomy* (2023), article 9434141, abstract, p. 1, unnumbered sentence.

> It is numerically confirmed that none of the equilibrium points are linearly stable.

The conclusion, §6, p. 17, says it without the word "numerically":

> The linear stability analysis revealed that none of the equilibrium points are stable.

Page 15, on Case I, describes the evidence:

> We have taken many values of α and tested the equilibrium points for stability; however, none of the equilibrium points are stable.

See Fig. 1 and the coordinates on p. 2, §2.1, (4)–(6), p. 3, §3, (12)–(13), p. 5, §4.1.1, (16), p. 7, (20), p. 10 and §5, (39), p. 14. Here $x,y$ denote their $\zeta,\eta$ and $a,b$ their $\alpha,\beta$. The inside mass at the origin is interior to the triangle. “Center” in the abstract cannot require the geometric centroid or the barycenter in all the examples. The coordinate definition, free parameters and mass formulas make that clear.

The abstract and §6, p. 17, do not explicitly limit the conclusion to a list of parameter pairs. **The evidence reported in §5 is explicitly sampled.** The authors discuss two plots, say they tried many values of $\alpha$, and give representative examples on pp. 14–16. There is no stated exhaustive scan, universal theorem, or claim of interval verification. Fig. 20(a) uses $a=0.1$ but does not specify a tested mesh that includes our pair. Table 2 uses $b=1.09$ there. Fig. 20(a) also shows only roughly $|x|,|y|\le2$. In the system P below, the stable points that a numerical search at $a=0.1$ found (15 values of $b$, not a proof) occur only for $b$ between about 1.005 and 1.024, and all of them have $|y|>2$. The stable point at $y\approx-5.10$ is far outside that figure. So the plot could not have shown them. A statement about just their trials is compatible with our result. An inference covering all of Case I, or even all admissible $b$ at $a=0.1$, is false. We make no claim that they actually tested our pair.

The prose below (20) excludes roots with $`y<-a`$ by a sign assertion. In (20) the force there tends to $-\infty$ as $y\to-\infty$. The sign assertion cannot hold. Table 2 itself gives examples below the base. This half-line is part of the stated problem. Neither §4's definition by vanishing derivatives nor (6) imposes a plotting window or a fixed Jacobi constant.

## 2. Central configuration from scratch [Hand proof]

Set $G=1$, choose unit half-base and use the mass of either base vertex as unit mass. Write $v=\mu_1$ for the top mass and $m=\mu_2$ for the interior mass (the paper uses $m$ for the **base** mass). In the order left, top, right, interior take

```math
P_i=(-1,-a),\ (0,b),\ (1,-a),\ (0,0),\qquad M_i=1,v,1,m.
```

Put $c=a+b$, $r=\sqrt{1+a^2}$, $j=\sqrt{1+c^2}$, $g=r^3$, $h=j^3$. The center of mass is $C_0=(0,d)$ with $d=(bv-2a)/(2+v+m)$. Newton's law gives the acceleration at $P_i$ as $\sum_{k\ne i}M_k(P_k-P_i)/|P_k-P_i|^3$. For the right, top and interior masses the results are

```math
A_R=(-1/4-v/h-m/g,\ vc/h+ma/g),\quad
A_T=(0,-2c/h-m/b^2),\quad
A_O=(0,-2a/g+v/b^2).
```

The left acceleration is the reflection of $A_R$. In rigid circular rotation each acceleration must equal $-w(P_i-C_0)$ where $w$ is **squared** angular speed. The horizontal equation gives $w=1/4+v/h+m/g$. Subtracting the top and interior accelerations in turn from the right one, and removing $wc$ and $wa$ respectively from the vertical differences, gives

```math
2c/h-c/4+m(1/b^2-b/g)=0,\qquad
2a/g-a/4+v(b/h-1/b^2)=0.
```

Conversely these differences and symmetry give $A_i+wP_i$ independent of $i$. The mass-weighted sum of accelerations vanishes by action and reaction, so the common vector is $wC_0$. In particular

```math
D=wd=v/b^2-2a/g=vb/h-a/4.
```

Solving the two scalar equations recovers (5),

```math
v=\frac{a b^2(g-8)h}{4g(b^3-h)},\qquad
m=\frac{b^2c g(h-8)}{4h(g-b^3)}.
```

For $a,b>0$ we have $j>b$, so $v>0$ requires and suffices that $`a<\sqrt3`$. This extra check matters in reading the second alternative of (6), whose printed inequalities by themselves extend too far. The sign of $m$ is positive exactly when $c-\sqrt3$ and $r-b$ have the same strict sign away from the singular denominator. Thus the positive part of (6) is precisely

```math
0<a<\sqrt3,\quad a\ne1/\sqrt3,\quad
\min(r,\sqrt3-a)<b<\max(r,\sqrt3-a).
```

Indeed $r=\sqrt3-a$ only at $a=1/\sqrt3$. The singular simultaneous equality is outside (6). For the example $`3a^2=0.03<1`$, $b^2=1.012036>1.01$ and $`c^2=1.223236<3`$. These are strict tests in the first alternative. Also $`0<v<1<m`$ by §4. Thus exactly one pair is equal. In particular, even the narrower ranges $`0<a<1`$, $`1<b<\sqrt3`$ mentioned in the discussion on p. 10 cause no difficulty.

## 3. The two rotating equations [Hand proof]

Choose the inertial barycenter at rest at zero. Write $J(x,y)=(-y,x)$ and $R(\tau)$ for rotation through $`\tau=\sqrt w\,T`$ at inertial time $T$. The primaries are $R(\tau)(P_i-C_0)$ and the test particle is $R(\tau)(q-C_0)$. Its acceleration is

```math
wR(\tau)\{q''+2Jq'-(q-C_0)\}
```

where primes mean derivatives in $\tau$. Every Newtonian separation vector rotates by the same $R$. Dividing the test-particle equation by $w$ and rotating back gives

```math
q''+2Jq'=\nabla\Omega(q),\qquad
\Omega(q)=\tfrac12|q-C_0|^2+\frac1w\sum_i\frac{M_i}{|q-P_i|}.
```

- **Newtonian (N).** Use $`d,w`$ from §2. This is the barycentric equation expressed with coordinates measured from the interior mass. Subtracting $`C_0`$ from both $`q`$ and every $`P_i`$ gives literal barycentric coordinates.
- **Printed (P), that is (12)–(13) with base mass 1 (in the paper's notation $`m=1`$), as used in (16) and (20).** Prescribe instead $`R(T)P_i`$ as the sources and $`R(T)q`$ as the particle, with unit angular speed. The same differentiation gives $`d=0,w=1,D=0`$. With the unit base masses this is (12)–(13), confirmed independently by the coefficients of (16) and (20). It is a valid forced test-particle field. Those sources need not solve their mutual Newton equations. A time rescaling alone cannot remove the displacement of the center or leave all gravitational coefficients unchanged. We do not infer what unpublished code the authors used.
- **Printed equations with another base mass (M).** Equation (13) carries a general base mass, and the value 1 enters only at (16) and (20). A reader may choose the base mass as $1/w$, with $`w`$ from §2, so that the squared angular speed is legitimately 1. All gravitational coefficients are then those of N, and the only remaining discrepancy is the displacement $`d`$ of the barycenter: the rotation centre is the interior mass. This is the system with $`w`$ from §2 and $`d=0`$, $`D=0`$. The example is stable in that reading as well. There is a stable point with $`-1.00621<y<-1.0062096`$, where $B>0.9996$, $C>0.0298$ and $\Delta>0.879$. The whole common open set is stable too, and the certified share of the area (as in §5.4) is 0.506 to 0.522 percent. These numbers come from the referee's interval programs, [r5_iv.py](audit/r5_iv.py) and [r7_mixed.cpp](audit/r7_mixed.cpp), with the strip checked by [strip.py](audit/strip.py), not from the programs of §§4–5.

At the example, the field with unit base mass would need squared angular speed 129.1, not 1, for the primaries to move as Newton's law requires, and the interior mass has nonzero acceleration $wd\approx0.051$ although it is held fixed at the rotation centre.

**The primaries themselves.** The massive four-body motion at the example is linearly unstable: a floating-point linearisation has a real pair of eigenvalues of about $\pm0.19$ in units of the angular speed ([r3_more.py](audit/r3_more.py), numerical, not certified). All claims here are for prescribed primaries.

In all these systems perturbations satisfy $\delta q''+2J\delta q'=H\delta q$ at an equilibrium, with

```math
H=I+\sum_i\frac{M_i}{w|e_i|^3}\left(3\frac{e_i e_i^t}{|e_i|^2}-I\right)
=\begin{pmatrix}X&U\\U&Y\end{pmatrix},\qquad e_i=q-P_i.
```

This follows by differentiating $-e_i/|e_i|^3$. Set $Z=\sum_i M_i/(w|e_i|^3)$, so $X+Y=2+Z$. Expanding $\det(\lambda^2 I+2\lambda J-H)$ gives (39),

```math
\lambda^4+B\lambda^2+C=0,\quad B=2-Z,\quad C=XY-U^2,\quad \Delta=B^2-4C.
```

Here $C$ denotes a determinant, unrelated to the Jacobi integral. Strict positivity of $B,C,\Delta$ gives two distinct negative values of $\lambda^2$, hence four simple imaginary eigenvalues and bounded solutions of the linearized equations. Conversely bounded linear motion requires at least $B,C,\Delta\ge0$, and hence $X,Y\ge0$ because the trace is positive. All exclusions below use necessary conditions only. We make no inference of stability just from a repeated imaginary root.

## 4. Point and rectangle certificates [Hand reduction, then exact computation]

At $`x=0,y<0`$ reflection kills the horizontal derivative and $U$. With $s=\sqrt{1+(y+a)^2}$ the remaining force and Hessian entries are

```math
F(y)=y-d-\frac{2(y+a)/s^3-v/(b-y)^2-m/y^2}{w},\quad
Z=\frac{2/s^3+v/(b-y)^3+m/(-y)^3}{w},
\quad X=1-Z+\frac6{ws^5},\quad Y=2+Z-X.
```

There are no collisions on a closed bracket below the base. $`F(L)<0<F(R)`$ gives a root by continuity. The strict Hessian bounds apply throughout each bracket, including the root. In each case $F'=Y>0$ there.

[point.py](point.py) uses rational intervals. Sums use endpoint sums, products take all four corners, reciprocals reverse endpoints away from zero. At each nonnegative rational endpoint $z$, $n=\operatorname{isqrt}(\lfloor10^{50}z\rfloor)$ gives $`n/10^{25}\le\sqrt z<(n+1)/10^{25}`$. The displayed intervals in [point.out](point.out) round outward. The following are weaker bounds for the proposed pair. Here $v\in(0.25128310,0.25128311)$, $m\in(130.72528,130.72530)$ and in N, $d\in(0.00039699,0.00039700)$, $w\in(129.11444,129.11445)$.

| System | $[L,R]$ | $10^6 F(L)$ | $10^6 F(R)$ | $B>$ | $C>$ | $\Delta>$ |
|---|---|---|---|---|---|---|
| N | [−1.006078, −1.006076] | (−2.81,−2.80) | (3.17,3.18) | .99 | .028 | .88 |
| P | [−5.102711, −5.102710] | (−1.21,−1.20) | (1.78,1.80) | .99 | .0049 | .88 |

The following checks address the published examples and the opposite mass limit.

- At $(a,b)=(0.1,1.09)$ in P, $[-1.3914274,-1.3914272]$ brackets the root rounded in Table 2. The same test gives $`\Delta<-4.06`$, proving instability there.
- With the first Table 2 parameters read literally as $(1.67735,1.9)$, the P root in $[-3.4082290,-3.4082288]$ has $`\Delta<-0.028`$. The instability classification agrees. The exact printed input does not reproduce every displayed digit of the root or spectrum in that row. See [raw.out](raw.out) for the independent numerical spectrum.
- In P there is also a stable point below the base for **every** pair in the closed rectangle $[0.51073612794,0.51073612796]\times[1.21999999999,1.22000000001]$. The $y$ bracket is $[-0.821190,-0.821176]$, with $`F(L)<-3.1\cdot10^{-9}`$, $F(R)>1.5\cdot10^{-9}$, $B>0.1$, $C>0.0009$, $\Delta>0.006$ and $`0<m<1<v`$. This is near $t=0.98664$, far from the main band. Its interior supplies a separate open set.

## 5. Uniform proof and size of the region below the base

### 5.1 Parameterization and cancellation [Hand proof]

Let $k=\sqrt3$, $A=a/k$, $b=r+t(k-a-r)$, so $`0<A,t<1`$ with $A\ne1/3$. The limiting edges are used only to enclose interior values. The positive mass domain includes possible extra equalities between the masses. To insist on precisely Case I remove $v=1$, $m=1$ and $m=v$. This does not affect area. For fixed $a$, $m$ diverges as $t\downarrow0$ while $v$ stays finite, and $v$ is strictly increasing in $b$ since $v$ is a positive constant times $b^2/(1-(b/j)^3)$ and $(b/j)'=(1+ac)/j^3>0$. These are analytic functions in the open interval. Their nontrivial equality sets have isolated points on each slice and hence zero planar area. The common open set in the theorem is checked directly for strict inequalities.

To avoid dividing by tiny quantities, put $f=b/r$, $V=tm$. Use $g-b^3=(r-b)(r^2+rb+b^2)$, $h-8=(c-k)(c+k)(j^2+2j+4)/(j+2)$ and $(c-k)/(r-b)=(1-t)/t$. Thus

```math
V=(1-t)\frac{f^2}{f^2+f+1}\frac{cg}{4h}(c+k)\left(j+\frac4{2+j}\right).
```

In N let $W_0=1/4+v/h$, $W_t=tW_0+V/g=tw$ and $Q=t/W_t=1/w$. In P use $w=1,D=0$. Throughout put $u=-y>a$, $p=u-a$, $s=\sqrt{1+p^2}$ and $e=b+u$. Write the equation as

```math
H_0(u)=-w F(-u)=wu+D-2p/s^3-v/e^2-m/u^2=0.
```

At a root eliminate $m/u^3$ by dividing this equation by $u$. The result is

```math
K=(D+2a/s^3-vb/e^3)/u,\qquad Z=1+K/w,\qquad X=(6/s^5-K)/w.
```

This identity avoids losing the sign of a small $X$ to subtraction of two nearly equal large terms.

### 5.2 Near the large-mass edge, $`0<t\le0.04`$ [Hand proof of the interval tests]

For each parameter box the code can return “undecided” at any failed prerequisite. No failed test is treated as a negative result. We have

```math
H_0'=w+(4p^2-2)/s^5+2v/e^3+2m/u^3.
```

**N** requires $W_t>2t$, so $H_0'>0$. Write $R=u/r$. On $0.9\le R\le1.3$ check $u>a$, and bracket the zero of

```math
\frac{H_0}{wu}=1-R^{-3}+Q\left((D-2p/s^3-v/e^2)/u+W_0/R^3\right).
```

Use $Z=1+QK$ and test $X=Q(6/s^5-K)$ with its sign taken from the parenthesis.

**P** checks $V>ta^3$ and $2V>t(a+0.71)^3$. For $0\le p\le0.71$ this gives $2m/u^3>1$, hence $H_0'>0$. For larger $p$, $4p^2-2>0$. Also $`H_0(a)<0`$. Set $z=1/u$, $T=\sqrt{z^2+(1-az)^2}$. Bracket the root of

```math
-tH_0/u=z^3\left(V+t\left(\frac{2(1-az)}{T^3}+\frac{v}{(1+bz)^2}\right)\right)-t.
```

Start at zero using the continuous extension $-t$ and end at $0.8$ or $0.5$ so $`az<1`$. Indeed $`0.5a<1`$ even at the limiting largest $a$. Now $K=z^4 K_1$ where $K_1=2a/T^3-vb/(1+bz)^3$. Use $Z=1+z^4 K_1$, $X=z^4(6z/T^5-K_1)$ and take the sign of $X$ before multiplying by $z^4$.

Both bracket functions have negative sign before the unique zero and positive sign after it in the respective coordinate. The program starts with uniform weak endpoint signs, then runs separate bisections for a uniform nonpositive left endpoint and a uniform nonnegative right endpoint. Each retained bound has its own interval sign check. The function need not be monotone in parameters. At $t=0$ the limiting equations are only used in the enclosures, so the factors $Q$ or $z^4$ whose signs we used are strictly positive on the actual domain.

These formulas also explain the geometry. In N, $H_0/(wu)\to1-R^{-3}$ and the root tends to $u=r$ as $t\downarrow0$ at fixed admissible $a$ (bracket on either side of 1). In P the root escapes to infinity since $m\to\infty$ and $u^3\ge m$ there. In P the limit of $X/z^4$ at that root is

```math
\left.vb\right|_{b=r}-2a=\left.\frac{ag(8-h)}{4(h-g)}\right|_{b=r}.
```

It is positive for $`a<1/\sqrt3`$ and negative on the other side. Since $B\to1$, $Y\to3$, $\Delta\to1$, this predicts stable P roots arbitrarily close to the edge only on the first side. It does not locate the transition at finite $m$.

### 5.3 Remaining parameters, $`0.04\le t<1`$ [Hand proof of the interval exclusions]

For each box subject to exclusion, check $c\ge1/2$, $v\le2$, $V\le2$ and $|D|\le2$ (using the N expression also as a prerequisite in P). Thus $m\le50$ and $w\ge1/4$. For $p\ge12$,

```math
H_0\ge 12/4-2-(2+2+50)/12^2>0
```

by $s\ge p$, $e,u\ge p$. On $0\le p\le12$, recursively bisect the interval and apply the following tests. Discard a subinterval if $(wu+D-2p/s^3-v/e^2)u^2-m$ excludes zero or if $2/s^3+v/e^3>2w$ (so $`B<0`$). Where $u>0.01$ is verified and $w$ is bounded away from zero we can also use the root identity in §5.1 to reject a strict negative upper bound on $X,Y,B$ or $\Delta$. This remains valid near multiple roots. If any subinterval survives 12 levels the result for the parameter box is undecided. This far test can only exclude or leave undecided, which is why the tiny additional P rectangle from §4 is counted conservatively in the area upper bound.

### 5.4 Verification details and result [Exact computation]

[map.cpp](map.cpp) implements §§5.1–5.3. The integer interval unit is $10^{-12}$. Each endpoint is a signed 64-bit integer of magnitude at most $4\cdot10^{18}$. Their sums and differences fit. Products use signed 128-bit intermediates, as do scaled numerators. Division uses positive denominators and the appropriate endpoint according to numerator sign. The function `down` corrects truncation for negative remainders, and upper rounding is negated lower rounding. Square lower bounds may be clipped to zero. Square root uses a floating guess only to start integer correction, with both defining integer inequalities asserted. Clipping lower bounds for $b,f,v$ uses positivity already proved. All range checks run with assertions enabled. In particular, a wide enclosure never authorizes a division across zero. The tests for strict positivity and for impossibility are separated in `test`. Necessary conditions include $X,Y\ge0$ by §3. This covers equality and possible marginal cases in the upper bounds.

The recursion starts with 512 equal $A$ columns and the two $t$ ranges. It splits undecided boxes along the larger scaled width, weighting $t$ by 25 near the edge and 1 elsewhere. The target widths are $1/2048$ in $A$ and $1/(2048\cdot\text{weight})$ in $t$. The proof uses the actual integer endpoints, sharing faces at every split. All accepted boxes intersecting the stated open strip $`A<1/8`$, $`0.0001<t<0.011`$ also pass $`v<1`$, $V>t$.

[summary.py](summary.py) splits the emitted stable and undecided rows of `cover.csv` (written by map.cpp, about 6 MB, not stored here) at aligned $A$ column boundaries, checks ordering and merges adjacent runs. [columns.csv](columns.csv) uses $i/2048\le A\le(i+1)/2048$ with $t$ endpoints in units $10^{-12}$. A stable row marked 1 proves existence throughout. A row marked 0 is undecided. Outside those rows there is no stable root on the half-line. Use either applicable column on a shared face, retaining any positive certificate. All statements intersect the open domain from §2.

The integer comparisons in [summary.py](summary.py) verify each of the following, including the common open strip of the theorem.

| Scope | Sufficient for stability below the base | Exclusion below the base |
|---|---|---|
| N, all admissible $a$ | $`0<t<0.0028`$ | $t\ge0.018$ |
| P, all admissible $a$ | $`0.015<t<0.019`$ | $`0.029<t<0.8`$ |
| Both, $`0<a<\sqrt3/8`$ | $`0.0001<t<0.011`$ | |

The Jacobian for $(A,t)\mapsto(a,b)$ has absolute determinant $k|k-a-r|$. Multiply a box's two widths by an enclosure of this weight. Sum lower bounds for stable boxes, and upper bounds for stable plus undecided boxes. For the total area integrate the same weight with 4096 equal $A$ intervals over unit $t$ width. Faces have zero area. The tested sets are measurable, for example by semialgebraicity of the force and spectral inequalities with square roots and projection onto parameters. Possible repeated-root cases are sandwiched by the same bounds. [Exact output](map.out) gives total area between 1.340646024334 and 1.341801224878.

| System | Stable leaves | Excluded | Undecided | Enclosed stable area in $(a,b)$ | Enclosed percent of full area |
|---|---:|---:|---:|---|---|
| N | 8,182 | 16,004 | 9,551 | [0.006743890271, 0.006895046519] | [0.502, 0.515] |
| P | 39,874 | 43,025 | 52,052 | [0.023208474945, 0.024226979967] | [1.729, 1.808] |

The denominator of the percentages is the area of the positive-mass region of §2, where $`a<\sqrt3`$. The region (6) as printed, without that restriction, has infinite area. The numerators count only parameters with at least one stable equilibrium **on $`x=0,y<-a`$**. For stability anywhere in the plane they are lower bounds.

## 6. Why the location restriction matters [Hand proof and exact computation]

That stable points off the axis exist in concave configurations was already reported by Muhammad, Duraihem, Chen and Zotos (2021). New here, as far as we found, are the interval certificate and the fact that at this shape no stable point lies on the axis below the base.

For N at $a=1.3,b=1.62$, use the second alternative of (6). Here $`0<v<1<m`$. The point is in column 1537, with $`0.0166<t<0.0167`$ by squaring rational bounds on $\sqrt{2.69}$ and $\sqrt3$ (e.g. $`1.64012194<\sqrt{2.69}<1.64012195`$ and $`1.73205080<\sqrt3<1.73205081`$). In this column [columns.csv](columns.csv) rules out stable points below the base for $t>0.0035546875$.

Nevertheless there is a stable reflected pair. Use the closed square of radius $10^{-7}$ in maximum norm centered at $q_0=(1.63174036732,0.13707412131)$ and set

```math
P=\begin{pmatrix}0.467&-1.36\\-1.36&14.82\end{pmatrix},\qquad
G(q)=q-P\nabla\Omega(q).
```

The routine `offaxis` in [point.py](point.py) checks $\det P>0$, $`\|P\nabla\Omega(q_0)\|_\infty<10^{-8}`$ and $`\sup\|I-PH(q)\|_\infty<0.01`$ using the maximum absolute row sum on the full square. All distances stay positive. The mean value inequality maps the square into itself and gives a contraction. The fixed point is an equilibrium by invertibility. On the square $B>0.984$, $C>0.197$, $\Delta>0.181$ by [point.out](point.out). Reflection preserves the equilibrium equation, the trace and the determinant, giving the other point with $`x<0`$. This also demonstrates why an axis-only map would understate the full stability region.
