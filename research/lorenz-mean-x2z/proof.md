# Proofs

The Lorenz system, with parameters $`\sigma,\beta>0`$ and $`r>1`$, is

```math
x'=\sigma(y-x),\qquad y'=rx-y-xz,\qquad z'=xy-\beta z .
```

Write $`q=r-1`$, let $`M_T(f)=\frac1T\int_0^Tf\,dt`$ along a trajectory, and let $`E_\pm=(\pm\sqrt{\beta q},\pm\sqrt{\beta q},q)`$ be the two nonzero equilibria (steady states). At $`E_\pm`$ the function $`x^2z`$ equals $`\beta q^2=\beta(r-1)^2`$. "The bound" means

```math
\limsup_{T\to\infty}M_T(x^2z)\le\beta(r-1)^2\quad\text{for every trajectory.}\qquad\text{(B)}
```

If (B) holds it is sharp, because the constant trajectories $`E_\pm`$ attain it.

**What is whose.** The conjecture (B) at the standard parameters, the method and the identity (I) are David Goluskin's. The case $`r=28`$ was claimed first by Yue Ma. The full credits are in [PRIOR_WORK.md](PRIOR_WORK.md) and at each result below. Remark 1 and Corollary 5 are short consequences of published work. The referee report calls them Theorem 1 and Theorem 5.

## 0. Preliminaries, for all σ, β > 0 and r > 1

**0.1 Every trajectory exists for all $`t\ge0`$ and is bounded.** Let $`W=\frac r\sigma x^2+y^2+(z-2r)^2`$. Then

```math
W'=2rx(y-x)+2y(rx-y-xz)+2(z-2r)(xy-\beta z)=-2rx^2-2y^2-2\beta z^2+4\beta rz .
```

Since $`-\beta(z-2r)^2-\beta z^2=-2\beta z^2+4\beta rz-4\beta r^2`$, the right side equals

```math
-2rx^2-2y^2-\beta(z-2r)^2-\beta z^2+4\beta r^2\le-cW+4\beta r^2,\qquad c=\min(2\sigma,2,\beta).
```

So $`W(t)\le\max(W(0),4\beta r^2/c)`$. A solution that stays bounded extends to all $`t\ge0`$.

**0.2 Total derivatives average to zero.** If $`V`$ is $`C^1`$, then $`M_T(dV/dt)=(V(T)-V(0))/T\to0`$, because the trajectory is bounded.

**0.3 Exact mean identities.** Apply 0.2 to $`z`$, $`x^2/2`$, $`z^2/2`$, $`y^2/2`$ and $`xy`$. Up to errors that tend to 0,

```math
\begin{aligned}
&M(xy)=\beta M(z),\qquad M(x^2)=M(xy),\qquad M(xyz)=\beta M(z^2),\qquad M(y^2)=rM(xy)-M(xyz),\\
&M(x^2z)=\sigma M(y^2)-(\sigma+1)M(xy)+rM(x^2).
\end{aligned}
```

Substituting,

```math
M(x^2z)=\beta\bigl[(1+\sigma)(r-1)M(z)-\sigma M(z^2)\bigr]+o(1).\qquad\text{(I)}
```

**The identity (I) is Goluskin's.** It is stated in the text just below Table 5 in Appendix B of [arXiv:1610.05335](https://arxiv.org/abs/1610.05335). With $`Z=z/q`$ and $`N_T=M_T(x^2z)/(\beta q^2)`$ it reads

```math
1-N_T=M_T\bigl[(1-Z)(1-\sigma Z)\bigr]+o(1).\qquad\text{(I′)}
```

**0.4 The bound $`\limsup M_T(z)\le r-1`$** is due to Malkus (1972). See also Souza and Doering (2015). Here is the short argument. Take $`T_n\to\infty`$ along which the averages of $`z,z^2,x^2,xy,y^2`$ converge, and write $`m(\cdot)`$ for the limits. By 0.3, $`m(z)=m(x^2)/\beta\ge0`$. If $`m(z)=0`$ there is nothing to prove. If $`m(z)>0`$, the Cauchy–Schwarz inequality $`m(xy)^2\le m(x^2)m(y^2)`$ gives $`\beta m(z)\le m(y^2)=r\beta m(z)-\beta m(z^2)`$. So $`m(z)^2\le m(z^2)\le(r-1)m(z)`$.

**0.5 Scaling.** Put $`x=\sqrt{\beta q}\,X`$, $`y=\sqrt{\beta q}\,Y`$, $`z=qZ`$. Then

```math
X'=\sigma(Y-X),\qquad Y'=(q+1)X-Y-qXZ,\qquad Z'=\beta(XY-Z).\qquad\text{(S)}
```

The equilibria are $`(\pm1,\pm1,1)`$, and $`x^2z=\beta q^2\cdot X^2Z`$. So (B) says $`\limsup M_T(X^2Z)\le1`$.

## 1. Remark 1: σ ≤ 1

**If $`0<\sigma\le1`$, then (B) holds for all $`\beta>0`$ and all $`r>1`$.** This is a short corollary of (I) and 0.4. By (I′),

```math
1-N_T=\sigma M_T\bigl((1-Z)^2\bigr)+(1-\sigma)\bigl(1-M_T(Z)\bigr)+o(1),
```

and $`\liminf(1-M_T(Z))\ge0`$ by 0.4. ∎

For every $`\sigma\ge1`$, take times as in 0.4 and let $`N`$ be the limit of $`N_{T_n}`$. By (I) and $`m(Z^2)\ge m(Z)^2`$, $`N\le(1+\sigma)m(Z)-\sigma m(Z)^2\le(1+\sigma)^2/(4\sigma)`$. So $`\limsup M_T(x^2z)\le\beta(r-1)^2(1+\sigma)^2/(4\sigma)`$. This is weaker than (B) for $`\sigma>1`$. For $`1<\sigma\le\beta+1`$ the bound (B) itself is proved on [a later page](../lorenz-mean-stability-range/README.md).

## 2. Theorem 2: σ = 10, β = 8/3, 1 < r ≤ 71/2

**(B) holds for every $`r`$ in $`(1,71/2]`$, that is, for $`1<r\le35.5`$.**

Two parts of this were known or claimed before. The case $`r=28`$ was claimed first by Yue Ma (problem [PC-90417](https://openrsi.foundation/openrsi-physics/commons/p/PC-090417/), 19 December 2026). For $`r\le12`$ the bound follows from [Parker (2024)](https://arxiv.org/abs/2401.10649), whose computer-assisted proof shows that every trajectory then tends to an equilibrium.

*Certificate.* The interval $`0\le q\le69/2`$ is covered by ten closed intervals $`[q_0,q_1]`$, one in each file `checks/cert/A.json` to `J.json`. On each interval the file gives a polynomial $`V(X,Y,Z;q)`$ with rational coefficients, of degree 4, 8 or 10 in $`(X,Y,Z)`$, and rational symmetric positive definite matrices $`G_b`$ such that, for $`t=(q-q_0)/(q_1-q_0)`$,

```math
\frac q{q_1}(1-X^2Z)-\mathcal LV=S,\qquad S:=\sum_{i=0}^N\binom Ni t^i(1-t)^{N-i}\sum_{b\text{ in block }i}F_b^{T}G_bF_b.\qquad\text{(C)}
```

Here $`\mathcal LV=V_XX'+V_YY'+V_ZZ'`$ is the derivative along (S), and the $`F_b`$ are vectors of polynomials that vanish at both equilibria. The program `checks/check_sos.py` verifies (C) coefficient by coefficient in $`(X,Y,Z,q)`$, and positive definiteness by exact elimination, using only rational arithmetic.

*Conclusion.* Fix $`r`$ in the range and an interval that contains $`q>0`$. Then $`S\ge0`$ on $`\mathbb R^3`$. Averaging (C) gives, by 0.1 and 0.2,

```math
\frac q{q_1}\bigl(1-M_T(X^2Z)\bigr)=M_T(S)+\frac{V(T)-V(0)}T\ge o(1).
```

Divide by $`q/q_1>0`$. ∎

*Lean.* Theorem 2, with the attainment by $`E_\pm`$, is formalised in full in [lean/LorenzFull](lean/LorenzFull) (`isGreatest_mean_x2z_full`).

*Two remarks.* Up to $`r=24.5`$ a single $`V`$ of degree 4 in $`(X,Y,Z)`$ and degree 2 in $`r`$ works for all $`r`$ at once. The interval $`24\le r\le25`$ contains the Hopf value of Section 4. There the $`F_b`$ are restricted to polynomials whose gradient at the equilibria is parallel to $`(-(\beta+\sigma-1),\sigma-\beta-1,\sigma+\beta+1)`$, up to the signs that the symmetry $`(X,Y)\to(-X,-Y)`$ gives. This does not affect the logic, since (C) is still an exact identity.

## 3. Equality cases, for the r of Theorem 2

**$`S(X,Y,Z;q)=0`$ with $`q>0`$ only at the two equilibria.** For $`q`$ in $`(q_0,q_1]`$ the weight of $`i=N`$ is positive, and for $`q=q_0>0`$ the weight of $`i=0`$ is 1. If $`S=0`$, all entries of the corresponding $`F_b`$ vanish, since $`G_b`$ is positive definite. The checker verifies by exact linear algebra that $`(X-Y)^2`$, $`(Z-1)^2`$ and $`(X^2-1)^2`$ (or $`X^2-1`$) are linear combinations of the entries of the $`F_b`$. So $`X=Y`$, $`Z=1`$ and $`X^2=1`$.

**Theorem 3.** For $`r`$ in the range of Theorem 2, let a trajectory and $`T_n\to\infty`$ be given. Then $`M_{T_n}(x^2z)\to\beta(r-1)^2`$ if and only if, for every neighbourhood $`U`$ of $`\{E_+,E_-\}`$, the fraction of $`[0,T_n]`$ spent outside $`U`$ tends to 0. In particular an invariant probability measure $`\mu`$ attains $`\int x^2z\,d\mu=\beta(r-1)^2`$ exactly when it is supported on $`\{E_+,E_-\}`$, and no nonconstant periodic orbit attains equality.

*Proof.* By (C), $`M_{T_n}(X^2Z)\to1`$ if and only if $`M_{T_n}(S)\to0`$. The trajectory stays in a compact set $`K`$. On $`K\setminus U`$ the continuous function $`S`$ has a positive minimum $`\delta`$, so $`M(S)\ge\delta\cdot(\text{fraction outside }U)`$, which gives "only if". Conversely $`S`$ is bounded on $`K`$ and is arbitrarily small on small $`U`$, which gives "if". For $`\mu`$: invariant measures have compact support by 0.1 ($`W`$ cannot stay above $`4\beta r^2/c`$), so $`\int\mathcal LV\,d\mu=0`$, and equality means $`\int S\,d\mu=0`$. ∎

The general principle is known: in Section 4.3 of the 2018 paper Goluskin explains that the sum of squares must vanish on every trajectory that attains a sharp bound.

Equality therefore holds for every trajectory that converges to $`E_+`$ or $`E_-`$. For $`r`$ below the Hopf value $`r_H=470/19\approx24.74`$ these fill an open set, because $`E_\pm`$ are then linearly stable. For every $`r`$ they include the stable manifolds of $`E_\pm`$.

For $`\sigma\le1`$ the same statement holds. If $`\sigma<1`$, equality forces $`m(Z)=1`$ and $`m((1-Z)^2)=0`$. If $`\sigma=1`$ it forces $`m((1-Z)^2)=0`$. So the limiting invariant measures live on invariant sets inside $`\{z=q\}`$. There $`xy=\beta q`$ is constant and $`0=(xy)'=(y-x)(\sigma y-x)`$. By continuity and constancy of $`xy`$, either $`y\equiv x`$ on an orbit, or $`x\equiv\sigma y`$ with $`x^2`$ constant, so $`x'=0`$ and again $`y=x`$. In both cases $`x^2=\beta q`$, that is, $`E_\pm`$.

## 4. Proposition: every certificate is degenerate at the Hopf value

Let $`\sigma>\beta+1`$ and $`r_H=\sigma(\sigma+\beta+3)/(\sigma-\beta-1)`$. At $`r_H`$ the linearisation at $`E_+`$ has eigenvalues $`\pm i\omega`$. Let $`V`$ be any $`C^3`$ function with $`S=1-X^2Z-\mathcal LV\ge0`$ near $`E_+`$. **Then the Hessian of $`S`$ at $`E_+`$ vanishes on the two-dimensional centre plane.**

*Proof.* $`S`$ has a minimum with value 0 at $`E_+`$, so $`\nabla S(E_+)=0`$. This determines $`g=\nabla V(E_+)`$ through $`J^{T}g=\nabla(1-X^2Z)(E_+)`$, where $`J`$ is the (invertible) Jacobian. The second-order part of $`S`$ is $`S_2=\varphi_2-g\cdot f_2-\frac d{dt}V_2`$ along the linear flow, where $`\varphi_2`$ and $`f_2`$ are the quadratic parts of $`1-X^2Z`$ and of the vector field. Average along the periodic linear solution $`\xi e^{i\omega t}+\text{c.c.}`$: the last term drops out, so the mean of $`S_2`$ is the mean of $`\varphi_2-g\cdot f_2`$ and does not depend on $`V`$. A direct computation, symbolic in $`\sigma`$ and $`\beta`$ (`checks/check_hopf.py`), shows that it is 0. $`S_2`$ is a nonnegative quadratic form whose mean over an ellipse spanning the centre plane is 0, so it vanishes on that plane. ∎

This explains why ordinary strictly positive certificates fail exactly at $`r_H`$, and why Theorem 2 needs the special basis there.

## 5. Theorem 4: failure for every r ≥ 35.8645 (σ = 10, β = 8/3)

**For every real $`r\ge\frac{1028682470881}{28682470881}=35.86449979\ldots`$ the system has a nonconstant periodic orbit, of some period $`p`$, with**

```math
x(t+\tfrac p2)=-x(t),\quad y(t+\tfrac p2)=-y(t),\quad z(t+\tfrac p2)=z(t)\quad\text{and}\quad\mathrm{mean}(x^2z)>\beta(r-1)^2 .
```

**So (B) is false for every such $`r`$, in particular for every $`r\ge35.8645`$.**

*Who did what.* The proof and the program for $`r\ge411471769/11471769\approx35.8682`$ are the AI author's. The step down to $`35.8645`$ was found by the AI referee with a separate program. The session that built this page then added one box to the author's certificate, and the author's program accepts it. So the whole range is checked by two programs. That failure occurs for all sufficiently large $`r`$ already follows from published work, see Section 6. We found no earlier explicit threshold.

*Regular form at infinity.* Let $`\varepsilon=(r-1)^{-1/2}`$, $`x=a/\varepsilon`$, $`y=b/\varepsilon^2`$, $`z=c/\varepsilon^2`$, and new time $`\tau=t/\varepsilon`$. Then

```math
a'=\sigma(b-\varepsilon a),\qquad b'=(1+\varepsilon^2)a-\varepsilon b-ac,\qquad c'=ab-\beta\varepsilon c.\qquad\text{(5.1)}
```

At $`\varepsilon=0`$ this system is conservative and its periodic orbits come in families. We therefore look for zeros of an enlarged problem. For $`2\pi/w`$-periodic $`a,b`$ with only odd harmonics and $`c`$ with only even harmonics, and two extra real unknowns $`\ell_1,\ell_2`$, ask for

```math
a'=\sigma(b-\varepsilon a),\quad b'=(1+\varepsilon^2)a-\varepsilon b-ac-\ell_1b,\quad c'=ab-\beta\varepsilon c-\ell_2,\qquad\text{(5.2)}
```

```math
m(a^2)=\beta m(c),\quad m(b^2)+\beta m(c^2)=\beta(1+\varepsilon^2)m(c),\quad\mathrm{Im}\,a_1=0,\qquad\text{(5.3)}
```

where $`m`$ is the mean over a period and $`a_1`$ is the first Fourier coefficient.

**Lemma 5.1.** If $`\varepsilon>0`$ and (5.2)–(5.3) hold with $`b\not\equiv0`$, then $`\ell_1=\ell_2=0`$, so $`(a,b,c)`$ solves (5.1).

*Proof.* $`m(c')=0`$ gives $`m(ab)=\beta\varepsilon m(c)+\ell_2`$. $`m(aa')=0`$ gives $`m(ab)=\varepsilon m(a^2)=\beta\varepsilon m(c)`$ by (5.3). So $`\ell_2=0`$. Next, $`m(bb'+cc')=0`$. The cubic terms cancel, so

```math
(1+\varepsilon^2)m(ab)-\varepsilon m(b^2)-\ell_1m(b^2)-\beta\varepsilon m(c^2)-\ell_2m(c)=0 .
```

Insert $`m(ab)=\beta\varepsilon m(c)`$: $`\ell_1m(b^2)=\varepsilon[\beta(1+\varepsilon^2)m(c)-m(b^2)-\beta m(c^2)]=0`$, and $`m(b^2)>0`$. ∎

*Zero-finding problem.* Expand in $`e^{ikw\tau}`$. The unknown is $`u=(w,\ell_1,\ell_2,(a_k)_{k\text{ odd}},(b_k)_{k\text{ odd}},(c_k)_{k\text{ even}})`$ in the complex Banach space with norm $`\lvert w\rvert+\lvert\ell_1\rvert+\lvert\ell_2\rvert+\sum\lvert a_k\rvert+\sum\lvert b_k\rvert+\sum\lvert c_k\rvert`$. The equations $`F(u;\varepsilon)=0`$ are listed at the top of `checks/check_orbit.py`. They are (5.2) and (5.3) mode by mode. $`F`$ is quadratic in $`u`$. Convolution satisfies $`\lVert u*v\rVert\le\lVert u\rVert\lVert v\rVert`$.

*Newton–Kantorovich argument.* The range $`0\le\varepsilon\le0.169359`$ is split into 11 boxes $`\varepsilon=\varepsilon_0+\rho s`$ with $`\lvert s\rvert\le1`$. On each box we have:

- $`\bar u(s)`$, a polynomial in $`s`$ of degree 6 with coefficients supported on $`\lvert k\rvert\le K=50`$, and with $`\bar\ell_1=\bar\ell_2=0`$;
- a linear operator $`A`$ independent of $`s`$: a matrix on the modes $`\lvert k\rvert\le K`$, and multiplication by $`1/(i\bar wk)`$ on every mode $`\lvert k\rvert>K`$, with $`\bar w=\bar w(0)`$.

The checker computes, in ball arithmetic, numbers $`Y,Z,L`$ (here $`Y`$ and $`Z`$ are not the variables of (S)) such that for all $`\lvert s\rvert\le1`$

```math
\lVert AF(\bar u)\rVert\le Y,\qquad\lVert I-A\,DF(\bar u)\rVert\le Z,\qquad\lVert A\,D^2F[h,g]\rVert\le L\lVert h\rVert\lVert g\rVert,
```

and a radius $`R`$ with $`Y+ZR+LR^2/2<R`$ and $`Z+LR<1`$.

- **$`Y`$:** $`AF(\bar u(s))`$ is a polynomial in $`s`$ with finitely many modes. Sum the norms of its coefficients.
- **$`Z`$:** the operator norm on $`\ell^1`$ is the supremum of the norms of the columns. Columns $`\lvert k\rvert\le2K`$ are computed explicitly, including outputs in modes up to $`3K`$. For $`\lvert k\rvert>2K`$ a convolution with $`\bar u`$ only reaches modes $`\lvert k'\rvert>K`$, where $`A`$ is $`1/(i\bar wk')`$. With $`\delta=\sup\lvert\bar w(s)-\bar w\rvert/\bar w`$ and $`d=\bar w(K+1)`$ this gives the bounds $`(\sigma\varepsilon+1+\varepsilon^2+\lVert\bar c\rVert+\lVert\bar b\rVert)/d+\delta`$, $`(\sigma+\varepsilon+\lVert\bar a\rVert)/d+\delta`$ and $`(\lVert\bar a\rVert+\beta\varepsilon)/d+\delta`$ for the $`a`$, $`b`$ and $`c`$ columns.
- **$`L`$:** each second-derivative term couples one pair of components: ($`w`$, any) through $`ik`$, $`(a,c)`$ and $`(\ell_1,b)`$ in the second equation, $`(a,b)`$ in the third, and $`(a,a)`$, $`(b,b)`$, $`(c,c)`$ in the two mean conditions. So $`L`$ is the maximum of the corresponding column bounds of $`A`$.

Hence $`u\mapsto u-AF(u)`$ maps the closed $`R`$-ball around $`\bar u(s)`$ into itself and is a contraction. $`Z<1`$ makes $`A\,DF(\bar u)`$ invertible, so $`A`$ is onto. Its finite block is then invertible, and $`A`$ is injective. So $`F`$ has exactly one zero $`u^*`$ in the ball, for every $`\varepsilon`$ in the box.

*The zero is a real orbit.* The conjugation that sends $`(w,\ell,a_k,\ldots)`$ to $`(\overline w,\overline\ell,\overline{a_{-k}},\ldots)`$ maps zeros to zeros (it sends the phase equation $`i(a_1-a_{-1})=0`$ to itself) and preserves the ball, because $`\bar u(s)`$ is conjugation symmetric. By uniqueness $`u^*`$ is symmetric, so $`w,\ell_1,\ell_2`$ and the functions are real. The checker verifies $`w>0`$. From $`F=0`$ the sequences $`(ka_k),(kb_k),(kc_k)`$ are in $`\ell^1`$, so the functions are $`C^1`$ and solve (5.2). The checker verifies $`b_1\ne0`$, so Lemma 5.1 applies when $`\varepsilon>0`$.

*The mean.* On this orbit (I) reads $`\mathrm{mean}(x^2z)/(\beta(r-1)^2)=(1+\sigma)c_0-\sigma\sum_kc_kc_{-k}`$. The checker bounds this below on each box, with error $`11R+10(2\lVert\bar c\rVert R+R^2)`$, and gets a value above 1 on all 11 boxes. The smallest margin is $`5.3\cdot10^{-8}`$, in the box that ends at $`\varepsilon=0.169359`$. In the box before it, which ends at $`0.16935`$, the margin is $`1.05\cdot10^{-5}`$. The boxes cover $`(0,0.169359]`$, and $`1+1/0.169359^2=1028682470881/28682470881`$. The orbit is nonconstant because $`b_1\ne0`$. ∎

## 6. Corollary 5: large r for general parameters

**This section is a consequence of published work, with a worked-out threshold.** The orbit, its stability and the averages of $`z`$ and $`z^2`$ on it are from Ovsyannikov, Rademacher, Welter and Lu (2023), [arXiv:2302.14525](https://arxiv.org/abs/2302.14525), Proposition 2.3 and equation (40). Put into Goluskin's identity (I), these averages give the mean of $`x^2z`$.

Let $`m\in(0,1)`$ be an elliptic parameter, $`K=K(m)`$, $`E=E(m)`$, $`e=E/K`$, and set

```math
c=\frac{2\sigma-\beta}{\beta+2}=2\lambda-1,\qquad\lambda=\frac{\sigma+1}{\beta+2},\qquad R(m)=\frac{1-2e}{e-1+m},
```

and let $`m_*\approx0.8261`$ be the root of $`2E=K`$.

*Input.* They prove: for $`\lambda>2/3`$ and all sufficiently large $`r`$ there is an asymptotically stable symmetric periodic orbit, $`O(\varepsilon)`$-close in the variables (5.1) to an explicit periodic solution of the $`\varepsilon=0`$ system. Its elliptic parameter $`m\in(m_*,1)`$ is the unique solution of their equation (24), which they credit to Sparrow and Swinnerton-Dyer, and it decreases as $`\lambda`$ increases. We use this result as published and have not re-proved it.

*The mean on the limit orbit.* On the orbits for $`\varepsilon>0`$, (5.3) holds (it is 0.3 rewritten). Let $`\varepsilon\to0`$. The limit solution $`a'=\sigma b`$, $`b'=a-ac`$, $`c'=ab`$ satisfies, with $`\bar Z=m(c)`$,

```math
m(a^2)=\beta\bar Z,\qquad m(b^2)+\beta m(c^2)=\beta\bar Z,\qquad c=\frac{a^2}{2\sigma}+C_0 .
```

In these three formulas and in the next two, $`c`$ is the function $`c(\tau)`$. From (6.1) on, a factor $`c`$ in front of $`\bar Z`$ is the constant defined above. The first and third formula give $`C_0=\bar Z(1-\beta/(2\sigma))`$. Averaging $`(ab)'`$ gives $`m(a^2c)=m(a^2)+\sigma m(b^2)=\beta[(1+\sigma)\bar Z-\sigma m(c^2)]`$, while $`a^2=2\sigma(c-C_0)`$ gives $`m(a^2c)=2\sigma(m(c^2)-C_0\bar Z)`$. Eliminate:

```math
\sigma(\beta+2)\,m(c^2)=\beta(1+\sigma)\bar Z+(2\sigma-\beta)\bar Z^2 .
```

By (I) the normalised mean of $`x^2z`$ tends to $`(1+\sigma)\bar Z-\sigma m(c^2)`$, and hence

```math
\lim_{r\to\infty}\frac{\mathrm{mean}(x^2z)}{\beta(r-1)^2}=1+(1-\bar Z)(c\bar Z-1).\qquad\text{(6.1)}
```

*$`\bar Z`$ in terms of $`m`$.* $`a''=\sigma(1-C_0)a-a^3/2`$, so $`a=2\sqrt m\,\Omega\,\mathrm{cn}(\Omega\tau,m)`$ with $`\sigma(1-C_0)=(2m-1)\Omega^2`$. Since $`\mathrm{mean}(\mathrm{cn}^2)=(e-1+m)/m`$, we get $`\beta\bar Z=4\Omega^2(e-1+m)`$ and $`\sigma(1-\bar Z)=\Omega^2(1-2e)`$. Therefore

```math
\bar Z=\frac1{1+\frac\beta{4\sigma}R(m)},\qquad0<\bar Z<1.\qquad\text{(6.2)}
```

Inserting $`\mathrm{mean}(\mathrm{cn}^4)=[2(2m-1)\,\mathrm{mean}(\mathrm{cn}^2)+1-m]/(3m)`$ in the formula for $`m(c^2)`$ gives the modulus equation

```math
c=\frac{(2m-1)e+1-m}{3(1-2e)(e-1+m)},\qquad\text{(6.3)}
```

which is the same condition as (24) of the cited paper, there credited to Sparrow and Swinnerton-Dyer (Appendix K of Sparrow's book). The algebra is checked in `checks/check_hopf.py`.

**Corollary 5.** Fix $`\beta>0`$. For $`\sigma>(2\beta+1)/3`$ (that is, $`\lambda>2/3`$) the equation $`c\bar Z=1`$ has exactly one root $`\sigma=\sigma^*(\beta)`$, and $`\sigma^*(\beta)>\beta+1`$. For every $`\sigma>\sigma^*(\beta)`$ the bound (B) fails for all sufficiently large $`r`$, on an open set of initial conditions. For $`\sigma<\sigma^*(\beta)`$ with $`\lambda>2/3`$ the same periodic orbit has $`\mathrm{mean}(x^2z)<\beta(r-1)^2`$ for all sufficiently large $`r`$, so it does not violate (B).

*Proof.* By (6.1) and $`0<\bar Z<1`$ the sign is that of $`c\bar Z-1`$. For $`\lambda>2/3`$ we have $`c>1/3`$. We show that $`c\bar Z`$ is increasing in $`\sigma`$ there. As $`\sigma`$ increases, $`\lambda`$ and $`c`$ increase strictly, and $`m`$ decreases.

*$`R`$ is increasing on $`(m_*,1)`$.* Write $`n=1-m`$. From the standard derivatives of $`E`$ and $`K`$, $`de/dm=-(e^2-2en+n)/(2mn)`$, and

```math
2mn(e-n)^2R'(m)=(m-n)e^2+2ne-n .
```

For $`m>1/2`$ and $`e>0`$ the right side is positive exactly when $`e>\sqrt n/(\sqrt m+\sqrt n)=k'/(k+k')`$, with $`k=\sqrt m`$ and $`k'=\sqrt n`$. But $`E/K>k'`$ ([DLMF 19.9.8](https://dlmf.nist.gov/19.9.E8)), and $`k+k'>1`$. So $`R'>0`$.

Hence $`R`$ decreases with $`\sigma`$, $`\beta/(4\sigma)`$ decreases, and $`\bar Z`$ increases. So $`c\bar Z`$ is strictly increasing. At $`\sigma=\beta+1`$ we have $`c=1`$ and $`c\bar Z<1`$. As $`\sigma\to\infty`$, $`m\to m_*`$, $`R\to0`$ and $`\bar Z\to1`$, so $`c\bar Z\to\infty`$. By continuity there is exactly one crossing $`\sigma^*>\beta+1`$. For $`\sigma>\sigma^*`$ the limit in (6.1) exceeds 1, so the periodic orbit violates (B) for all large $`r`$. It is asymptotically stable, so every trajectory in its basin has the same mean, and the basin contains an open set. ∎

Numerical values of $`\sigma^*`$ (not rigorous): $`\beta=1`$: 2.1915; $`\beta=2`$: 3.3262; $`\beta=8/3`$: 4.0763; $`\beta=4`$: 5.5709; $`\beta=8`$: 10.0405.

*Credit.* Section 3 of the cited paper already computes the large-$`r`$ averages of $`z`$, $`z^2`$ and $`z^3`$ on this orbit. By Goluskin's identity (I), $`\mathrm{mean}(x^2z)`$ is a combination of the first two, so Corollary 5 is a short consequence of the two papers. We did not find elsewhere the closed form (6.1), the definition of $`\sigma^*`$ and the argument that the root is unique.
