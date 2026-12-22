# Proof

Everything below is elementary algebra. The identities behind sections 2 to 7, 8(b) and 8(d) are also checked symbolically by `checks/check_identities.py`, starting from the differential equations. Sections 2 to 6 are checked in Lean as well ([lean/HK8.lean](lean/HK8.lean)), except the uniqueness of the root in section 4 and the infeasible case $`c_8=0`$ at the end of section 6. Equation numbers are those of arXiv v2.

**Contents:** [0. Setting](#0-setting-and-notation) · [1. Statement](#1-statement) · [2. Admissible V](#2-what-an-admissible-quadratic-v-looks-like) · [3. Lower bound](#3-lower-bound) · [4. The quartic](#4-the-quartic) · [5. Upper bound](#5-upper-bound-a-v-that-attains-it) · [6. The reduced problem](#6-the-reduced-problem-of-appendix-d) · [7. Parametric form](#7-parametric-form) · [8. Consequences](#8-consequences) · [9. Remark on symmetry](#9-remark-what-symmetry-does-and-does-not-remove)

## 0. Setting and notation

The HK8 model (Olson, Goluskin, Schultz, Doering, [Physica D 415 (2020) 132748](https://doi.org/10.1016/j.physd.2020.132748), Eq. (10)) is a system of eight ordinary differential equations $`x'=f(x)`$ in the variables $`\psi_{11},\psi_{01},\psi_{12},\theta_{11},\theta_{02},\theta_{12},\psi_{03},\theta_{04}`$, with parameters $`k,\sigma,R>0`$. With $`x=k^2`$, $`A=x+1`$, $`B=x+4`$ it reads

```math
\begin{aligned}
\psi_{11}'&=-\sigma A\psi_{11}+\tfrac{\sigma k}{A}\theta_{11}+\tfrac{k(x+3)}{2A}\psi_{01}\psi_{12}-\tfrac{3k(x-5)}{2A}\psi_{12}\psi_{03},\\
\psi_{01}'&=-\sigma\psi_{01}-\tfrac{3k}4\psi_{11}\psi_{12},\\
\psi_{12}'&=-\sigma B\psi_{12}-\tfrac{\sigma k}{B}\theta_{12}-\tfrac{k^3}{2B}\psi_{11}\psi_{01}+\tfrac{3k(x-8)}{2B}\psi_{11}\psi_{03},\\
\theta_{11}'&=-A\theta_{11}+Rk\psi_{11}-k\psi_{11}\theta_{02}-\tfrac k2\psi_{01}\theta_{12}+\tfrac{3k}2\theta_{12}\psi_{03},\\
\theta_{02}'&=-4\theta_{02}+\tfrac k2\psi_{11}\theta_{11},\\
\theta_{12}'&=-B\theta_{12}-Rk\psi_{12}+\tfrac k2\psi_{01}\theta_{11}-\tfrac{3k}2\psi_{03}\theta_{11}+2k\psi_{12}\theta_{04},\\
\psi_{03}'&=-9\sigma\psi_{03}+\tfrac k4\psi_{11}\psi_{12},\\
\theta_{04}'&=-16\theta_{04}-k\psi_{12}\theta_{12}.
\end{aligned}
```

The heat transport is the time average of

```math
\Phi=1+\frac{2\theta_{02}+4\theta_{04}}{R}.
```

If $`V`$ is a polynomial and $`S=U-\Phi-f\cdot\nabla V`$ is nonnegative everywhere, then every bounded trajectory has mean heat transport at most $`U`$. All trajectories are bounded forward in time: for $`W=(k^2+1)\psi_{11}^2+2\psi_{01}^2+(k^2+4)\psi_{12}^2+18\psi_{03}^2+\theta_{11}^2+\theta_{12}^2+2\theta_{02}^2+2\theta_{04}^2-4(R+\sigma)\theta_{02}-2(R+\sigma)\theta_{04}`$ the derivative $`f\cdot\nabla W`$ is a negative definite quadratic form plus linear terms. Let $`U_2^*`$ be the infimum of the $`U`$ obtainable with $`V`$ of degree at most 2.

Write $`x=k^2`$, $`A=x+1`$, $`B=x+4`$, $`L_1=A^3/x`$, $`L_2=B^3/x`$ (the paper's $`R_{L1}`$, $`R_{L2}`$), and

```math
r=\sqrt{\frac{5x-4}{5x+11}},\qquad \rho=\sqrt{\frac{L_2}{L_1}}=\Bigl(\frac BA\Bigr)^{3/2},\qquad \ell=\frac{L_1}{R}.
```

The paper defines $`k'\approx1.00319`$ by $`(5x+11)L_1=(5x-4)L_2`$. Clearing denominators, $`k>k'`$ is the condition $`30x^3+144x^2+90x-267>0`$, which is the same as $`r\rho>1`$. Always $`r<1<\rho`$.

For $`k>k'`$ the paper's threshold (39) is

```math
R'=-\frac{15L_1}{2(5x-4)}+\sqrt{\frac{5x+11}{5x-4}\,L_1L_2}
  =L_1\Bigl[\frac12+\frac{\rho}{r}-\frac1{2r^2}\Bigr].
```

Since $`r\rho>1`$, the bracket is $`(r^2+2r\rho-1)/(2r^2)>(r^2+1)/(2r^2)>1`$. So $`R>R'`$ implies $`R>L_1`$ and $`\ell<1`$.

## 1. Statement

For $`0<m<1`$ put

```math
u=\frac{r(r+m\rho)}{r^2+m},\qquad v=\frac{r+m\rho}{\rho(r^2+m)},\qquad u=r\rho\,v,
```

```math
g(m)=\frac{1+m}{1+m^2}\Bigl[1+m-\ell\,\frac{(r+m\rho)^2}{r^2+m}\Bigr],
```

and $`q(m)=q_4m^4+q_3m^3+q_2m^2+q_1m+q_0`$ with

```math
\begin{aligned}
q_4&=\ell\rho(\rho+2r-r^2\rho)-2,\\
q_3&=2\bigl[\ell(r^2+2r\rho-\rho^2)-2r^2\bigr],\\
q_2&=2(1-r^4)-\ell(\rho-r)(r^3+3r^2\rho+3r+\rho),\\
q_1&=2r^2\bigl[2-\ell(\rho^2+2r\rho-r^2)\bigr],\\
q_0&=r^2\bigl[2r^2-\ell(r^2+2r\rho-1)\bigr].
\end{aligned}
```

**Theorem.** Let $`k>k'`$, $`R>R'(k)`$, $`\sigma>0`$.

1. $`q`$ has exactly one root $`m_*`$ in $`(0,1)`$.
2. $`U_2^*=1+2g(m_*)`$. The minimum is attained, and it does not depend on $`\sigma`$.
3. It is the same whether $`S`$ is required to be a sum of squares or only nonnegative.
4. It equals the minimum of the paper's reduced problem (D.5)–(D.7). So the assumptions behind the reduction lose nothing.

**Parametric form.** The map $`m\mapsto R(m)`$ with

```math
\frac{R(m)}{L_1}=\frac{(1+2m-m^2)\,\rho^2v(2-v)-(m^2+2m-1)\,u(2-u)}{2(1-m^2)}
```

is a strictly increasing bijection from $`(0,1)`$ to $`(R',\infty)`$, and at $`R=R(m)`$

```math
U_2^*=1+\frac{2(1+m)^2\bigl[1-(L_1/R)\,u(2-u)\bigr]}{1+2m-m^2}.
```

## 2. What an admissible quadratic V looks like

Let $`V`$ be any polynomial of degree at most 2 with $`S\ge0`$ everywhere. The model has two sign symmetries, which generate a group of four sign changes. $`\Phi`$ is invariant, and replacing $`V`$ by its average over the group replaces $`S`$ by its average. So the averaged $`V`$ is still admissible with the same $`U`$. An invariant $`V`$ has the form (the constant is irrelevant)

```math
\begin{aligned}
V={}&c_1\theta_{02}+c_2\theta_{04}+c_3\psi_{11}^2+c_4\psi_{01}^2+c_5\psi_{12}^2+c_6\theta_{11}^2+c_7\theta_{02}^2+c_8\theta_{12}^2\\
&+c_9\psi_{01}\psi_{03}+c_{10}\psi_{03}^2+c_{11}\theta_{04}^2+d_1\psi_{11}\theta_{11}+d_2\psi_{12}\theta_{12}+d_3\theta_{02}\theta_{04}.
\end{aligned}
```

$`S`$ has degree at most 3 and is nonnegative, so its cubic part is zero (replace $`x`$ by $`tx`$ and let $`t\to\pm\infty`$). Reading off cubic coefficients gives $`d_1=d_2=d_3=0`$, together with

```math
c_6=c_8,\qquad c_7=c_{11}=2c_8,
```

```math
6c_4=c_9+\frac{4(x+3)}{A}c_3-\frac{4x}{B}c_5,\qquad
\frac23c_{10}=c_9+\frac{4(x-5)}{A}c_3-\frac{4(x-8)}{B}c_5.
```

These are the paper's relations (41). The paper states that (40), which has no $`d`$-terms, is the most general form under these two conditions; the short derivation is included here. What is left of $`S`$ is quadratic, so $`S\ge0`$ and "$`S`$ is a sum of squares" mean the same thing. $`S`$ splits as in the paper's (45) into four blocks:

* $`Q_1`$ in $`(\psi_{11},\theta_{11})`$: $`\;2\sigma Ac_3\psi_{11}^2-k\bigl(\tfrac{c_1}2+2Rc_8+\tfrac{2\sigma c_3}A\bigr)\psi_{11}\theta_{11}+2Ac_8\theta_{11}^2`$
* $`Q_3`$ in $`(\psi_{12},\theta_{12})`$: $`\;2\sigma Bc_5\psi_{12}^2+k\bigl(c_2+2Rc_8+\tfrac{2\sigma c_5}B\bigr)\psi_{12}\theta_{12}+2Bc_8\theta_{12}^2`$
* $`Q_2`$ in $`(\psi_{01},\psi_{03})`$, whose value at $`(-27,1)`$ is $`\;216\sigma\bigl[(5x+11)\tfrac{c_3}A-(5x-4)\tfrac{c_5}B\bigr]`$
* $`Q_4`$: $`\;U-1+2(2c_1-\tfrac1R)\theta_{02}+2(8c_2-\tfrac2R)\theta_{04}+16c_8\theta_{02}^2+64c_8\theta_{04}^2`$

## 3. Lower bound

**Claim.** $`U\ge1+2g(m)`$ for every $`m>0`$.

Fix $`m>0`$ and set

```math
\tau=\frac{R}{1+m^2}\Bigl[1+m-\ell\,\frac{(r+m\rho)^2}{r^2+m}\Bigr],\qquad\text{so}\qquad g(m)=\frac{(1+m)\tau}R .
```

If $`\tau\le0`$, then $`g(m)\le0`$. Since $`S(0)=U-1\ge0`$, the claim holds. Let $`\tau>0`$. Note

```math
1-\frac1u=\frac{m(r\rho-1)}{r(r+m\rho)}\ge0,\qquad
m\Bigl(\frac1v-1\Bigr)=r^2\Bigl(1-\frac1u\Bigr),\qquad
u+m\rho^2v=\frac{(r+m\rho)^2}{r^2+m}.
```

Put $`s=A^2u/k`$ and $`t=B^2v/k`$, and evaluate the averaged $`S`$ at the point

```math
\begin{aligned}
&\psi_{11}^2=\frac{8\tau}{ks},\quad \theta_{11}=s\psi_{11},\quad
\psi_{12}^2=\frac{8\tau m}{kt},\quad \theta_{12}=-t\psi_{12},\quad
\theta_{02}=\tau,\quad \theta_{04}=\frac{\tau m}2,\\
&\psi_{03}^2=\frac{2\tau(u-1)}{27u(5x+11)},\quad \psi_{01}=-27\psi_{03}.
\end{aligned}
```

The value is linear in the coefficients of $`V`$, and every coefficient drops out:

* $`c_1`$ and $`c_2`$ cancel between $`Q_1`$ and $`Q_4`$, and between $`Q_3`$ and $`Q_4`$.
* The factor of $`c_8`$ is $`16\tau[\tau(1+m^2)+L_1u+mL_2v-R(1+m)]=0`$, by the definition of $`\tau`$ and $`L_2=\rho^2L_1`$.
* The factor of $`c_3`$ is $`16\sigma\tau(1/u-1)/A+216\sigma\psi_{03}^2(5x+11)/A=0`$, by the choice of $`\psi_{03}`$.
* The factor of $`c_5`$ is $`16\sigma\tau m(1/v-1)/B-216\sigma\psi_{03}^2(5x-4)/B=0`$, by $`m(1/v-1)=r^2(1-1/u)`$ and $`r^2=(5x-4)/(5x+11)`$.

What remains is $`0\le S=U-1-2\tau(1+m)/R=U-1-2g(m)`$. ∎

This holds for every admissible quadratic $`V`$, with no assumption on its form.

## 4. The quartic

Differentiating, $`g'(m)=q(m)/\bigl((1+m^2)^2(r^2+m)^2\bigr)`$.

**There is a root in (0,1).** $`q(0)=2r^4\ell(R-R')/L_1>0`$, and

```math
q(1)=-2\ell(r+\rho)\bigl[(1-r)^3+(\rho-1)(3r^2+1)\bigr]<0.
```

**There is only one.** Use Descartes' rule of signs.

* $`q_3<0`$. Indeed $`q(0)>0`$ says $`2r^2/\ell>r^2+2r\rho-1`$, which exceeds $`r^2+2r\rho-\rho^2`$.
* If $`q_1\le0`$ then $`q_2<0`$. If $`q_1\le0`$ then $`2\le\ell(\rho^2+2r\rho-r^2)`$, so $`q_2\le-\ell E`$ with

```math
\begin{aligned}
E&=(\rho-r)(r^3+3r^2\rho+3r+\rho)-(1-r^4)(\rho^2+2r\rho-r^2)\\
&=r^2\bigl[(1-r)^3(1+r)+2(\rho-1)(3+r^2-r+r^3)+(3+r^2)(\rho-1)^2\bigr]>0.
\end{aligned}
```

So the signs of $`(q_0,q_1,q_2,q_3)`$ change exactly once, and the whole list changes at most twice. If $`q_4\le0`$ there is one change, hence one positive root, and it lies in $`(0,1)`$. If $`q_4>0`$ there are two changes, hence at most two positive roots. One of them exceeds 1, because $`q(1)<0`$ and $`q\to+\infty`$. So exactly one lies in $`(0,1)`$. ∎

## 5. Upper bound: a V that attains it

Let $`m=m_*`$ and put

* $`P=R-L_1u(2-u)`$ and $`Q=R-L_2v(2-v)`$. Since $`u(2-u)\le1`$, $`P\ge R-L_1>0`$.
* $`a=2(1+m)/(1+m^2)`$ and $`b=ma`$. Then $`a^2+b^2=2(a+b)`$, $`a-1=(1+2m-m^2)/(1+m^2)>0`$ and $`b-1=(m^2+2m-1)/(1+m^2)`$.

The identity $`(1+2m-m^2)Q-(m^2+2m-1)P=R\,q(m)/(r^2+m)^2`$ gives, at the root, $`(a-1)Q=(b-1)P`$. Define

```math
c_8=\frac{a-1}{8RP}>0,\qquad c_5=\frac{BL_2v^2c_8}\sigma,\qquad c_3=\mu c_5\quad\text{with}\quad \mu=\frac{(5x-4)A}{(5x+11)B},
```

```math
c_1=\frac{1-a}{2R},\qquad c_2=\frac{1-b}{4R},\qquad c_9=\frac{108c_5}{B(5x+11)},
```

and the other coefficients from section 2. As $`u=r\rho v`$, $`c_3=AL_1u^2c_8/\sigma`$. With $`s=A^2u/k`$ and $`t=B^2v/k`$, the choice of $`c_8`$ makes $`1/R+8c_8P=a/R`$ and $`1/R+8c_8Q=b/R`$, and then

```math
\begin{aligned}
S={}&2Ac_8(s\psi_{11}-\theta_{11})^2+2Bc_8(t\psi_{12}+\theta_{12})^2+\frac{20\sigma c_5}{B(5x+11)}(\psi_{01}+27\psi_{03})^2\\
&+16c_8\Bigl(\theta_{02}-\frac{a}{16Rc_8}\Bigr)^2+64c_8\Bigl(\theta_{04}-\frac{b}{32Rc_8}\Bigr)^2,
\end{aligned}
```

provided

```math
U-1=\frac{a^2+b^2}{16R^2c_8}=\frac{a+b}{8R^2c_8}=\frac{(a+b)P}{R(a-1)}=\frac{2(1+m)^2P}{(1+2m-m^2)R}.
```

This last quantity equals $`2g(m)`$ when $`q(m)=0`$, because their difference is a multiple of $`q(m)`$. So $`U=1+2g(m_*)`$ is attained, which with section 3 proves statements 2 and 3. ∎

## 6. The reduced problem of Appendix D

For any $`c_5\ge0`$ and $`c_8>0`$ the $`V`$ in the paper's family (D.4) gives, by completing squares as in section 5, a sum of five squares with $`U`$ given by (D.6). So the minimum of (D.6) is at least $`U_2^*`$. The $`V`$ of section 5 belongs to (D.4), and there $`\sqrt{\sigma\mu c_5c_8}=A^2uc_8/k`$ and $`\sqrt{\sigma c_5c_8}=B^2vc_8/k`$, so it attains $`U_2^*`$. This is statement 4.

The paper's (D.5) also allows $`c_8=0`$, where (D.6) is undefined. That case is infeasible: $`Q_1\ge0`$ would force $`c_1=-4\sigma c_3/A\le0`$, while $`Q_4\ge0`$ would force $`c_1=1/(2R)`$. ∎

## 7. Parametric form

$`\ell`$ enters $`q`$ linearly:

```math
q(m)=(r^2+m)^2\bigl\{2(1-m^2)-\ell\bigl[(1+2m-m^2)\rho^2v(2-v)-(m^2+2m-1)u(2-u)\bigr]\bigr\}.
```

Solving $`q(m)=0`$ for $`R=L_1/\ell`$ gives $`R(m)`$. Substituting $`m=0`$ gives $`R(0)=R'`$.

**$`R(m)>R'`$ on $`(0,1)`$.** As $`m\to1`$, $`q(1)<0`$ for every $`\ell>0`$, so the square bracket multiplying $`\ell`$ is positive at $`m=1`$ and $`R(m)\to+\infty`$. By continuity it is enough that $`R(m)\ne R'`$ on $`(0,1)`$, that is, that at $`R=R'`$ the quartic has no root in $`(0,1)`$. There $`q_0=0`$ and $`2/\ell=(r^2+2r\rho-1)/r^2`$. The sign of $`q_1`$ is that of

```math
(r^2+2r\rho-1)-r^2(\rho^2+2r\rho-r^2)=-(r\rho-1)^2-r^2(2r\rho-1-r^2)<0,
```

since $`r\rho>1>r`$. So $`q_1<0`$, hence $`q_2<0`$ and $`q_3<0`$ as in section 4. Dividing by $`m`$, there is at most one sign change, so at most one positive root. If there is one, then $`q_4>0`$, and the root exceeds 1 because $`q(1)<0`$.

**Bijection.** By section 4 each $`R>R'`$ is taken exactly once on $`(0,1)`$. $`R(m)`$ is continuous, so it is a strictly increasing bijection onto $`(R',\infty)`$. ∎

## 8. Consequences

### (a) The bound increases strictly with R

By sections 3 to 5, $`U_2^*`$ is the maximum of $`1+2g(m)`$ over $`0<m<1`$, and for each $`m`$ the expression $`g(m)`$ strictly increases with $`R`$.

### (b) The explicit bound (D.1) is never optimal in this regime

Let $`k>k'`$ and $`R>R'`$. (D.1) equals $`1+2\lambda`$, where $`\lambda`$ is the largest eigenvalue of

```math
\begin{pmatrix}1-\ell&1-\ell\rho\\1-\ell\rho&1-\ell\rho^2\end{pmatrix}.
```

For each $`m`$, replacing $`r`$ by 1 in $`g`$ gives the Rayleigh quotient of this matrix at $`(1,m)`$. Also

```math
\frac{d}{dr}\,\frac{(r+m\rho)^2}{r^2+m}=\frac{2m(r+m\rho)(1-r\rho)}{(r^2+m)^2}<0
```

from $`r`$ up to 1. So $`g(m_*)`$ is strictly below the Rayleigh quotient at $`m_*`$, which is at most $`\lambda`$.

### (c) Large R

For fixed $`k>k'`$, $`m_*\to1`$ and

```math
U_2^*=5-\frac{2(r+\rho)^2L_1}{(1+r^2)R}+O(R^{-2}).
```

The limit 5 is already in the paper (section 7.4). Only the $`1/R`$ term is added here. Section 7 gives $`m_*\to1`$. Write $`g=G_0-\ell G_1`$ with $`G_0=(1+m)^2/(1+m^2)`$. Since $`G_0(1)=2`$, $`G_0'(1)=0`$ and $`G_0''(1)=-1`$, we get $`m_*=1+O(\ell)`$ and $`g(m_*)=2-\ell G_1(1)+O(\ell^2)`$, where $`G_1(1)=(r+\rho)^2/(1+r^2)`$.

### (d) The third regime

Let $`k\le k'`$ and $`R>R'=(L_1+L_2)/2`$. The paper proves the bound (49),

```math
N\le1+\frac{P_0+Q_0+n}R,\qquad P_0=R-L_1,\quad Q_0=R-L_2,\quad n=\sqrt{2(P_0^2+Q_0^2)},
```

and reports numerically that it is optimal among quadratic $`V`$. It is.

*Lower bound, valid for every $`k>0`$ and $`R>(L_1+L_2)/2`$.* Repeat section 3 with $`u=v=1`$ and $`\psi_{01}=\psi_{03}=0`$. The $`c_3`$ and $`c_5`$ factors vanish at once, and the $`c_8`$ factor vanishes for $`\tau=(P_0+mQ_0)/(1+m^2)`$. So $`U-1\ge2(1+m)(P_0+mQ_0)/(R(1+m^2))`$ whenever $`\tau\ge0`$. Take $`m=(n+2Q_0)/(n+2P_0)`$. It is positive because $`P_0>Q_0`$ and $`P_0+Q_0>0`$ give $`P_0>\lvert Q_0\rvert`$, so that $`n>2\lvert Q_0\rvert`$. For this $`m`$ the right side equals $`(P_0+Q_0+n)/R`$, which is positive, so $`\tau>0`$.

*Attainment.* This is in the paper, with the last step by computer quantifier elimination. By hand: with $`c_3=AL_1c_8/\sigma`$ and $`c_5=BL_2c_8/\sigma`$, let

```math
\alpha=\frac{4(x+3)}Ac_3-\frac{4x}Bc_5,\qquad \beta=\frac{4(x-5)}Ac_3-\frac{4(x-8)}Bc_5 .
```

$`Q_2`$ is the form with matrix entries $`(c_9+\alpha)\sigma/3`$, $`5\sigma c_9`$, $`27\sigma(c_9+\beta)`$. Choose $`c_9=9(\alpha+\beta)/32`$. Then $`\det Q_2=(9\sigma^2/64)(9\alpha+\beta)(\alpha+9\beta)`$, and $`32(c_9+\alpha)=\tfrac92(9\alpha+\beta)+\tfrac12(\alpha+9\beta)`$, with the same formula for $`\beta`$ after swapping. So it is enough that

```math
\begin{aligned}
9\alpha+\beta&=\frac{8c_8}\sigma\bigl[(5x+11)L_1-(5x-4)L_2\bigr]\ge0,\\
\alpha+9\beta&=\frac{8c_8}\sigma\bigl[(5x-21)L_1-(5x-36)L_2\bigr]\ge0.
\end{aligned}
```

The first is exactly $`k\le k'`$. For the other blocks take $`c_8=1/(4Rn)`$, $`c_1=-4P_0c_8`$ and $`c_2=-2Q_0c_8`$. Then $`Q_1`$ and $`Q_3`$ are the squares of section 5 with $`u=v=1`$, and $`Q_4\ge0`$ holds with $`U-1=\bigl[(1+2P_0/n)^2+(1+2Q_0/n)^2\bigr]n/(4R)=(P_0+Q_0+n)/R`$. The second inequality above holds because $`x<21/5`$ there, $`36-5x>21-5x>0`$ and $`L_2>L_1`$.

### (e) All four regimes

For $`L_1<R\le R'`$ the optimum is $`3-2L_1/R`$: the paper gives a quadratic $`V`$, and the $`L_1`$ equilibria attain the value. In the notation below, one such $`V`$ has $`c_1=-1/(2R)`$, $`c_2=1/(4R)`$, $`c_8=1/(8R(R-L_1))`$ and the same rule for $`c_3,c_5,c_9`$. Then $`Q_1`$ is a perfect square, and $`Q_3\ge0`$ says $`2R\le L_1+L_2v(2-v)=2R'`$. For $`R<L_1`$ the optimum is 1, attained by the zero equilibrium. The paper supports the bound 1 by the global attraction of that equilibrium and displays no quadratic $`V`$. One with $`U=1`$ is

```math
c_1=\frac1{2R},\quad c_2=\frac1{4R},\quad c_8=\frac1{8R(L_1-R)},\quad c_3=\frac{AL_1c_8}\sigma,\quad c_5=\frac{BL_2v^2c_8}\sigma,
```

where for $`k\le k'`$ we take $`v=1`$ and $`c_9=9(\alpha+\beta)/32`$ as in (d), and for $`k>k'`$ we take $`v=1/(r\rho)`$ and $`c_9=108c_5/(B(5x+11))`$. Then $`Q_4\ge0`$ is immediate, $`Q_2\ge0`$ as in (d) or section 5, and $`Q_1,Q_3\ge0`$ reduce to

```math
8Rc_8(L_1-R)\ge1\qquad\text{and}\qquad 8Rc_8\bigl(L_2v(2-v)-R\bigr)\ge1.
```

The second follows from the first. For $`v=1`$ this is $`L_2>L_1`$. For $`v=1/(r\rho)`$ it is $`L_2v(2-v)=L_1(2r\rho-1)/r^2>L_1`$.

At $`R=L_1`$ the infimum is still 1: keep $`c_2,c_3,c_5,c_9`$ as above, take $`c_1=0`$ and $`c_8`$ large. Then $`Q_1,Q_2,Q_3\ge0`$, and $`Q_4\ge0`$ needs only $`U-1\ge1/(16R^2c_8)`$, which tends to 0. But it is not attained: $`U=1`$ forces $`c_1=1/(2R)`$, and at $`\psi_{11}=1`$, $`\theta_{11}=A^2/k`$, all other variables 0, $`S`$ then equals $`-A^2/(4R)<0`$.

With (d) and the Theorem, the best bound from quadratic $`V`$ is known for all $`k,R,\sigma`$, and it never depends on $`\sigma`$. The auxiliary functions of (d) and (e) are tested in exact arithmetic by `checks/other_regimes.py`.

### (f) No square-root formula

The bounds in the other three regimes use only square roots. That is impossible here. Take $`k=2`$, $`R=147`$. Then $`r`$ and $`\rho`$ enter $`q`$ only through $`r^2`$, $`\rho^2`$ and $`\kappa=r\rho`$, so $`q`$ has coefficients in $`K=\mathbb Q(\kappa)`$, $`\kappa^2=8192/3875`$. Reducing modulo 17 (with $`\kappa\mapsto6`$) gives factor degrees 1 and 3, and reducing modulo 19 (with $`\kappa\mapsto4`$) gives an irreducible quartic. A subgroup of $`S_4`$ containing a 4-cycle and a 3-cycle is $`S_4`$, so the Galois group over $`K`$ is $`S_4`$ (`checks/check_no_radical_formula.py`).

$`U_2^*`$ is not in $`K`$. Otherwise $`g(m)=(U_2^*-1)/2`$ becomes, after clearing denominators, a nonzero polynomial equation over $`K`$ of degree at most 3 satisfied by $`m_*`$, which contradicts the irreducibility of $`q`$. As the stabiliser $`S_3`$ of a root is a maximal subgroup of $`S_4`$, $`K(U_2^*)=K(m_*)`$, of degree 4 over $`K`$ with Galois closure of group $`S_4`$. Numbers obtained by field operations and square roots lie in extensions whose Galois closure has order a power of 2. So neither $`m_*`$ nor $`U_2^*`$ is such a number, and no formula using only field operations and square roots of $`k`$, $`R`$ and rational constants can hold throughout the regime. (Quartics are solvable by radicals with cube roots, so a longer formula exists.)

## 9. Remark: what symmetry does and does not remove

> **Status:** this remark was proposed by the AI referee for generic $`k`$ and corrected and completed by one more AI session. A second AI referee session has since read it and repeated every line with its own derivation of the model. No human has read it. The theorem does not use it.

Section 2 first averages $`V`$ and then uses that the cubic part of $`S`$ vanishes. How much does the second step give alone?

**Let $`V`$ have degree at most 2, and let $`f\cdot\nabla V`$ have no cubic part. If $`17k^4+40k^2-4\ne0`$, the quadratic part of $`V`$ already has the form (40) with the relations (41).** So averaging removes only linear terms. At the one positive exception, $`k^2=(6\sqrt{13}-20)/17`$, $`k\approx0.30996`$, there is exactly one further quadratic term, up to a factor. Averaging removes that too.

*Proof.* The four sign changes split the 36 quadratic monomials into four sectors that do not interact.

*Invariant sector (12 monomials).* This is the calculation of section 2, valid for every $`k>0`$.

*Two sectors with only the zero solution.* In each line, the cubic monomial on the left has the listed coefficient as its only unknown, or the only one not yet known to be zero. All factors are nonzero for $`k>0`$.

* $`\psi_{01}^2\psi_{12}`$: $`\psi_{11}\psi_{01}`$. Then $`\psi_{11}^2\psi_{12}`$: $`\psi_{11}\psi_{03}`$. $`\psi_{01}^2\theta_{12}`$: $`\psi_{01}\theta_{11}`$. $`\theta_{12}\psi_{03}^2`$: $`\theta_{11}\psi_{03}`$. $`\psi_{11}\psi_{12}\theta_{11}`$: $`\psi_{12}\theta_{02}`$. $`\psi_{12}^2\theta_{12}`$: $`\psi_{12}\theta_{04}`$. $`\psi_{11}\theta_{11}\theta_{12}`$: $`\theta_{02}\theta_{12}`$. $`\psi_{12}\theta_{12}^2`$: $`\theta_{12}\theta_{04}`$.
* $`\psi_{11}^2\theta_{11}`$: $`\psi_{11}\theta_{02}`$. $`\psi_{01}^2\theta_{11}`$: $`\psi_{01}\theta_{12}`$. $`\theta_{11}\psi_{03}^2`$: $`\theta_{12}\psi_{03}`$. $`\psi_{11}\psi_{12}\theta_{12}`$: $`\psi_{11}\theta_{04}`$. $`\psi_{11}\psi_{01}^2`$: $`\psi_{01}\psi_{12}`$. $`\psi_{11}\psi_{12}^2`$: $`\psi_{12}\psi_{03}`$. $`\psi_{11}\theta_{11}^2`$: $`\theta_{11}\theta_{02}`$. $`\psi_{11}\theta_{02}\theta_{04}`$: $`\theta_{11}\theta_{04}`$.

*The last sector.* $`\psi_{11}^2\psi_{01}`$ and $`\psi_{11}\theta_{02}\theta_{12}`$ remove $`\psi_{11}\psi_{12}`$ and $`\theta_{11}\theta_{12}`$. Let $`p,b,c,d,e,h`$ be the coefficients of $`\psi_{11}\theta_{12}`$, $`\psi_{01}\theta_{02}`$, $`\psi_{01}\theta_{04}`$, $`\psi_{12}\theta_{11}`$, $`\theta_{02}\psi_{03}`$, $`\psi_{03}\theta_{04}`$. Six equations remain. Four of them give

```math
c=\frac{x+3}{2A}p-\frac d2,\quad h=-\frac{3(x-5)}{2A}p+\frac{3d}2,\quad b=-p+\frac xBd,\quad e=3p-\frac{3(x-8)}Bd,
```

and the other two, $`2p-\tfrac34c+\tfrac14h=0`$ and $`-\tfrac34b-d+\tfrac14e=0`$, become

```math
(5x+11)\,p+3A\,d=0,\qquad 3B\,p-(5x-4)\,d=0 .
```

Their determinant is $`-\bigl[(5x+11)(5x-4)+9AB\bigr]=-2(17x^2+40x-4)`$. It vanishes for exactly one $`x>0`$, and there the solution space has dimension one. ∎

`checks/cubic_sectors.py` repeats this by exact elimination, and finds the same exception.
