# Turns of the death rate of a mixture: proofs

> AI-generated, read by one AI referee, no human review. The referee found every theorem correct; the referee's fixes are in this text. The layout and the formulas were set again for this page after that reading, and a few explanations were added.

Everything below is about a mathematical model. Nothing is claimed about real populations, and nothing here is medical, demographic or actuarial advice.

**Known before.** Theorem A follows from a rule of Z.-X. Mao and J.-F. Tian ([arXiv:2404.18168](https://arxiv.org/abs/2404.18168), rule 2.6) by a limit. Lemma 1 uses the auxiliary function of I. Pinelis's l'Hospital-type rules. We give proofs so that the text is complete. See [PRIOR_WORK.md](PRIOR_WORK.md).

A *turn* is a point where the function changes between rising and falling.

## 0. Set-up

Groups $`i=1,\ldots,n`$ have frailties $`0\lt\theta_1\lt\cdots\lt\theta_n`$ and weights $`p_i\gt0`$. The survival of group $`i`$ is $`e^{-\theta_iz}`$, where $`z`$ is the cumulative baseline rate. Let

```math
M(z)=\sum_ip_ie^{-\theta_iz},\qquad E(z)=-\frac{M'(z)}{M(z)},
```

so $`E(z)`$ is the mean of $`\theta`$ among the living. Let $`\mathrm{Var}(z)`$ be its variance among the living; then $`E'=-\mathrm{Var}`$. The population rate is $`\lambda(z)E(z)`$, where $`\lambda`$ is the baseline rate written as a function of $`z`$.

* **Gompertz:** $`\lambda=bz`$, so the rate is $`b\,r(z)`$ with $`r=zE`$. If the group rates are written $`\theta_ie^{bt}`$ with $`z=e^{bt}`$, read $`\theta_i/b`$ for $`\theta_i`$.
* **Weibull with shape $`k`$:** $`\lambda=\mathrm{const}\cdot z^a`$ with $`a=1-1/k`$.

**Shares at the start.** The $`p_i`$ are the shares at $`z=0`$. For Gompertz with $`\lambda=bz`$ that is time minus infinity, not age 0. If the population starts at $`z=z_0\gt0`$ with shares $`\pi_i`$, then $`p_i`$ is proportional to $`\pi_ie^{\theta_iz_0}`$. With $`z=e^{bx}`$, $`x`$ = age, we have $`z_0=1`$ and $`\theta_i`$ = (rate of group $`i`$ at age 0)$`/b`$, so $`p_i`$ is proportional to $`\pi_ie^{\theta_i}`$. Upper bounds on turns, 4.2 and 4.3 stay valid after a start at $`z_0`$ (4.3 with these $`p_i`$). For $`\lambda=z^a`$ started at $`z=0`$ (Weibull) and for $`\lambda=1+bz`$, the $`p_i`$ are the shares at age 0.

**Turn number.** For a real function $`f`$ on an interval, $`T(f)`$ is the largest $`m`$ (or infinity) for which there are

```math
u_0\lt v_0\le u_1\lt v_1\le\cdots\le u_m\lt v_m
```

with $`f(v_j)-f(u_j)`$ nonzero and alternating in sign ($`T=0`$ if $`f`$ is monotone). Such pairs are called an *alternating chain*. Facts:

* (a) For a non-constant real-analytic $`f`$, $`T(f)`$ is the number of turns.
* (b) $`T`$ is unchanged by a strictly monotone change of variable, increasing or decreasing.
* (c) If $`f_N\to f`$ pointwise, then $`T(f)\le\liminf T(f_N)`$, since finitely many strict inequalities persist.
* (d) Restriction to a smaller interval cannot raise $`T`$.

## 1. Lemma 1: ratio of integrals

> **Lemma 1.** Let $`g\gt0`$ on $`(c,d)`$ and $`f`$ be real, both locally bounded and measurable on $`(c,d)`$ and integrable at $`c`$. Let $`F=\int_cf`$ and $`G=\int_cg`$. Then $`T(F/G)\le T(f/g)`$.

*Proof.* Let $`\varrho=f/g`$ and

```math
X(y)=G(y)\varrho(y)-F(y)=\int_c^y(\varrho(y)-\varrho(u))\,g(u)\,du .
```

$`F/G`$ is locally absolutely continuous and $`(F/G)'=gX/G^2`$ almost everywhere. For $`y\lt y'`$,

```math
X(y')-X(y)=G(y)(\varrho(y')-\varrho(y))+\int_y^{y'}(\varrho(y')-\varrho(u))\,g(u)\,du .
```

So:

* (i) if $`\varrho`$ is nonincreasing on $`[y,y']`$, then $`X(y')\le X(y)`$, and the same with the signs reversed;
* (ii) if $`\varrho`$ is nonincreasing on $`(c,y]`$, then $`X(y)\le0`$, and the same with the signs reversed.

Let $`F/G`$ have alternating increments on $`m+1`$ pairs $`(u_j,v_j)`$. In each $`(u_j,v_j)`$ there is a point $`y_j`$ where $`X`$ has the sign of that increment, so $`X(y_0),\ldots,X(y_m)`$ alternate. Say $`X(y_0)\gt0`$. By (ii) $`\varrho`$ is not nonincreasing on $`(c,y_0]`$: it has a strictly increasing pair there. Then $`X(y_1)\lt0\lt X(y_0)`$, so by (i) $`\varrho`$ has a strictly decreasing pair in $`[y_0,y_1]`$; and so on. This gives $`m+1`$ ordered pairs with alternating increments, so $`T(\varrho)\ge m`$. QED

**Signed form.** The $`j`$-th pair for $`\varrho`$ has the same sign as the $`j`$-th pair for $`F/G`$. So an alternating chain for $`F/G`$ never has more rising (or falling) pairs than some alternating chain for $`f/g`$.

## 2. Theorem A: ratio of Laplace transforms

Write $`\mathcal LP(z)=\int e^{-zx}dP(x)`$.

> **Theorem A.** Let $`P`$ be a finite signed combination of point masses and $`Q`$ a nonnegative measure, both on $`[c,\infty)`$, with $`Q([c,y])\gt0`$ for every $`y\gt c`$ and $`\mathcal LQ(z)`$ finite for $`z\gt0`$. Then
> $`T(\mathcal LP/\mathcal LQ\text{ on }(0,\infty))\le T(P[c,y]/Q[c,y]\text{ on }y\gt c)`$.

*Proof.* Let $`f_0(y)=P[c,y]`$ and $`g_0(y)=Q[c,y]`$, and let $`f_N`$, $`g_N`$ be their $`N`$-fold integrals from $`c`$:

```math
f_N(y)=\frac1{N!}\int(y-x)_+^N\,dP(x),\qquad g_N(y)=\frac1{N!}\int(y-x)_+^N\,dQ(x).
```

All $`g_N\gt0`$ on $`y\gt c`$. Lemma 1, used $`N`$ times, gives $`T(f_N/g_N)\le T(f_0/g_0)`$. Put $`y=N/z`$:

```math
\frac{f_N}{g_N}=\frac{\int(1-xz/N)_+^N\,dP(x)}{\int(1-xz/N)_+^N\,dQ(x)},
```

defined for $`z\lt N/c`$ if $`c\gt0`$, and for all $`z\gt0`$ if $`c=0`$. As $`N\to\infty`$, $`0\le(1-xz/N)_+^N\le e^{-xz}`$, and it tends to $`e^{-xz}`$. By dominated convergence the ratio tends to $`\mathcal LP/\mathcal LQ`$ at each $`z\gt0`$. Use (b) and (c). QED

**Signed form.** By the signed form of Lemma 1, and because $`z=N/y`$ reverses the order, the number of falling pairs in an alternating chain for $`\mathcal LP/\mathcal LQ`$ is at most the largest number of rising pairs in one for $`P[c,y]/Q[c,y]`$.

## 3. Theorem B: common baseline

> **Theorem B.** Suppose $`1/\lambda(z)=\int e^{-zu}d\kappa(u)`$ with $`\kappa\ge0`$ and $`0`$ in the support of $`\kappa`$. Then $`T(\lambda E)\le2(n-1)`$, and the population rate $`\lambda(z)E(z)`$ has at most $`n-1`$ falling stretches, for all $`n`$, $`\theta_i`$, $`p_i`$.

*Proof.* $`\lambda E=\mathcal LP/\mathcal LQ`$ with $`P=\sum p_i\theta_i\delta_{\theta_i}`$ and $`Q=(\sum p_i\delta_{\theta_i})*\kappa`$, since $`\mathcal LQ=M/\lambda`$. Take $`c=\theta_1`$.

* $`P[c,y]=\sum_{\theta_i\le y}p_i\theta_i`$ is a step function. On $`y\gt c`$ it is constant except for the $`n-1`$ upward jumps at $`\theta_2,\ldots,\theta_n`$.
* $`Q[c,y]=\sum p_i\,\kappa[0,y-\theta_i]`$ is nondecreasing, and positive for $`y\gt c`$.

So the ratio is nonincreasing on each of the $`n`$ pieces between the jumps. A strictly increasing pair $`(u,v)`$ must have a jump in $`(u,v]`$. The pairs of a chain are ordered, so there are at most $`n-1`$ increasing pairs. By the signed form of Theorem A the rate has at most $`n-1`$ falling stretches. Decreasing and increasing pairs alternate, so there are at most $`2n-1`$ pairs, and $`T\le2n-2`$. QED

**Covered baselines.**

* Gompertz: $`1/z`$ is the transform of Lebesgue measure.
* $`\lambda=z^a`$ for every $`a\gt0`$: $`\kappa`$ has density $`u^{a-1}/\Gamma(a)`$. This is Weibull with common shape $`k\gt1`$.
* Gompertz started at age 0: $`\lambda=1+bz`$.
* Linear rate $`\alpha+\beta t`$: $`\lambda=(\alpha^2+2\beta z)^{1/2}`$.

For $`a\le0`$ (Weibull with $`k\le1`$; exponential for $`k=1`$) both $`z^a`$ and $`E`$ are nonincreasing, and $`E`$ is strictly decreasing for $`n\ge2`$, so there is no turn. An extra rate that is common to all groups and constant in time (a Makeham term) only adds a constant to the population rate. The count is unchanged.

### The bound is reached

> For every $`n`$ and every $`a\gt0`$ there are $`\theta_i`$, $`p_i`$ for which $`z^aE(z)`$ has exactly $`2(n-1)`$ turns.

*Proof.* Take $`p_i=1`$ and $`\theta`$-values $`L^i`$, $`i=0,\ldots,n-1`$, with $`L`$ large, and fix $`0\lt\eta\lt\min(1,1/a)`$. For $`j=1,\ldots,n-1`$ compare $`z=L^{-j}`$ and $`z'=L^{-j+\eta}`$.

* At $`z`$: $`M\le n`$, and the $`j`$-th term gives $`E\ge L^j/(en)`$. So $`z^aE(z)\ge L^{-ja+j}/(en)`$.
* At $`z'`$: $`M\ge e^{-z'}\ge1/e`$. The terms $`i\lt j`$ give $`\sum_{i\lt j}L^i\le2L^{j-1}`$. The terms $`i\ge j`$ give at most $`\sum_{i\ge j}L^i\exp(-L^{i-j+\eta})=L^j\,o(L^{-1})`$. So $`z'^aE(z')\le3e\,L^{-ja+a\eta+j-1}`$.

The second value is smaller than the first by a factor of order $`L^{a\eta-1}\to0`$. Since $`L^{-(n-1)}\lt L^{-(n-1)+\eta}\lt L^{-(n-2)}\lt\cdots`$, there are $`n-1`$ disjoint falling pairs. Between consecutive ones the function must rise. Indeed, the value at $`L^{-j+\eta}`$ has exponent at most $`j(1-a)+a\eta-1`$, and the next peak is at least $`L^{(j-1)(1-a)}/(en)`$. The exponents differ by

```math
(j-1)(1-a)-j(1-a)-a\eta+1=a(1-\eta)\gt0 .
```

The function starts from 0 (as $`z\to0`$) and tends to infinity. So $`T\ge2(n-1)`$. QED

### General frailty laws

Let $`p`$ be a probability measure on $`[0,\infty)`$ with distribution function $`F`$, not a point mass at 0. The proof of Theorem A also works for $`dP=\theta\,dp(\theta)`$, a nonnegative measure with finite transform. For Gompertz it gives

```math
T(\text{rate})\le T\Big(\frac{yF(y)}{J(y)}\text{ on }y\gt c\Big),\qquad J(y)=\int_0^yF,\quad c=\inf\mathrm{supp}\,p .
```

In particular **the Gompertz rate never falls if $`J(y)`$ is log-concave as a function of $`\log y`$ on $`y\gt c`$**. Indeed $`yF/J`$ is $`d\ln J/d\ln y`$, so it is nonincreasing; then $`T=0`$, and the rate starts from 0. This condition is sufficient, not necessary. No law with an atom above $`c`$ satisfies it, nor any law with an atom at 0 except the point mass there.

## 4. When is there no turn?

The rate $`z^aE`$ falls exactly where $`z\,\mathrm{Var}/E\gt a`$. (That a mixed rate falls when variance beats slope is standard; see M. S. Finkelstein, 2009.) The results of this section are easy consequences.

### 4.1 Two groups

Let $`\rho=\theta_2/\theta_1`$ and use units with $`\theta_2-\theta_1=1`$. Write $`\theta=\theta_1=1/(\rho-1)`$, and let $`Y=(p_1/p_2)e^z`$ be the ratio of living members, group 1 to group 2. Then

```math
\frac{\mathrm{Var}}E=\frac{Y}{(1+Y)(\theta(1+Y)+1)} .
```

With $`z=\ln(p_2/p_1)+\ln Y`$, the rate falls exactly when

```math
\ln\frac{p_2}{p_1}\gt\Psi(Y):=a\Big[\frac{\theta+1}Y+2\theta+1+\theta Y\Big]-\ln Y .
```

$`\Psi`$ is strictly convex in $`\ln Y`$. Its minimum is at the positive root $`Y^\ast`$ of $`a\theta Y^2-Y-a(\theta+1)=0`$. (Points with $`z\le0`$ do no harm: there $`\ln(p_2/p_1)\le-\ln Y\lt\Psi(Y)`$ automatically.) Hence:

> **There is no falling stretch exactly when** $`\ln(p_2/p_1)\le\Psi(Y^\ast)`$, where $`Y^\ast=\dfrac{1+\sqrt{1+4a^2\theta(\theta+1)}}{2a\theta}`$.

For $`a=1`$ the square root is $`2\theta+1`$, so $`Y^\ast=(\theta+1)/\theta=\rho`$ and $`\Psi(Y^\ast)=4\theta+2-\ln\rho`$:

> **Gompertz: there is no falling stretch exactly when** $`\dfrac{p_2\theta_2}{p_1\theta_1}\le\exp\Big(\dfrac{2(\rho+1)}{\rho-1}\Big)`$.

Here $`p_1,p_2`$ are the shares at $`z=0`$, and the statement is about all $`z\gt0`$.

**Start at $`z_0`$.** For a start at $`z_0`$ with shares $`\pi_1,\pi_2`$, put $`Y_0=\pi_1/\pi_2`$ (units $`\theta_2-\theta_1=1`$). There is no falling stretch after the start exactly when $`\ln(\pi_2/\pi_1)+z_0\le\Psi(\max(Y^\ast,Y_0))`$. For Gompertz from age 0 on, $`z_0=(\text{difference of the two rates at age 0})/b`$ in these units.

The right side of the criterion is finite for every $`\rho\gt1`$. So **no ratio $`\rho\gt1`$ rules out a falling stretch for all shares**. For $`n`$ groups the same holds by giving the other groups tiny shares (a strict fall survives small changes).

The Weibull case $`a=1-1/k`$ may be covered by the classification of R. Jiang and D. N. P. Murthy (1998), of which we read only the abstract.

### 4.2 What the ratio alone gives

Gompertz, any $`n`$, any shares. Let $`\rho=\theta_n/\theta_1`$ and $`\theta_1=1`$. Since $`(\theta-1)(\rho-\theta)\ge0`$, we have $`\mathrm{Var}\le(E-1)(\rho-E)`$. A fall at $`z`$ needs $`z\,\mathrm{Var}\gt E`$, so

```math
z\gt\frac{E}{(E-1)(\rho-E)}\ge\frac1{(\sqrt\rho-1)^2},\qquad r=zE\gt\frac{E^2}{(E-1)(\rho-E)}\ge\frac{4\rho}{(\rho-1)^2}
```

(minima at $`E=\sqrt\rho`$ and $`E=2\rho/(\rho+1)`$). In general units:

> There is no fall while $`z\le\dfrac1{(\sqrt{\theta_n}-\sqrt{\theta_1})^2}`$, and no fall while the population rate is at most $`\dfrac{4b\rho}{(\rho-1)^2}`$.

Both constants are best possible for every $`n\ge2`$. With two groups, any $`z`$ slightly above the bound and any $`E`$ can be arranged by the choice of shares; further groups get tiny shares.

### 4.3 A sufficient condition on shares

> Gompertz, any $`n`$. Let $`k=\rho/(\rho-1)`$ with $`\rho=\theta_n/\theta_1`$. If $`\sum_{i\ge2}p_i\theta_i\le p_1\theta_1\,k\,e^{1+k}`$, there is no fall.

This is not sharp for $`n=2`$: there 4.1 is larger by the factor $`e^{3\theta}/(1+\theta)`$ with $`\theta=1/(\rho-1)`$. Sharpness for $`n\ge3`$ was not studied.

*Proof.* Let $`\theta_1=1`$. At a fall at $`z`$ let $`\nu_i`$ be proportional to $`p_i\theta_ie^{-\theta_iz}`$, with $`\sum\nu_i=1`$. Put $`A=\nu_1`$ and $`B=1-A`$; let $`m`$ be the $`\nu`$-mean of $`\theta`$ over $`i\ge2`$, and $`x=B(m-1)\lt\rho-1`$.

Then $`E_\nu[\theta]=E+\mathrm{Var}/E=1+x`$ and $`E=1/E_\nu[1/\theta]`$. By convexity $`1/\theta\le1-(\theta-1)/\rho`$ on $`[1,\rho]`$, so $`E_\nu[1/\theta]\le1-x/\rho`$ and

```math
\frac{\mathrm{Var}}E\le1+x-\frac\rho{\rho-x}=\frac{x(\rho-1-x)}{\rho-x} .
```

A fall gives $`z\gt(\rho-x)/(x(\rho-1-x))`$. By Jensen's inequality

```math
\frac{\sum_{i\ge2}p_i\theta_i}{p_1\theta_1}=\sum_{i\ge2}\frac{\nu_i}{\nu_1}e^{(\theta_i-1)z}\ge\frac BA\,e^{(m-1)z},\qquad(m-1)z=\frac{xz}B\gt\frac{\rho-x}{B(\rho-1-x)}\ge\frac kB .
```

$`\ln(B/(1-B))+k/B`$ is least at $`B=k/(1+k)`$, with value $`\ln k+1+k`$. QED

## 5. Different paces

Rates $`h_i=a_ie^{b_it}`$ with $`a_i\gt0`$, $`b_i\gt0`$, all $`b_i`$ distinct. The weighted survival of group $`i`$ is $`p_i\exp(-h_i/b_i)`$ with $`p_i\gt0`$. The $`p_i`$ are weights at $`t=-\infty`$; for a start at $`t=0`$ with shares $`\pi_i`$, $`p_i=\pi_ie^{a_i/b_i}`$. Let $`\mu`$ be the population rate.

> **Theorem C.** Two groups with $`0\lt b_1\lt b_2`$: $`\mu`$ has at most 4 turns, that is at most 2 falling stretches, and 4 occur. (Equal paces: Theorem B, at most 2 turns.)

Let $`S_i`$ be the weighted survivals, $`y=S_2/S_1`$, $`\ell=\ln y`$ and $`d=h_1-h_2`$. Then $`\ell'=d`$ and

```math
\mu'=\frac{S_1S_2}{(S_1+S_2)^2}\Big[b_1h_1\Big(1+\frac1y\Big)+b_2h_2(1+y)-d^2\Big].
```

So $`\mu`$ falls exactly where $`d\ne0`$ and $`\Phi\lt1`$, where

```math
\Phi=T_1(1+e^{-\ell})+T_2(1+e^\ell),\qquad T_i=\frac{b_ih_i}{d^2} .
```

$`d`$ has a single zero $`t_0`$: $`h_1\gt h_2`$ before it and $`h_1\lt h_2`$ after it. On each side $`\ell`$ is a strictly monotone function of $`t`$; use $`\ell`$ as the variable. It is enough to show that **$`\{\Phi\lt1\}`$ is an interval on each side**.

Derivatives in $`\ell`$ (primes are $`d/dt`$; the formulas hold on both sides, because $`\ell'=d`$ there too):

```math
e_i:=\frac{d\ln T_i}{d\ell}=\frac{b_id-2d'}{d^2},\qquad d^4\,\frac{de_i}{d\ell}=E_i:=4d'^2-2dd''-b_idd' .
```

Also $`d'^2-dd''=(b_2-b_1)^2h_1h_2`$, so $`E_i=2d'^2+2(b_2-b_1)^2h_1h_2-b_idd'`$. If $`E_1,E_2\ge0`$, all four terms of $`\Phi`$ are log-convex in $`\ell`$. Then $`\Phi`$ is convex and $`\{\Phi\lt1\}`$ is an interval.

### 5.1 After the crossing

Put $`D=-d=h_2-h_1\gt0`$; $`E_i`$ is unchanged by $`d\to-d`$. Since $`D'-b_2D=(b_2-b_1)h_1\gt0`$, we have $`D'\gt b_iD\gt0`$ and $`2D'^2-b_iDD'\gt0`$. So $`E_1,E_2\gt0`$. Done, for all paces.

### 5.2 Before the crossing: notation

Use units with $`b_1=1`$. Let $`m=b_2\gt1`$, $`H=h_1`$, $`R=h_2/h_1\in(0,1)`$, $`q=1-R`$, $`p=1-mR`$, $`v=mR`$. (These $`p`$, $`q`$ are not weights.) Then $`d=Hq`$ and $`d'=Hp`$. Divide by $`H^2`$:

```math
E_1=2p^2+2(m-1)^2R-pq=q^2-3(m-1)qR+2(m-1)^2R^2+2(m-1)^2R .
```

As a quadratic in $`q`$ its discriminant is $`(m-1)^2R(R-8)\lt0`$, so $`E_1\gt0`$ for every $`m`$. And

```math
E_2=2p^2+2(m-1)^2R-mpq=q^2-(m-1)q(1+2R)+(m-1)^2R(3+R) .
```

### 5.3 Before the crossing, $`1\lt m\le2`$

As a quadratic in $`s=m-1`$, $`E_2`$ has discriminant $`q^2(1-8R)`$. For $`R\gt1/8`$ it is therefore positive. For $`R\le1/8`$ its vertex $`q(1+2R)/(2R(3+R))`$ is decreasing in $`R`$ (its log-derivative is less than $`-8+1`$) and equals $`1.4`$ at $`R=1/8`$, so it exceeds 1. Hence $`E_2`$ is decreasing on $`s\in(0,1]`$, with value $`4R^2\gt0`$ at $`s=1`$. So $`E_2\gt0`$, and $`\{\Phi\lt1\}`$ is an interval.

### 5.4 Before the crossing, $`m\ge2`$

Here $`E_2`$ can be negative, so a different argument is needed.

**(a) An interval $`J`$ that contains $`\{\Phi\lt1\}`$.** $`\Phi\lt1`$ implies

```math
d^2\gt h_1+mh_2+\frac{h_1}y+mh_2y\ge(\sqrt{h_1}+\sqrt{mh_2})^2 .
```

Let $`J`$ be the set before $`t_0`$ where $`d\ge\sqrt{h_1}+\sqrt{mh_2}`$. With $`x=e^{t/2}`$, after division by $`x`$, the condition is

```math
a_1x-a_2x^{2m-1}-\sqrt{a_1}-\sqrt{ma_2}\,x^{m-1}\ge0 .
```

The left side is concave in $`x`$ because $`m-1\ge1`$. So $`J`$ is an interval, and it contains $`\{\Phi\lt1\}`$. On $`J`$ we have $`Hq^2\ge(1+\sqrt v)^2`$.

**(b) $`\Phi`$ is convex in $`\ell`$ on $`J`$.** Each term $`f=e^{\ln f}`$ has $`f_{\ell\ell}=f\,((\ln f)_\ell^2+(\ln f)_{\ell\ell})`$. This gives

```math
\Phi_{\ell\ell}=\frac{H^3}{d^6}\Big(A_1+\frac{B_1}y+vA_2+v\,y\,B_2\Big),
```

where

```math
\begin{aligned}
A_1&=(q-2p)^2+E_1, & B_1&=(Hq^2-(q-2p))^2+E_1,\\
A_2&=(mq-2p)^2+E_2, & B_2&=(Hq^2+mq-2p)^2+E_2 .
\end{aligned}
```

* $`B_1\gt0`$, since $`E_1\gt0`$.
* $`B_2\gt0`$. If $`p\le0`$, then $`E_2\ge0`$, and $`Hq^2+mq-2p\gt0`$. If $`0\lt p\le1`$, that is $`0\le v\lt1`$: $`mq-2p=m-2+v`$, so $`Hq^2+mq-2p\ge1+v+m-2+v=m-1+2v`$, and $`E_2\ge2(1-v)^2-m(1-v)`$. So

  ```math
  B_2\ge(m-1)^2+4(m-1)v+2(1-v)^2-m(1-v) .
  ```

  The derivative of the right side in $`m`$ is $`2(m-1)+4v-(1-v)\ge1`$, and at $`m=2`$ the value is $`1+2v+2v^2\gt0`$.
* $`A_1+vA_2\ge0`$. We have $`A_1=(q-2p)(q-3p)+2(m-1)^2R`$ and $`A_2=(mq-2p)(mq-3p)+2(m-1)^2R`$. If $`p\le0`$, both are $`\ge0`$. If $`p\gt0`$: $`A_2\ge-p^2/4`$, and $`2(m-1)^2R=2(m-1)^2v/m\ge v`$.
  * If $`q`$ is outside $`(2p,3p)`$: $`A_1\ge v\ge vp^2/4`$.
  * If $`q`$ is in $`(2p,3p)`$: $`p\lt1/2`$ and $`v=1-p\gt1/2`$, so $`A_1\ge v-p^2/4\gt vp^2/4`$, as $`p^2(1+v)/4\lt1/8`$.

So $`\{\Phi\lt1\}`$ is an interval.

**End of the proof of the upper bound.** Together with 5.1 there is at most one falling stretch on each side of $`t_0`$, two in all. $`\mu`$ rises near $`t=-\infty`$ ($`\Phi\to\infty`$ there, since $`T_1\sim b_1/h_1`$), at $`t_0`$ ($`\mu'\gt0`$), and near $`+\infty`$ ($`\Phi\to\infty`$, since $`y\to0`$ like $`\exp(-(1+o(1))h_2/b_2)`$). So there are at most 4 turns. QED

### 5.5 Four turns occur, and $`n`$ groups can have $`4(n-1)`$

> For any $`0\lt b_1\lt\cdots\lt b_n`$ there are $`a_i`$, $`p_i`$ for which $`\mu`$ has at least $`2(n-1)`$ falling stretches and at least $`4(n-1)`$ turns.

*Proof.* Let $`\ell_i(t)=\beta_i-h_i(t)/b_i`$ with $`h_i=a_ie^{b_it}`$. For $`i\lt j`$ the derivative $`(\ell_j-\ell_i)'=h_i-h_j`$ is positive before and negative after a single time.

Take $`a_i=1`$, so $`h_i(0)=1`$ for all $`i`$. Let $`\beta_1=1/b_1`$, and choose $`\beta_j`$ in turn so that $`\ell_j(0)=\ell_{j-1}(0)+\varepsilon_j`$. The difference $`\ell_j-\ell_{j-1}`$ has its maximum $`\varepsilon_j`$ at $`t=0`$. So for $`\varepsilon_j`$ small enough it is positive only on a short interval round 0, inside the open interval where $`\ell_{j-1}`$ is the strict maximum of $`\ell_1,\ldots,\ell_{j-1}`$.

The upper envelope then runs through $`1,2,\ldots,n,\ldots,2,1`$. That is $`2(n-1)`$ switches, none at $`t=0`$. At a switch from $`i`$ to $`j`$, $`\ell_j-\ell_i`$ crosses zero upwards at a time other than 0, so $`h_i\gt h_j`$ there.

Now take log weighted survivals $`K\ell_i`$, that is rates $`Kh_i`$. As $`K\to\infty`$, $`\mu/K\to h_i`$ uniformly on compact parts of each open piece. So $`\mu`$ falls across each switch, and it rises along each piece, since $`h_i`$ is increasing. That is $`2(n-1)`$ falls separated by rises, with rises at both ends: at least $`4(n-1)`$ turns. QED

**An example with two groups.** Weights $`1:0.0013`$, $`a=(0.0033,\,0.000134)`$, $`b=(1,\,1.25)`$. Interval arithmetic gives (decimals cut off)

```math
\begin{aligned}
&\mu(5)\lt0.49,\quad\mu(7.7224)=5.8588..,\quad\mu(8.2019)=4.5139..,\\
&\mu(13.6923)=3626.3..,\quad\mu(13.7060)=2961.6..,\quad\mu(14)=3968.5..
\end{aligned}
```

So there are exactly 4 turns, by Theorem C. The [README](README.md) has an example that starts at $`t=0`$.

**Open:** the maximum for $`n\ge3`$ groups with different paces ([CONJECTURES.md](CONJECTURES.md)).
