# Proofs

**Status.** AI-generated. One AI referee read every step and found no error ([report](audit-opus/AUDIT.md)). The referee asked for changes of wording and one wrong constant in a remark; they are applied, and the referee has not read the changed text. No human has read it, and nothing is in Lean. This is mathematics about a published model. It is not advice about treatment.

The source is Meaney, Kohandel and Novruzi, [J. Math. Biol. 85, 51 (2022)](https://doi.org/10.1007/s00285-022-01819-y). The model, the notation and some facts are taken from the proofs on our earlier page, [two-window-treatment-split](../two-window-treatment-split/proof.md), called *the earlier page* below. We use from it:

* facts [1.1 to 1.5](../two-window-treatment-split/proof.md#1-general-facts): bounds, smooth dependence, order, sign of the derivatives, and the cutoff. In short, 1.5 says: if all derivatives of $`e`$ are negative and some feasible schedule beats every on/off schedule, then every minimizer is in case (ii) of Theorem 2.7 of the source, a tie between two derivatives. If there is a strict gap instead, the minimizer is on/off;
* the remark on nearby coefficients in [2.5](../two-window-treatment-split/proof.md#2-proof-of-theorem-1), and the path formula in [3.1](../two-window-treatment-split/proof.md#3-proof-of-theorem-2);
* [Proposition B](../two-window-treatment-split/proof.md#71-proposition-b-a-condition-for-the-second-clause): if $`r_1,r_2\le\gamma_1+\gamma_2`$ and the start satisfies $`n_1(0)+n_2(0)\le K`$ and $`n_i(0)\le\gamma_jK/r_i`$, then every derivative of $`e`$ is negative.

The model is written out in the [README](README.md#exact-statements). The window $`h`$ is $`[h-1,h-1+\ell]`$, and $`t_e=N-1+\ell`$ is the end of the last window.

Write $`L_i(D)=\alpha_iD+\beta_iD^2`$ and $`\varphi_w(x)=w\,e^{-L_1(x)}+(1-w)\,e^{-L_2(x)}`$. A schedule is *on/off* if $`m`$ amounts equal $`D_{\max}`$ and the others are 0. *Feasible* means $`0\le D_h\le D_{\max}`$ and $`\sum D_h\le mD_{\max}`$.

| | Statement |
|---|---|
| Theorem 1 | sharp criterion for on/off optimality, uniform over exchange rates, without growth, in the limit of short windows |
| Corollary 1 | equal $`\beta`$: the explicit threshold on $`\beta`$ against $`\lvert\alpha_1-\alpha_2\rvert`$ |
| Corollaries 2 and 3 | simple bounds for unequal $`\beta`$; slow growth |
| Theorem 2 | for every $`N>m\ge1`$ there are coefficients for which no minimizer is on/off, ratio 3 allowed, weights (1,1) |
| Theorem 3 | equal ratios, $`T>t_e`$, every $`N`$ and $`m`$: there are coefficients for which the minimizer is unique, interior and critical. Weights (1,0) or (0,1), and nearby |
| Section 4 | certified examples with ratio 3 for both types, $`N=2`$ |

The variable $`w`$ can be eliminated from the criterion. That form was found by the referee and has its own file and status: [one-variable-form.md](one-variable-form.md).

## 1. The sharp criterion

**The short-window model without growth.** Take $`r_1=r_2=0`$ and let $`\ell\to0`$. A window multiplies the state by $`\mathrm{diag}(e^{-L_1(D)},e^{-L_2(D)})`$. Between windows the state moves by $`e^{tQ}`$ with

```math
Q=\begin{pmatrix}-\gamma_1&\gamma_2\\ \gamma_1&-\gamma_2\end{pmatrix}.
```

The gaps may have any positive lengths. The time after the last window may be 0. Here $`\gamma_i>0`$, $`n_i(0)>0`$, $`\alpha_i>0`$, $`\beta_i\ge0`$, and $`p\ne0`$ has nonnegative components.

**Condition (C).** $`\displaystyle \varphi_w(x)\ \ge\ \varphi_w(D_{\max})^{x/D_{\max}}\qquad\text{for all }w\in[0,1],\ x\in[0,D_{\max}].`$

In words: $`\ln\varphi_w`$ is nowhere below its chord over $`[0,D_{\max}]`$.

**Theorem 1.** For given $`\alpha,\beta,D_{\max}`$ these are equivalent.

1. Condition (C) holds.
2. In the short-window model without growth, for all $`N>m\ge1`$, all exchange rates, gaps, starts and weights, some on/off schedule is optimal (which one may depend on these data).
3. The same as 2, but only for the steady-state start, weights (1,1) and unit gaps.

If (C) fails, there are $`N`$, $`m`$, $`\gamma`$ such that no minimizer is on/off. This persists for all small $`\ell>0`$ and small $`r_1,r_2>0`$ in the full model, with the start and weights of 3 and any fixed $`T>N-1`$.

### 1.1 (C) implies 2

**Path sum.** Let $`M^{(h)}=e^{t_hQ}`$ be the gap maps. Expanding the matrix product,

```math
e(D)=\sum_{\sigma\in\{1,2\}^N} c_\sigma\exp\Big(-\sum_hL_{\sigma_h}(D_h)\Big),\qquad
c_\sigma=\tilde p_{\sigma_N}\Big(\prod_{h<N}M^{(h)}_{\sigma_{h+1}\sigma_h}\Big)n_{\sigma_1}(0),
```

with $`\tilde p`$ the weights carried back to the last window. We may assume $`\tilde p_1,\tilde p_2>0`$. The other case follows by a limit, since 2 is a weak inequality between continuous functions of $`p`$, over finitely many on/off schedules. All entries of $`M^{(h)}`$ are positive and $`\det M^{(h)}=e^{-(\gamma_1+\gamma_2)t_h}>0`$.

**Positive correlation.** For $`y\in[0,1]^N`$ let $`\mu_y`$ be the probability measure on $`\sigma`$ proportional to $`c_\sigma\exp(-\sum_hy_hL_{\sigma_h}(D_{\max}))`$. Its log weight is a sum of one-site terms and nearest-neighbour terms, and each neighbour term is supermodular because $`\det M^{(h)}>0`$. By the FKG inequality the indicators $`\mathbf 1\{\sigma_h=1\}`$ are nonnegatively correlated under every $`\mu_y`$. Put $`\Delta=L_1(D_{\max})-L_2(D_{\max})`$. Then for $`h\ne k`$

```math
\frac{\partial^2}{\partial y_h\partial y_k}\ln\sum_\sigma c_\sigma e^{-\sum y_hL_{\sigma_h}(D_{\max})}=\Delta^2\,\mathrm{Cov}_{\mu_y}\big(\mathbf 1\{\sigma_h=1\},\mathbf 1\{\sigma_k=1\}\big)\ge0 .
```

Let $`f=\ln e`$. At $`y\in\{0,1\}^N`$ the logarithm above is $`f(D_{\max}y)`$. Integrating over $`y_h,y_k\in[0,1]`$ shows that all mixed second differences of $`f`$ on the cube $`\{0,D_{\max}\}^N`$ are nonnegative.

**Multilinear extension.** For $`D\in[0,D_{\max}]^N`$ let $`V_h`$ be independent with values in $`\{0,D_{\max}\}`$ and mean $`D_h`$, and let $`F(D)=\mathbb E f(V)`$. Then $`F`$ is affine in each coordinate, equals $`f`$ on the cube, and $`\partial_h\partial_kF\ge0`$ for $`h\ne k`$ by the last paragraph.

**Step 1: $`f\ge F`$.** Fix all coordinates but one. In that coordinate $`e=Ae^{-L_1(x)}+Be^{-L_2(x)}`$ with $`A,B>0`$, so $`f=\text{const}+\ln\varphi_w(x)`$ with $`w=A/(A+B)`$. Since $`\varphi_w(0)=1`$, (C) says

```math
f(\ldots,x,\ldots)\ge\Big(1-\frac x{D_{\max}}\Big)f(\ldots,0,\ldots)+\frac x{D_{\max}}f(\ldots,D_{\max},\ldots).
```

Apply this to the coordinates one after the other. The result is $`f(D)\ge\mathbb Ef(V)=F(D)`$.

**Step 2: rounding.** Let $`\sum D_h=mD_{\max}`$. If $`D`$ is not on/off, at least two coordinates lie strictly between 0 and $`D_{\max}`$, because the total is a multiple of $`D_{\max}`$. Call them $`h,k`$. Along $`D+t(e_h-e_k)`$ the second derivative of $`F`$ is $`-2\partial_h\partial_kF\le0`$. So $`F`$ is concave there and does not increase in at least one direction, until a coordinate reaches 0 or $`D_{\max}`$. The number of fractional coordinates drops. After at most $`N`$ rounds we reach an on/off $`v`$ with $`f(v)=F(v)\le F(D)\le f(D)`$.

**Step 3: unused total.** At $`r=0`$, $`e`$ does not increase when an amount is raised. A feasible schedule can be raised to total $`mD_{\max}`$, since $`m<N`$. So step 2 covers all feasible schedules. $`\square`$

The rounding step is the known technique of pipage rounding for multilinear extensions.

### 1.2 If (C) fails

Clearly 2 implies 3. Let (C) fail at some $`(w,x)`$. Both sides are continuous and agree at $`x=0`$ and $`x=D_{\max}`$, so we may take $`0<w<1`$ and $`x=D_{\max}m/N`$ with whole numbers $`0<m<N`$. Take $`\gamma=G(1-w,\,w)`$ and the steady state $`n(0)=(w,1-w)`$. As $`G\to\infty`$ the matrices $`e^{tQ}`$, $`t>0`$, tend to the projection onto $`(w,1-w)`$ along vectors with sum 0, so with weights (1,1)

```math
e(D)\to\prod_h\varphi_w(D_h).
```

In the limit the equal schedule $`D_h=x`$ has value $`\varphi_w(x)^N<\varphi_w(D_{\max})^{m}`$, and every on/off schedule has the value on the right. These are finitely many strict inequalities. They persist for large finite $`G`$, and then for small $`\ell,r_1,r_2>0`$. On/off schedules with fewer than $`m`$ full amounts are not better, by monotonicity, and [Proposition B](../two-window-treatment-split/proof.md#71-proposition-b-a-condition-for-the-second-clause) applies in the full model because $`r_i\le\gamma_1+\gamma_2`$. So no minimizer is on/off, and by [1.5](../two-window-treatment-split/proof.md#1-general-facts) every minimizer of the full model is in case (ii) of the source's Theorem 2.7. This proves Theorem 1. $`\square`$

**Remark (complete mixing).** In the limit $`G\to\infty`$ with fixed $`w`$ the objective is $`\prod_h\varphi_w(D_h)`$. The same proof gives: some on/off schedule is optimal for all $`N,m`$ if and only if (C) holds for this one $`w`$.

**Remark (one fixed exchange rate; due to an AI referee).** Let $`\beta_1=\beta_2=\beta<\beta^*`$ (Corollary 1), $`\alpha_1>\alpha_2`$, $`D=D_{\max}`$ and $`w_0=1/(1+e^{-(\alpha_1-\alpha_2)D/2})`$, so that $`\varphi_{w_0}(D/2)^2<\varphi_{w_0}(D)`$. Fix any $`\gamma`$ whose steady state $`\pi=(\gamma_2,\gamma_1)/(\gamma_1+\gamma_2)`$ has $`\pi_1\le w_0`$, for example any $`\gamma_1=\gamma_2`$. Then for $`m=1`$, unit gaps and every large $`N`$ there are a start and weights for which no minimizer is on/off. *Proof.* Take $`n(0)=(w_0,1-w_0)`$, $`p=(w_0/\pi_1,(1-w_0)/\pi_2)`$ and no time after the last window. Put $`\kappa=e^{-(\gamma_1+\gamma_2)}`$ and $`a=(w_0-\pi_1)/\pi_1\ge0`$. Without treatment the state at window $`h`$ is $`\pi+\kappa^{h-1}(n(0)-\pi)`$, and the weights carried back to it are $`1+\kappa^{N-h}(p_i-1)`$, because $`\pi\cdot p=1`$. So type 1 at window $`h`$ contributes $`\pi_1(1+a\kappa^{h-1})(1+a\kappa^{N-h})\le w_0(1+a\kappa^{N-1})`$ to the untreated value, by convexity in $`h`$, and that value tends to 1. As $`e^{-L_1(D)}<e^{-L_2(D)}`$, every schedule with one full amount has a value of at least $`\varphi_{w_0}(D)-o(1)`$, uniformly in $`h`$. The schedule with $`D/2`$ in the first and in the last window has a value tending to $`\varphi_{w_0}(D/2)^2`$. $`\square`$

### 1.3 Explicit forms

**Corollary 1 (equal $`\beta`$).** Let $`\beta_1=\beta_2=\beta`$ and $`\delta=\lvert\alpha_1-\alpha_2\rvert`$.

(a) Condition (C) is equivalent to

```math
\boxed{\ \beta\ \ge\ \beta^*:=\frac{4}{D_{\max}^2}\,\ln\cosh\frac{\delta D_{\max}}4\ }
```

(b) If $`\beta<\beta^*`$, then for **every** pair $`N>m\ge1`$ there are exchange rates for which no minimizer is on/off, with steady-state start and weights (1,1). This holds in the short-window model without growth and in the full model for small $`\ell,r_1,r_2>0`$.

(c) If $`\beta\ge\beta^*`$ and $`r=0`$, some on/off schedule is optimal for **every** window length $`\ell\in(0,1)`$, all $`N>m\ge1`$, $`\gamma`$, $`n(0)`$, $`p`$ and $`T\ge t_e`$.

(d) $`\beta^*<\delta^2/8`$ for $`\delta>0`$, and $`\beta^*\to\delta^2/8`$ as $`D_{\max}\to0`$. So (C) holds for all caps if and only if $`\delta^2\le8\beta`$.

*Proof.* Write $`D=D_{\max}`$ and $`g(x)=\ln(we^{-\alpha_1x}+(1-w)e^{-\alpha_2x})`$, so $`\ln\varphi_w=g-\beta x^2`$. The quadratic term lies above its chord by $`\beta x(D-x)`$. The convex function $`g`$ lies below its chord by $`\int_0^Dk(s)\,g''(s)\,ds`$, where $`k(s)=s(D-x)/D`$ for $`s\le x`$ and $`x(D-s)/D`$ for $`s\ge x`$. So (C) says that for all $`w,x`$

```math
\beta\ \ge\ \int_0^D\frac{k(s)}{x(D-x)}\,g''(s)\,ds .
```

The factor $`k/(x(D-x))`$ is a triangle with base $`[0,D]`$, height $`1/D`$ and peak at $`x`$. For $`0<w<1`$, $`g''`$ is the variance of a two-point law, $`g''(s)=\frac{\delta^2}4\mathrm{sech}^2\big(\frac\delta2(s-s_0)\big)`$, and $`s_0`$ takes every real value as $`w`$ varies. For $`w\in\{0,1\}`$ it is 0. All triangles with this base and height have the same symmetric decreasing rearrangement, the isosceles one. By the Riesz (Hardy–Littlewood) rearrangement inequality the integral is largest when both functions are centred at the same point, that is for $`x=s_0=D/2`$. There the defect is $`\ln\cosh(\delta D/4)`$ and $`x(D-x)=D^2/4`$. This proves (a).

(b) For $`s_0=D/2`$ and $`x=D/2`$ we get $`\varphi_w(D/2)^2<\varphi_w(D)`$. In the limit of 1.2 the schedule with $`m-1`$ amounts $`D`$, two amounts $`D/2`$ and $`N-m-1`$ zeros beats all on/off schedules. The rest is as in 1.2.

(c) At $`r=0`$ the path formula, proved in [3.1 of the earlier page](../two-window-treatment-split/proof.md#3-proof-of-theorem-2) for one set of coefficients and by the same argument in general, gives $`e(D)=e^{-\beta\sum D_h^2}\int e^{-\sum_hD_hA_h}d\mu`$, where $`A_h`$ is the average of $`\alpha`$ along the path over window $`h`$. The quadratic part of the loss is $`\beta D_h^2`$ for both types, so switching inside a window does not change it. The measure $`\mu`$, tilted by $`e^{-\sum y_hA_h}`$ with $`y\ge0`$, is a limit of nearest-neighbour measures as in 1.1 on fine time grids. The $`A_h`$ are all increasing or all decreasing functions of the path, so $`\mathrm{Cov}(A_h,A_k)\ge0`$. Hence $`f`$ has nonnegative mixed differences on the cube, and steps 2 and 3 apply. In step 1, in one coordinate, $`f=\text{const}-\beta x^2+\ln\mathbb E'e^{-xA}`$ for some law of $`A`$ on the interval between $`\alpha_1`$ and $`\alpha_2`$. Let $`\theta=x/D`$ and $`Y=e^{-DA}`$. For fixed $`\mathbb E'Y`$, the mean $`\mathbb E'Y^\theta`$ of a concave function of $`Y`$ is smallest for the law on the two endpoints with that mean. So $`f`$ is above its chord whenever this holds for two-point laws on $`\{\alpha_1,\alpha_2\}`$, which is (C).

(d) $`\ln\cosh z<z^2/2`$ for $`z\ne0`$, with ratio tending to 1 as $`z\to0`$. $`\square`$

The constant 8 is the one in Hoeffding's lemma: the variance of a variable with range $`\delta`$ is at most $`\delta^2/4`$.

**Corollary 2 (general $`\beta`$).** Put $`\Lambda=\sqrt2\,(\sqrt{\beta_1}+\sqrt{\beta_2})`$.

(a) If $`\lvert\alpha_1-\alpha_2+2(\beta_1-\beta_2)x\rvert\le\Lambda`$ at $`x=0`$ and at $`x=D_{\max}`$, then (C) holds.

(b) If $`\lvert\alpha_1-\alpha_2\rvert>\Lambda`$, then (C) fails for all small enough $`D_{\max}`$, and for every $`N>m\ge1`$ there are exchange rates for which no minimizer is on/off, as in Corollary 1(b).

(c) For equal ratios $`\alpha_i/\beta_i=\rho`$, $`\lvert\alpha_1-\alpha_2\rvert\le\Lambda`$ reads $`\lvert\sqrt{\alpha_1}-\sqrt{\alpha_2}\rvert\le\sqrt{2/\rho}`$. The condition in (a) reads $`\lvert\sqrt{\alpha_1}-\sqrt{\alpha_2}\rvert\,(1+2D_{\max}/\rho)\le\sqrt{2/\rho}`$. For $`\rho=D_{\max}=3`$ it is $`\lvert\sqrt{\alpha_1}-\sqrt{\alpha_2}\rvert\le\sqrt6/9=0.272\ldots`$

*Proof.* With $`\pi=we^{-L_1}/\varphi_w`$ and $`\Delta(x)=L_1'-L_2'=\alpha_1-\alpha_2+2(\beta_1-\beta_2)x`$,

```math
(\ln\varphi_w)''=\pi(1-\pi)\Delta^2-2\big(\pi\beta_1+(1-\pi)\beta_2\big).
```

At given $`x`$, $`\pi`$ takes every value in $`(0,1)`$ as $`w`$ varies. This is $`\le0`$ for all $`\pi`$ if and only if $`\Delta^2\le2\min_\pi\big(\frac{\beta_1}{1-\pi}+\frac{\beta_2}\pi\big)=2(\sqrt{\beta_1}+\sqrt{\beta_2})^2`$. Since $`\Delta`$ is affine in $`x`$, $`\lvert\Delta\rvert\le\Lambda`$ at both ends gives it on the interval. Then $`\ln\varphi_w`$ is concave and (C) holds. In (b) choose $`w`$ with $`(\ln\varphi_w)''(0)>0`$. For small $`D_{\max}`$ it is strictly convex on $`[0,D_{\max}]`$, so $`\varphi_w(D_{\max}/2)^2<\varphi_w(D_{\max})`$. For (c) use $`\lvert\alpha_1-\alpha_2\rvert=\lvert\sqrt{\alpha_1}-\sqrt{\alpha_2}\rvert(\sqrt{\alpha_1}+\sqrt{\alpha_2})`$. $`\square`$

### 1.4 Slow growth

**Corollary 3 (slow growth).** Suppose that for some $`\varepsilon>0`$, $`\ln\varphi_w(x)-\frac x{D_{\max}}\ln\varphi_w(D_{\max})\ge\varepsilon x(D_{\max}-x)`$ for all $`w,x`$. For equal $`\beta`$ this is $`\beta>\beta^*`$. Fix $`N>m\ge1`$, $`\gamma`$, $`n(0)`$, $`T>N-1`$ and $`p`$ with nonnegative components, not both 0. Then for all small enough $`\ell,r_1,r_2>0`$ every minimizer of the full model is on/off with $`m`$ full amounts.

*Proof.* With the stronger hypothesis, step 1 gives $`f(D)\ge F(D)+\varepsilon\sum_hD_h(D_{\max}-D_h)`$. So for total $`mD_{\max}`$, $`f(D)\ge\min f+\varepsilon\sum_hD_h(D_{\max}-D_h)`$, the minimum being over on/off schedules. Hence at $`r=0`$, $`\ell\to0`$, all minimizers with full total are on/off. All derivatives are strictly negative, since $`\alpha_i>0`$ and $`T`$ is after the last window. So there are no other minimizers. At a minimizer $`v`$ with $`v_h=D_{\max}`$ and $`v_k=0`$, moving $`t`$ from $`h`$ to $`k`$ raises $`f`$ by at least $`2\varepsilon t(D_{\max}-t)`$. So $`\partial_kf-\partial_hf\ge2\varepsilon D_{\max}>0`$, a strict gap. In scaled time $`s/\ell`$ inside windows the equations depend smoothly on $`(\ell,r)`$ up to $`\ell=0`$, so $`e`$ converges in $`C^1`$ on the compact feasible set. For small $`\ell,r_i`$ every minimizer is near one of these $`v`$, the derivatives are negative and the gap is strict. By [1.5](../two-window-treatment-split/proof.md#1-general-facts) it is on/off. $`\square`$

How small $`\ell`$ and $`r_i`$ must be depends on $`N,\gamma,n(0),p,T`$. No uniform bound is proved.

## 2. Coefficients without an on/off minimizer, for every N and m

**Theorem 2.** Let $`N>m\ge1`$, $`D_{\max}>0`$, $`\ell\in(0,1)`$, $`T\ge t_e`$, and let $`p`$ have nonnegative components with $`p_2>0`$. If $`T>t_e`$, $`p=(1,0)`$ is allowed too. Let $`r,\gamma,K,n(0)`$ be positive with

```math
r_1,r_2<\gamma_1+\gamma_2,\qquad n_1(0)+n_2(0)\le K,\qquad n_i(0)<\gamma_jK/r_i .
```

The steady-state start satisfies the last two conditions. Let $`\rho_1,\rho_2>0`$ be any ratios, for example 3 and 3. Then for all large $`\alpha_1`$, all $`\alpha_2>0`$ small enough depending on $`\alpha_1`$, and $`\beta_i=\alpha_i/\rho_i`$, no minimizer is on/off, and every minimizer is in case (ii).

*Proof.* First let $`\alpha_2=\beta_2=0`$ and $`\alpha_1\to\infty`$. In a window with amount $`D>0`$ we have $`f_1\ge\alpha_1D/\ell`$, and the inflow into type 1 is at most $`\gamma_2K`$. So $`n_1\to0`$ in the window, uniformly away from its start, and $`n_2`$ tends to the solution of $`n_2'=[r_2(1-n_2/K)-\gamma_2]n_2`$. A window with $`D=0`$ is untreated. So in the limit the final state depends only on the *set* $`A`$ of windows with a positive amount. Call this limit trajectory $`n^A`$.

*Claim. If $`A`$ is a proper subset of the set $`B`$ of all windows, then $`p\cdot n^B(T)<p\cdot n^A(T)`$.* As in the proof of [Proposition B](../two-window-treatment-split/proof.md#71-proposition-b-a-condition-for-the-second-clause), $`n_i<c_i:=\gamma_jK/r_i`$ persists. At $`n_i=c_i`$ we have $`n_i'\le(r_i-\gamma_1-\gamma_2)c_i<0`$, also in the limit trajectories, where in a treated window $`n_1=0`$ and $`n_2'=(r_2-\gamma_1-\gamma_2)c_2`$ at $`n_2=c_2`$. So all off-diagonal entries $`\gamma_j-r_in_i/K`$ are strictly positive on all trajectories considered and on the segments between them, and the untreated system and the system with any loss $`f_1\ge0`$ preserve order. In a treated window the state $`(0,n_2^B)`$ satisfies the equation for $`n_2`$ with equality, and $`0\le\gamma_2n_2^B`$, so it is a lower solution. Hence $`n^B\le n^A`$ at all times. In the first window not in $`A`$, after its start, $`n_1^A>0=n_1^B`$. The difference $`n_2^A-n_2^B`$ satisfies a linear equation whose inflow is a positive multiple of $`n_1^A-n_1^B`$, so it becomes positive, and it stays positive because the inflow is never negative. This gives the claim if $`p_2>0`$. If $`T>t_e`$, the untreated time after $`t_e`$ also makes $`n_1^A-n_1^B`$ positive at $`T`$, by the inflow from type 2.

Now compare the equal schedule $`D_h=mD_{\max}/N>0`$ with the on/off schedules, including those with fewer than $`m`$ full amounts. The equal schedule treats all windows, and an on/off schedule at most $`m<N`$. There are finitely many on/off schedules. So by the claim the equal schedule is strictly better than all of them for large finite $`\alpha_1`$ and $`\alpha_2=0`$, and then for small $`\alpha_2>0`$ by continuity. Proposition B gives strictly negative derivatives and full total for every minimizer. By [1.5](../two-window-treatment-split/proof.md#1-general-facts) every minimizer is in case (ii). $`\square`$

This answers [question 4](../two-window-treatment-split/CONJECTURES.md#4-splits-for-ratio-3-and-every-number-of-windows) of the earlier page: take $`\rho_1=\rho_2=3`$, $`p=(1,1)`$. As in [2.5](../two-window-treatment-split/proof.md#2-proof-of-theorem-1) there, the coefficients form a set with nonempty interior. The example is far from the source's parameter ranges, since $`\alpha_1`$ is large.

## 3. Equal ratios: interior minimizers for every N and m

**Theorem 3.** Let $`N\ge2`$, $`1\le m<N`$, $`D_{\max}>0`$, $`K>0`$, $`\ell\in(0,1)`$, $`T>t_e`$ and $`\rho>0`$. There are positive coefficients with $`\alpha_1/\beta_1=\alpha_2/\beta_2=\rho`$ such that, with the steady-state start and weights $`p=(1,0)`$, the minimizer is unique and satisfies

```math
0<D_h<D_{\max}\ \text{for all }h,\qquad\sum_hD_h<mD_{\max}.
```

So it is a critical point of $`e`$. The same holds for all coefficients, starts and weights near these. By renaming the types it holds for weights $`(0,1)`$.

The proof takes a limit in which type 1 is rare and sensitive and type 2 is near capacity. In the limit $`e`$ is a convex function of the amounts.

### 3.1 The limit problem

By scaling, $`K=1`$. Let $`0<\varepsilon<1`$ and

```math
\alpha_1=A,\quad\alpha_2=\varepsilon A,\quad\beta_i=\alpha_i/\rho,\quad r_1=\kappa/\varepsilon,\quad\gamma_2=\varepsilon^2g,\quad n_1=\varepsilon^2x,\quad n_2=1-\varepsilon w,
```

with $`\kappa,g,\gamma_1,r_2>0`$ fixed. Because the ratios are equal, $`f_2=\varepsilon f_1`$. Write $`f=f_1`$. The equations become

```math
\begin{aligned}
x'&=g(1-\varepsilon w)+[\kappa w-\kappa\varepsilon x-\gamma_1-f]\,x,\\
w'&=-\varepsilon\gamma_1x-[\,r_2(w-\varepsilon x)-\varepsilon g-f\,](1-\varepsilon w).
\end{aligned}
```

The steady state is $`x(0)=g/(\gamma_1+\varepsilon^2g)`$, $`w(0)=\varepsilon g/(\gamma_1+\varepsilon^2g)`$. Everything is smooth in $`(\varepsilon,D)`$ up to $`\varepsilon=0`$, where

```math
x'=g+[\kappa w-\gamma_1-f]x,\quad w'=-r_2w+f,\quad x(0)=g/\gamma_1,\ w(0)=0. \qquad\text{(1)}
```

Let $`u_h=L_1(D_h)`$, the integral of $`f`$ over window $`h`$. Then $`u_h`$ runs over $`[0,L_1(D_{\max})]`$ and is a smooth increasing function of $`D_h`$. The share of $`u_h`$ delivered in the first part $`\sigma\ell`$ of the window is $`(\sigma+\sigma^2D_h/\rho)/(1+D_h/\rho)`$. For bounded $`u`$ and $`A\to\infty`$, $`D_h\to0`$ and the share tends to $`\sigma`$. Let $`G_A(u)`$ be $`x(T)`$ in (1), and $`G(u)`$ the same with constant rate $`f=u_h/\ell`$ in window $`h`$. On bounded sets of $`u`$, $`G_A\to G`$ with all derivatives.

### 3.2 Convexity

Write $`W_h=[t_h,E_h]`$ with $`t_h=h-1`$, $`E_h=t_h+\ell`$. Solving (1) for constant rates,

```math
G(u)=\int e^{l_s(u)}\,dM(s),\qquad dM=\tfrac g{\gamma_1}\delta_0+g\,ds\ \text{on }[0,T],\qquad
l_s(u)=-\gamma_1(T-s)+\sum_hc_h(s)u_h,
```

```math
c_h(s)=P_h(s)-\lambda_h(s),\quad\lambda_h(s)=\frac{\lvert W_h\cap[s,T]\rvert}\ell,\quad P_h(s)=\kappa\int_s^Tk_h(t)\,dt,\quad k_h(t)=\frac1\ell\int_{W_h\cap[0,t]}e^{-r_2(t-\tau)}d\tau .
```

Here $`w=\sum_hu_hk_h`$. Each $`l_s`$ is affine in $`u`$, so $`G`$ is convex. It is strictly convex with positive definite Hessian: if $`\sum_hv_hc_h(s)=0`$ for all $`s`$, differentiate in $`s`$. With $`w_v=\sum v_hk_h`$ and rate $`f_v=v_h/\ell`$ on $`W_h`$ this gives $`f_v=\kappa w_v`$ almost everywhere. So $`w_v'=(\kappa-r_2)w_v`$, $`w_v(0)=0`$, hence $`w_v=0`$, $`f_v=0`$ and $`v=0`$.

### 3.3 Coercivity

For $`t\ge t_e`$, $`w(t)\ge e^{-r_2T}\sum_hu_h`$, for constant rates and for the rates in $`G_A`$. So for $`s\ge t_e`$, $`l_s\ge-\gamma_1T+\kappa(T-s)e^{-r_2T}\sum_hu_h`$, and since $`T>t_e`$, $`x(T)\to\infty`$ as $`\sum u_h\to\infty`$, uniformly in $`A`$. As $`x(T)`$ at $`u=0`$ does not depend on $`A`$, all minimizers of $`G`$ and of $`G_A`$ lie in a fixed bounded set.

Put $`q=\kappa/r_2`$. We choose

```math
q=\max\Big(\frac12,\ 1-\frac{1-\ell}{8\ell}\Big)\in[\tfrac12,1),
```

keep $`\ell,T,N,g,\gamma_1,q`$ fixed and let $`r_2\to\infty`$ with $`\kappa=qr_2`$. "For large $`r_2`$" refers to this, and $`o(1)`$ and $`O(\cdot)`$ are for $`r_2\to\infty`$, uniformly in $`u`$ in the stated ranges. Note $`k_h\le1/(\ell r_2)`$. Also

* **(2)** for $`s\le t_h`$: $`P_h(s)\le q`$, so $`c_h(s)\le-(1-q)`$;
* **(3)** for $`s\in W_h`$: $`P_h(s)=\eta_h+q\lambda_h(s)-\frac q{\ell r_2}\big(e^{-r_2(s-t_h)}-e^{-r_2\ell}\big)`$ with $`\eta_h=P_h(E_h)`$;
* **(4)** for $`s\ge E_h`$: $`0\le c_h(s)=P_h(s)\le\frac q{\ell r_2}e^{-r_2(s-E_h)}`$, and $`\eta_h=\frac q{\ell r_2}(1-e^{-r_2\ell})(1-e^{-r_2(T-E_h)})=\frac q{\ell r_2}(1-o(1))`$.

For $`s<t`$, integrating $`r_2w=f-w'`$ and writing $`U[s,t]`$ for the integral of $`f`$,

```math
\int_s^t(\kappa w-f)=-(1-q)U[s,t]+q\,w(s)-q\,w(t). \qquad\text{(5)}
```

### 3.4 A bound for the amounts in the limit problem

**Lemma 1.** For large $`r_2`$ every minimizer $`u\in[0,\infty)^N`$ of $`G`$ has $`u_h\le4\ell r_2`$ for all $`h`$.

*Proof.* Use induction on $`k`$. Let $`u_j\le4\ell r_2`$ for $`j<k`$ and suppose $`u_k>4\ell r_2`$. We show $`\partial_kG(u)>0`$, which is impossible, because lowering $`u_k`$ would then lower $`G`$. Put $`E=E_k`$, $`\omega(s)=e^{l_s-l_E}`$, $`R=(1-q)u_k/\ell`$ and $`I=[E-\ell/2,E]`$. As $`c_k\ge0`$ after $`E`$,

```math
e^{-l_E}\partial_kG\ \ge\ g\int_I\omega c_k\,ds-\int_{[0,E-\ell/2]}\omega\,dM .
```

*The last half of the window.* By (3) and (4), $`c_k(s)\ge0.9\frac q{\ell r_2}-(1-q)\lambda_k(s)`$ on $`I`$ for large $`r_2`$. Here $`\omega(s)=\exp(-\int_s^E\psi)`$ with $`\psi=\frac{u_k}\ell+\gamma_1-\kappa w`$. On $`I`$ the state is $`w(t)=\frac{u_k}{\ell r_2}(1-e^{-r_2(t-t_k)})+w(t_k)e^{-r_2(t-t_k)}`$, with $`0\le w(t_k)\le\sum_{j<k}u_j/(\ell r_2)\le4N`$. Therefore

```math
\lvert\psi-R\rvert\le\gamma_1+\big(\tfrac{qu_k}\ell+4N\kappa\big)e^{-r_2\ell/2}\le\delta R
```

with $`\delta\to0`$ as $`r_2\to\infty`$, because $`R\ge4(1-q)r_2`$. With $`\sigma=E-s=\ell\lambda_k(s)`$,

```math
\int_I\omega\,ds\ge\int_0^{\ell/2}e^{-(1+\delta)R\sigma}d\sigma\ge\frac{1-2\delta}R,\qquad
\int_I\omega\lambda_k\,ds\le\frac1{\ell(1-\delta)^2R^2},
```

after enlarging $`\delta=o(1)`$. Since $`\frac{1-q}{\ell R}=\frac1{u_k}<\frac1{4\ell r_2}`$ and $`q\ge\frac12`$,

```math
\int_I\omega c_k\,ds\ \ge\ \frac1R\Big[0.9(1-2\delta)\frac q{\ell r_2}-\frac{(1-\delta)^{-2}}{u_k}\Big]\ \ge\ \frac{1}{\ell r_2R}\big[0.45(1-2\delta)-0.25(1-\delta)^{-2}\big]\ \ge\ \frac{0.1}{\ell r_2R}.
```

*Before that.* Let $`s\le E-\ell/2=:b`$. By (5), $`\omega(s)\le\omega(b)\exp(q\,w(s))`$. Here $`w(s)\le\sum_{j\le k}u_j/(\ell r_2)\le4N+u_k/(\ell r_2)`$, and $`\omega(b)\le e^{-(1-\delta)R\ell/2}=e^{-(1-\delta)(1-q)u_k/2}`$. So $`\omega(s)\le e^{4N}e^{-(1-q)u_k/4}`$ for large $`r_2`$, and the last integral above is at most $`(\frac g{\gamma_1}+gT)e^{4N}e^{-(1-q)u_k/4}`$. We compare it with $`0.1g/(\ell r_2R)=0.1g/((1-q)r_2u_k)`$. The product $`r_2u_ke^{-(1-q)u_k/4}`$ is decreasing in $`u_k\ge4\ell r_2`$ for large $`r_2`$ and tends to 0 at $`u_k=4\ell r_2`$. So $`\partial_kG(u)>0`$ for large $`r_2`$. $`\square`$

### 3.5 No amount is zero

**Lemma 2.** For large $`r_2`$ the minimizer of $`G`$ over $`[0,\infty)^N`$ has $`u_h>0`$ for all $`h`$.

*Proof.* Let $`u`$ be a minimizer with $`u_h=0`$. We show $`\partial_hG(u)<0`$, a contradiction. Put $`\omega(s)=e^{l_s-l_{t_h}}`$.

*Times $`s\le t_h`$.* By (2) they contribute at most $`-(1-q)X`$, where $`X=\int_{[0,t_h]}\omega\,dM=x(t_h)`$. For $`h=1`$, $`X=g/\gamma_1`$. For $`h\ge2`$ the last gap before $`t_h`$ alone gives $`X\ge g(1-\ell)e^{-\gamma_1}`$, since $`f=0`$ and $`w\ge0`$ there. So $`X\ge X_0>0`$ with $`X_0`$ independent of $`r_2`$.

*Times $`s\in[t_h,t_{h+1}]`$* (or $`[t_h,T]`$ if $`h=N`$). No amount is given here, so $`\omega(s)\le e^{\gamma_1T}`$. By (3), (4) and $`q\le1`$, $`c_h(s)\le q/(\ell r_2)`$. The contribution is at most $`gT e^{\gamma_1T}q/(\ell r_2)=O(1/r_2)`$.

*Times $`s\in[t_{h+i},t_{h+i+1}]`$, $`i\ge1`$* (up to $`T`$ if $`h+i=N`$). For $`s>t_h`$, $`\omega(s)=\exp\big(-\int_{t_h}^s(\kappa w-\gamma_1-f)\big)`$, and by (5) and Lemma 1

```math
\omega(s)\le\exp\big(\gamma_1T+(1-q)U[t_h,s]+q\,w(s)\big)\le\exp\big(\gamma_1T+4N+4(1-q)\ell r_2i\big).
```

By (4) and $`s-E_h\ge i-\ell\ge i(1-\ell)`$, $`c_h(s)\le\frac q{\ell r_2}e^{-r_2i(1-\ell)}`$. The choice of $`q`$ gives $`4(1-q)\ell\le\frac{1-\ell}2`$. So $`\omega c_h\le\frac q{\ell r_2}e^{\gamma_1T+4N}e^{-r_2i(1-\ell)/2}`$, and the total contribution is $`o(1/r_2)`$.

Together $`e^{-l_{t_h}}\partial_hG\le-(1-q)X_0+O(1/r_2)<0`$ for large $`r_2`$. $`\square`$

### 3.6 Back to the full model

Fix $`r_2`$ as in Lemma 2 and let $`u^*`$ be the minimizer of $`G`$ on $`[0,\infty)^N`$. It is unique, all $`u_h^*>0`$, and the Hessian there is positive definite.

*Large $`A`$.* By 3.3 the minimizers of $`G_A`$ on $`[0,\infty)^N`$ stay in a fixed compact set, on which $`G_A\to G`$ with derivatives. So for large $`A`$, $`G_A`$ has a unique minimizer. It lies near $`u^*`$ in the open orthant and its Hessian is positive definite. Its amounts $`D_h=O(1/A)`$ satisfy $`D_h<D_{\max}`$ and $`\sum D_h<mD_{\max}`$. Fix such an $`A`$. As $`D\mapsto u`$ is a smooth change of variables with positive derivatives, the same holds for $`x(T)`$ in (1) as a function of $`D`$ on the feasible set: there is a unique minimizer, interior and nondegenerate.

*Small $`\varepsilon>0`$.* The scaled objective $`x(T)=e/\varepsilon^2`$ of the full model converges with its derivatives in $`D`$, uniformly on the compact feasible set, as $`\varepsilon\to0`$. A unique, interior, nondegenerate minimizer persists under such a perturbation. So for small $`\varepsilon>0`$ the minimizer of $`e`$ is unique and interior. All coefficients are then positive, the ratios are both $`\rho`$ and the start is the steady state. The same argument at this $`\varepsilon`$ gives the claim for all nearby coefficients, starts and weights. $`\square`$

**Remarks.**

* Taking $`N=30`$, $`m=20`$, $`\rho=D_{\max}=3`$ and $`T=31`$ shows that the second clause of the source's Remark 2.8, that a minimizer is never a critical point of $`e`$, fails for the source's schedule with ratio 3, the steady-state start and weights (1,0) or (0,1). The coefficients of the proof are extreme ($`r_1`$ and $`\alpha_1/\alpha_2`$ very large, $`\gamma_2`$ very small) and far outside the source's Table 1.
* Mechanism in the limit equations (1): the loss $`f`$ also raises $`w`$, which raises the growth rate of $`x`$, so $`x(T)`$ increases again for large $`u`$. Every $`u_h`$ is positive because the source term $`g`$ keeps feeding $`x`$. This describes the equations and says nothing about patients.
* Not covered: weights (1,1) for general $`N`$, and $`T=t_e`$.
* An earlier plan failed: a bound of order $`\ln r_2`$ in place of Lemma 1. It is false. In floating point the minimizers grow like a constant times $`\ell r_2`$ ([check_limit.py](checks/check_limit.py)).

## 4. Certified examples with ratio 3 for both types

All have $`N=2`$, $`m=1`$, $`\ell=\frac1{50}`$, $`D_{\max}=D_{\rm tot}=3`$, $`K=1`$, $`\beta=\alpha/3`$ and the steady-state start.

| | weights | $`r`$ | $`\gamma`$ | $`\alpha`$ | $`T`$ | point | $`e`$ there | $`e`$ on the boundary | programs |
|---|---|---|---|---|---|---|---|---|---|
| E1 | (1,1) | .346, .032 | .00001, .00003 | 3.9, .036 | 51 | (1.230, 1.350) | < .8749985 | > .8760 | S, T |
| E2 | (0,1) | .14, .345 | .00005, .011 | .27, .99 | 31 | (1.287, 1.409) | < .0028420 | > .0028600 | L, S, T |
| E3 | (1,1) | 1, .08 | .00001, .00003 | 3.9, .066 | 20 | (1.347, 1.352) | < .8987383 | > .9000 | S, T |
| R1 | (0,1) | .15, .34 | .0004, .012 | .3, .99 | 31 | (1.274, 1.417) | < .0216200 | > .0217500 | L, S, T |
| R2 | (1,1) | .77, .058 | .00001, .000017 | 4.5, .03 | 31 | (1.223, 1.154) | < .8957865 | > .8990 | S, T |

**R1 and R2 were found and first certified by an AI referee of the earlier page**, see [section 6.5](../two-window-treatment-split/proof.md#65-certified-examples-with-weights-at-and-near-01) there. They are only rechecked here. E1, E2 and E3 are from the present work.

In each case the value at the point is below the minimum over the boundary of the feasible triangle. So every minimizer is interior and hence critical.

**Against the source's setup.** E2 and R1 have all rates in the ranges of the source's Table 1, as quoted on the earlier page. The source uses that table for weights (1,1) and 30 windows. For weights (0,1) it samples $`20<\alpha_1/\alpha_2<100`$, which E2 and R1 do not satisfy. E1, E3 and R2 have rates outside the table.

**Three programs.** They share no code. Every example is certified by at least two of them, E2 and R1 by all three.

* **L** is [edge_enclosure.cpp](checks/edge_enclosure.cpp), the interval program of the earlier page with adjustable step sizes. It works with the logarithms of $`n_1,n_2`$. It was stopped on E1 and E3 after about 20 minutes without a result, and was not run on R2.
* **S** is [second_check.py](checks/second_check.py), written with the examples. It uses Arb ball arithmetic in the variables $`n_1,n_2`$. On each small piece of an edge it uses a validated Taylor method for the state and its derivative along the edge, and the mean value theorem.
* **T** is [tm_check.cpp](audit-opus/tm_check.cpp), written by the referee of this page. It carries a polynomial in the edge parameter with an explicit error bound, and rounds outward.

**Do the programs notice errors?** [test_second_check.py](checks/test_second_check.py) compares S with a separate floating-point solver. It plants 12 errors in the problems, which must be refused, and 18 errors in the program, which must be noticed. The referee found that three losses of rigour were not noticed by the first version of the tests. Tests for them have been added: the box that bounds the remainder must contain the solution during the whole step, and an uncertain start must be carried through. The program itself did not have these errors. `verify.sh` also gives altered problems to T and L, and compares two values of T with S. These tests catch gross errors only. A missing remainder term in T, for example, would not be noticed.
