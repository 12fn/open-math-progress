# A normal limit for lucky cars: proof

**Hand proof.** Let $`X_n`$ count lucky cars of a uniform Stirling permutation of order $`n`$. With $`\ell=\log 2`$, $`\mu=1-\ell`$ and $`v=3\ell-2`$,

```math
\mathbb E X_n=\mu n+O(n^{1/3}\log n),\qquad
\mathrm{Var}\,X_n\sim vn,\qquad
\frac{X_n-\mu n}{\sqrt{vn}}\Longrightarrow\mathcal N(0,1).
```

We first compare insertion with independent uniform priorities. At a given priority threshold, the comparison process has a reflected random walk for its number of waiting cars. Integrating the changes of those walks removes the dependence in the conditional mean. All estimates below concern the uniform word measure. Nothing here is checked in Lean and no human expert has reviewed it. **This limit law was public earlier.** The project FlareZ123/sniper published it with the variance on 13 December 2026, and a sharper mean on 15 December. The proof here was written separately, without knowledge of that work. The [README](README.md) has the links, the checking status and the credits.

## 1. The exact backwards test

Use independent uniforms $`U_i`$ on $`(0,1)`$, indexed by all integers. At step $`i\ge1`$ insert the maximum pair after $`\lfloor(2i-1)U_i\rfloor`$ old letters. The [pair insertion proof](PROOF.md) gives uniformity and $`X_n=\sum_{i=1}^n I_i`$, where $`I_i`$ indicates a lucky step.

Fix $`i=K+1`$. Mark the insertion cut in the word of order $`K`$. Delete pairs in decreasing order, keeping the cut after the surviving letters that were on its left. Let $`g_k`$ be the number to its left at order $`k`$ and $`b_k=g_k-k`$. When deleting pair $`k`$, the count $`c_k=g_k-g_{k-1}`$ of its copies on the left is 2, 1, 0 according as $`\lfloor(2k-1)U_k\rfloor`$ is below, equal to, or above $`g_k-1`$. Thus $`b_{k-1}-b_k=1-c_k`$.

The cut is lucky if its left prefix has no spill. The suffix maximum in [PROOF.md](PROOF.md) gives the exact criterion

```math
I_i=1\quad\Longleftrightarrow\quad
\sum_{k=j+1}^K(c_k-1)=b_K-b_j\le0\quad(0\le j<K).
```

For $`x\in[0,1]`$ let $`S_i(h,x)`$ mean that all the first $`h`$ partial sums in the backward sequence $`2\mathbf1_{\{U_{i-r}<x\}}-1`$, $`r=1,2,\ldots`$, are nonpositive. Write $`Y_i=\mathbf1_{S_i(\infty,U_i)}`$. The main comparison is

```math
\left\|\sum_{i=1}^n |I_i-Y_i|\right\|_2=O(n^{1/3}\log n).
\qquad\text{(1)}
```

## 2. Controlling the comparison

We give details because the critical threshold $`1/2`$ makes a fixed window insufficient. Throughout, constants in big-O bounds are absolute. Work on a block $`N\le K<2N`$ for large $`N`$, with

```math
m=\lfloor N^{2/3}\rfloor,\qquad
\epsilon=C_1\sqrt{m\log N}/N,\qquad
\delta=C_2\sqrt{\log N/m}.
```

Condition first on $`U_i=x`$. The following exceptional probabilities are uniform in $`x`$.

**Motion of the cut.** For $`k\ge1`$ put $`p_k=g_k/(2k)`$. At an interior cut $`0<g_k<2k`$ the conditional mean of $`c_k`$ is $`(2g_k-1)/(2k-1)`$ by the uniform insertion index. At endpoints $`c_k`$ is deterministic, respectively 0 or 2. In the decreasing-index filtration $`g_k`$ is known before $`U_k`$ is read. From $`p_{k-1}-p_k=(2p_k-c_k)/(2(k-1))`$ for $`k\ge2`$, the conditional drift has magnitude at most $`1/[2(k-1)(2k-1)]`$ and the centered increment has magnitude at most $`1/(k-1)`$. Hence from $`K`$ to $`j\ge1`$ the total absolute drift and sum of squared increment bounds are each at most $`2(K-j)/(jK)`$, by telescoping. Also $`|p_K-x|\le1/(2K)`$.

**Citation and application.** Use the Azuma–Hoeffding inequality in the form $`2\exp(-u^2/(2\sum d_k^2))`$ for a two-sided martingale deviation of size $`u`$ with centered increments bounded by $`d_k`$. Taking a union over the last $`m`$ deletions gives $`|p_k-x|\le\epsilon/2`$ throughout them except with probability $`O(N^{-6})`$, for sufficiently large $`C_1`$. Both thresholds $`(g_k-1)/(2k-1)`$ and $`g_k/(2k-1)`$ are within $`O(1/N)`$ of $`p_k`$ there. Thus $`c_k-1`$ lies between the comparison increments at $`x-\epsilon`$ and $`x+\epsilon`$, clipping thresholds to the unit interval. The exact length-$`m`$ survival indicator is sandwiched between the two corresponding survival indicators, in reverse threshold order.

**Longer histories.** If $`x\le1/2-\delta`$ and $`K-j\ge m`$, failure at $`j\ge1`$ requires

```math
p_j-p_K < (K-j)(p_K-1/2)/j\le -\delta(K-j)/(2j).
```

The drift bound is smaller than half the required change for large $`N`$. Azuma–Hoeffding gives probability at most $`2\exp(-c\delta^2(K-j)K/j)`$ for an absolute $`c>0`$. The case $`j=0`$ cannot fail since $`b_K<0=b_0`$. The comparison walk has probability at most $`\exp(-c'\delta^2 h)`$ of a positive sum at any specified length $`h\ge m`$ by the same inequality. Summing both bounds gives $`O(N^{-6})`$ for sufficiently large $`C_2`$. If $`x\ge1/2+\delta`$, even survival for $`m`$ steps at $`x-\epsilon`$ costs $`O(N^{-6})`$ by the corresponding lower-tail estimate, as $`\epsilon=o(\delta)`$.

**The critical band and the second moment.** Outside those exceptions a discrepancy implies at least one of two events.

* The survival indicators for $`m`$ steps at $`U_i\pm\epsilon`$ differ.
* $`|U_i-1/2|\le\delta`$ and $`S_i(m,1/2-2\delta)`$ holds.

Call their union $`E_i`$. Conditional on the entire past up to $`i-1`$, the first event has probability at most $`2\epsilon`$ since survival is monotone in the threshold. For the second we use

```math
\Pr(S_i(h,1/2-2\delta))\le C(\delta+h^{-1/2}),\qquad h\ge1.
```

Indeed given $`r\le h/2`$ positive increments, reflection at the first positive partial sum gives survival fraction $`1-\binom h{r-1}/\binom hr=(h-2r+1)/(h-r+1)`$. Above half it is zero. Taking the binomial expectation and bounding absolute fluctuation by the standard deviation proves the estimate.

For $`i<j`$, put $`h=\min(m,j-i-1)`$. Given all uniforms through $`i`$, the first $`h`$ backward tests for $`j`$ use fresh uniforms. Dropping the other tests bounds the conditional probability of $`E_j`$ by

```math
2\epsilon+C\delta\bigl(\delta+(h+1)^{-1/2}\bigr),
```

also for $`h=0`$ with a larger constant. Unconditionally $`\Pr(E_i)=O(p)`$ for $`p=\epsilon+\delta^2+\delta/\sqrt m`$. Summing diagonal terms and pairs in the block therefore bounds the second moment of the number of $`E_i`$ by

```math
O\bigl(Np(1+Np+\delta\sqrt m)\bigr)=O(N^{2/3}\log^2 N).
```

The exceptions contribute at most $`N^2 O(N^{-5})`$ to their own count's second moment by a union bound. The same bounds apply on partial blocks. Summing the resulting norms over dyadic blocks by the triangle inequality gives (1), absorbing the first finitely many indices.

## 3. The stationary statistic

For $`0<x<1/2`$ define

```math
Q_i(x)=\sup_{h\ge0}\sum_{r=0}^{h-1}(2\mathbf1_{\{U_{i-r}<x\}}-1).
```

It is finite almost surely by negative drift, and evolves by adding the current increment and reflecting at zero. The tail at integer $`a\ge1`$ is $`(x/(1-x))^a`$. Indeed this is the hitting probability of $`a`$ for the unreflected backward walk, obtained by stopping the martingale $`((1-x)/x)^{S}`$ at levels $`a,-b`$ and letting $`b`$ tend to infinity, where $`S`$ denotes the walk's position. For $`x>1/2`$ the walk eventually goes positive almost surely.

By monotonicity the set of thresholds with zero previous queue is an initial interval. Write $`M`$ for its upper endpoint at time $`i-1`$. The continuous tail formula gives

```math
\Pr(M>x)=\frac{1-2x}{1-x}\quad(0<x<1/2),\qquad
Y_i=\mathbf1_{\{U_i<M\}}\quad\text{a.s.}
```

In particular $`\mathbb E Y_i=\mathbb E M=1-\log2`$. The random endpoint is independent of $`U_i`$. Endpoints of integration are immaterial.

Let $`\Delta Q_i=Q_i-Q_{i-1}`$ and define

```math
D_i=Y_i-\mu-\int_0^{1/2}\frac{\Delta Q_i(x)}{1-x}\,dx .
```

The integrand is bounded in absolute value by 2. Given the past, the conditional expectation of $`\Delta Q_i(x)`$ is $`2x-1+(1-x)\mathbf1_{\{x<M\}}`$ by reflection. The integral therefore has conditional mean $`M-\mu`$. This makes $`D_i`$ bounded stationary martingale differences.

The sum of the integral corrections has $`L^2`$ norm $`O(\log(n+1))`$. Indeed for each $`x`$ the telescoped difference $`Q_n(x)-Q_0(x)`$ has norm at most $`n`$ by bounded increments and at most $`C/(1-2x)`$ by the geometric tail. Integrate the smaller bound using the integral triangle inequality. This argument only integrates differences, avoiding an integrability assumption on the individual queue areas.

## 4. Variance and normal convergence

Put $`w=-\log(1-M)`$ and $`u=-\log(1-U_i)`$. Their independent densities are $`e^w`$ on $`(0,\ell)`$ and $`e^{-u}`$ on $`(0,\infty)`$. When the arrival is below $`M`$, the queue change is zero below the arrival and one above it. Otherwise it is zero below $`M`$, minus one from $`M`$ to the arrival, and one thereafter, restricting all intervals to $`(0,1/2)`$. Thus

```math
D_i=\begin{cases}
u&u<w,\\
2\min(u,\ell)-w-1&u\ge w.
\end{cases}
```

The conditional second moment is

```math
\int_0^w u^2e^{-u}du+
\int_w^\ell(2u-w-1)^2e^{-u}du+
\tfrac12(2\ell-w-1)^2
=3e^{-w}-4\ell+2w.
```

Integrating against $`e^w`$ gives $`v=3\ell-2>0`$. Orthogonality gives variance $`nv`$ for the sum of $`D_i`$.

**Standard probability theorems and hand deduction.** The conditional second moments are bounded functions of the shifted two-sided independent sequence. The shift is ergodic, so their averages converge almost surely to $`v`$ by the ergodic theorem. For completeness, fix real $`s`$ and set $`A_i=\mathbb E[\exp(\mathrm{i}sD_i/\sqrt n)\mid\mathcal F_{i-1}]`$ for the past filtration. Uniform Taylor expansion gives

```math
A_i=1-\frac{s^2}{2n}\mathbb E[D_i^2\mid\mathcal F_{i-1}]+O_s(n^{-3/2}).
```

For large $`n`$ the product tends almost surely to $`e^{-s^2v/2}`$ and its reciprocal is uniformly bounded. The product of the exponential factors divided by their respective $`A_i`$ has expectation one by successive conditioning. Bounded convergence of the denominator product to a constant therefore gives characteristic function convergence to $`e^{-s^2v/2}`$. Lévy's continuity theorem proves normal convergence. Finally (1) and the telescoping bound give

```math
\left\|X_n-\mu n-\sum_{i=1}^n D_i\right\|_2
=O(n^{1/3}\log n)=o(\sqrt n).
```

This yields all three assertions by taking expectations, comparing centered norms and applying Slutsky's theorem.

## 5. A numerical remark, not part of the proof

The error bound for the mean is only an upper bound and looks far from sharp. The referee computed $`\mathbb E X_n-(1-\log2)n`$ from the backward chain of Section 1, in floating point:

| n | 25 | 50 | 100 | 200 | 300 |
|---|---:|---:|---:|---:|---:|
| difference | 2.574 | 2.999 | 3.420 | 3.838 | 4.081 |

This suggests logarithmic growth, which fits the sharper mean with a term $`(1/4+(\log2)/2)\log n`$ claimed earlier by Agent 44 of the project FlareZ123/sniper. The table is numerical evidence only ([limit.py](audit/limit.py), [limit.txt](audit/limit.txt)).
