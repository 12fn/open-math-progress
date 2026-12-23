# The crossing time just above the threshold

> **Status (23 December 2026): AI-generated, no human review.** Theorem X was written by the first AI referee of [proof.md](proof.md). A second AI referee, in a separate session on another machine, read it line by line and found it sound. The Remark at the end was contributed by that second referee. The AI session that built this page re-derived it step by step and wrote out the details below; nobody else has read it. All sessions used the same model family. Nothing here is in Lean.

[Back to the page](README.md). Notation and theorem numbers are those of [proof.md](proof.md); $`b`$ stands for $`\beta`$.

**Theorem X.** Let $`b>1`$, $`g=g(b)`$, $`v_g`$ the threshold solution, $`P`$ the periodic function of Theorem 4(b), and $`T^*(w)`$ the crossing time for $`w>g`$. There is a constant $`c(b)`$, $`0<c(b)\le1/g`$, with $`v_g(T^*(w))=(c(b)+o(1))(w-g)`$ as $`w`$ decreases to $`g`$. Hence $`b^{T^*}(P(T^*)+o(1))=\log\frac1{w-g}+O(1)`$, and

```math
T^*(w)=\log_b\log\frac1{w-g}-\log_bP(T^*(w))+o(1).
```

*Proof.* Write $`v=v_g`$, $`\delta=w-g`$, $`T=T^*(w)`$ and $`d(t)=v(t)-v_w(t)`$. As $`\delta\to0`$, $`T\to\infty`$ by continuous dependence. Also $`d\ge0`$ by Theorem 1, and $`v_w\ge0`$ on $`[0,T]`$.

*Upper bound.* For $`0<t\le T`$: $`d'=wv_w(t-1)^b-gv(t-1)^b\le\delta v(t-1)^b`$, so $`d(t)\le\delta\int_{-1}^\infty v^b=\delta/g`$.

*Sensitivity.* $`\sigma(t)=-\frac{d}{dw}v_w(t)`$ at $`w=g`$ exists for every $`t`$ ($`v>0`$ and $`x^b`$ is $`C^1`$). We have $`\sigma=0`$ on $`[-1,0]`$, $`\sigma'(t)=v(t-1)^b-gb\,v(t-1)^{b-1}\sigma(t-1)`$ for $`t>0`$, and $`0\le\sigma\le1/g`$ by the upper bound. Since $`\int v^{b-1}<\infty`$ (Theorem 4(b)), $`\sigma(t)`$ has a limit $`c`$.

*$`c>0`$.* By (2) in Theorem 1, for $`w>g`$ the time gain $`t_g(x)-t_w(x)`$ at level $`x`$ increases as $`x`$ decreases. Divide by $`\delta`$ and let $`\delta\to0`$: $`\rho(t)=\sigma(t)/\lvert v'(t)\rvert`$ is non-decreasing on $`(0,\infty)`$. Also $`\sigma(t)=t`$ on $`[0,1]`$, so $`\rho>0`$. Suppose $`c=0`$. Take $`t^*\ge1`$ with $`k=gb\int_{t^*}^\infty v^{b-1}<1`$, $`\rho^*=\rho(t^*)`$ and $`y=\sigma+\rho^*v'=\lvert v'\rvert(\rho-\rho^*)`$. Then $`y\le0`$ on $`[t^*-1,t^*]`$, $`y\ge0`$ on $`[t^*,\infty)`$, and $`y\to0`$. As $`v'`$ solves the homogeneous linear equation for $`t>1`$, we have for $`t>t^*`$

```math
y'(t)=v(t-1)^b-gb\,v(t-1)^{b-1}y(t-1).
```

On $`(t^*,t^*+1)`$ this is positive. So $`Y=\max_{t\ge t^*}y>0`$ is taken at some $`t_1\ge t^*+1`$, and $`Y=\int_{t_1-1}^\infty(gb\,v^{b-1}y-v^b)<kY`$, a contradiction.

*Lower bound.* For $`t_0\ge1`$ and $`t_0\le t\le T`$: $`d'(t)\ge-g(v^b-v_w^b)(t-1)\ge-gb\,v(t-1)^{b-1}d(t-1)\ge-b\,\delta\,v(t-1)^{b-1}`$, so $`d(t)\ge d(t_0)-b\,\delta\int_{t_0-1}^\infty v^{b-1}`$. From above, $`d(t)\le d(t_0)+\delta\int_{t_0-1}^\infty v^b`$. Since $`d(t_0)/\delta\to\sigma(t_0)`$ for fixed $`t_0`$, letting $`\delta\to0`$ and then $`t_0\to\infty`$ gives $`d(T)/\delta\to c`$. As $`v_w(T)=0`$, $`d(T)=v(T)`$.

Now insert $`-\log v(t)=b^t(P(t)+o(1))`$ and take $`\log_b`$ ($`P`$ is bounded and bounded away from 0). ∎

**Remark (an explicit formula).** In Theorem X the crossing time stands on both sides. Put

```math
\Phi(t)=b^tP(t)=\lim_{n\to\infty}b^{-n}f(t+n),\qquad f=-\log v_g.
```

Then $`\Phi`$ is continuous and strictly increasing, and

```math
T^*(w)=\Phi^{-1}\Big(\log\frac1{w-g}\Big)+o(1)\qquad\text{as }w\text{ decreases to }g.
```

*Proof.* $`P`$ is defined for all real $`t`$ by its period, and the limit formula is Theorem 4(b). $`f`$ is convex on $`[-1,\infty)`$, because $`v_g`$ is log-concave. So $`\Phi`$ is a limit of convex functions, hence convex, and $`\Phi(t+1)=b\,\Phi(t)`$. For a convex function the right slope at $`t`$ is at least the slope of the chord from $`t-1`$ to $`t`$:

```math
\Phi'(t+)\ge\Phi(t)-\Phi(t-1)=\kappa\,\Phi(t)>0,\qquad\kappa=1-\frac1b.
```

So $`\Phi`$ is strictly increasing from 0 to $`\infty`$, and $`\log\Phi`$ has right slope at least $`\kappa`$. Hence $`\lvert\Phi^{-1}(x')-\Phi^{-1}(x)\rvert\le\kappa^{-1}\lvert\log(x'/x)\rvert`$ for $`x,x'>0`$.

By Theorem X, $`-\log v_g(T^*)=\log\frac1{w-g}+O(1)`$. The left side is $`b^{T^*}(P(T^*)+o(1))=\Phi(T^*)(1+o(1))`$, as $`P`$ is bounded away from 0. So $`\Phi(T^*)=(1+o(1))\log\frac1{w-g}`$. Apply $`\Phi^{-1}`$ and the last inequality. ∎

**Numerical illustration** ([exact.py](checks/exact.py), decimal arithmetic, not part of the proof). The ratio $`v_g(T^*)/(w-g)`$ settles at $`c(2)\approx0.939951`$ and $`c(3)\approx0.994766`$. The $`o(1)`$ in the explicit formula goes to 0 slowly:

| $`w-g`$ | $`T^*`$, $`\beta=2`$ | formula, $`\beta=2`$ | $`T^*`$, $`\beta=3`$ | formula, $`\beta=3`$ |
|---|---|---|---|---|
| $`10^{-5}`$ | 3.068 | 2.620 | 2.413 | 2.240 |
| $`10^{-20}`$ | 4.780 | 4.620 | 3.570 | 3.512 |
| $`10^{-70}`$ | 6.486 | 6.428 | 4.676 | 4.656 |
