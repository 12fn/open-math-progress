# The limit of the integrated error on every network

**Status.** Written by the first AI referee (Anthropic Claude) and checked line by line, and with separate code, by a second AI referee in another session. The sentence under Theorem D on the limit $`sK_f^2k/6`$ was added later. Its proof and its status are in [small-seeds.md](small-seeds.md), 5(g). Not in Lean, and not read by a human. Prior work is in [PRIOR_WORK.md](PRIOR_WORK.md).

"The 2020 paper" is Prasse and Van Mieghem, [*J. Math. Biol.* 81 (2020), 1299–1355](https://doi.org/10.1007/s00285-020-01542-6). Its Assumptions 1 to 3 hold throughout, and $`N\ge2`$.

## What is proved

* **Theorem A.** An exact formula for the limit of the integral in Conjecture 1, on every network, when the seed is a non-vanishing fraction of the steady state.
* **Theorem B.** The conjecture as printed fails on every network, since seeds that stay away from the direction of $`v_\infty`$ keep the integral positive. Outside one special case it fails even for seeds parallel to $`v_\infty`$. The special case is a limiting network with equal cures *and* equal row sums. In all other cases the integral tends to 0 only for seeds that already converge to the steady state. So adding the premise of Theorem 3 on $`\xi(0)`$ does not save the conjecture.
* **Theorem C.** With unequal cures the integral diverges when the seed fraction tends to 0, and the uniform bound (21)–(22) of Theorem 3 of the 2020 paper fails for such seeds.
* **Theorem D (true replacements).** On every network the error averaged over $`[0,T]`$ tends to 0 when $`T/(1+\log(1/c(0)))\to\infty`$. It is $`O(R_0-1)`$ when $`T`$ is the time to come within a fixed small relative distance of the steady state and the seed starts further away than that. The integral of the *squared* normalised error tends to 0 exactly when $`|\xi(0)|/|v_\infty|\to0`$, provided $`(R_0-1)(1+\log(1/c(0)))^2\to0`$. For unequal cures this proviso cannot be weakened to boundedness.

## Notation

All limits are along a sequence of networks and seeds, whose index we drop, with $`\epsilon=R_0-1\to0^+`$. The product $`y\circ z`$ is taken entry by entry, and $`|\cdot|`$ is the Euclidean norm. $`C`$, $`\gamma`$ and $`t_0`$ are positive constants that depend on the sequence $`(B,S)`$ but not on its index, on $`t`$ or on the seed. They may change from line to line. The symbol $`o(1)`$ is uniform in $`t`$ and in the seed. Statements hold far enough along the sequence.

* $`S=\mathrm{diag}(\delta)`$ holds the curing rates, $`B`$ is the symmetric matrix of infection rates, $`W=S^{-1}B`$, and $`R_0`$ is the largest eigenvalue of $`W`$.
* $`A=B-S`$. The steady state is $`v_\infty=a\,\omega`$ with $`|\omega|=1`$, $`a=|v_\infty|`$. The positive unit principal eigenvector of $`W`$ is $`x_1`$, so $`Ax_1=\epsilon Sx_1`$. The slope in the formula is $`w=\epsilon\,x_1^\top Sx_1=x_1^\top Ax_1`$.
* $`X=v/a=c\,\omega+\zeta`$ with $`\zeta\perp\omega`$. So $`c`$ is the $`c(t)`$ of the 2020 paper and $`\xi=a\zeta`$. Let $`0<c(0)<1`$, $`\psi=c(1-c)`$ and $`\Lambda=\log(c/(1-c))`$. We call $`c(0)`$ the *seed fraction*.
* Formula (20) is $`v_{\rm apx}=q\,v_\infty`$ with $`q'=wq(1-q)`$ and $`q(0)=c(0)`$. Put $`\Lambda_q=\log(q/(1-q))=\Lambda(0)+wt`$.
* The normalised error is $`E=\sqrt{|\zeta|^2+(c-q)^2}`$. Its integral over $`[0,\infty)`$ is $`I`$, the quantity in Conjecture 1.

Limiting data: $`x=\lim x_1`$, $`S^*=\mathrm{diag}(\delta)`$ and $`B^*`$ are the limits, $`M=S^*-B^*`$, $`\Pi=\mathrm{Id}-xx^\top`$, $`G`$ is the pseudo-inverse of $`M`$, and

```math
\begin{aligned}
&s=\sum_i\delta_ix_i^2,\qquad \theta=\sum_i\delta_ix_i^3,\\
&f=\Pi(\delta\circ x),\qquad g=\Pi(\delta\circ x\circ x),\qquad h=\Pi B^*(x\circ x),\\
&\kappa=\frac{|Gg|}{\theta},\qquad K_f=\frac{f^\top Gf}{s^2},\qquad K_g=\frac{(g+h)^\top Gg}{\theta^2}.
\end{aligned}
```

$`M`$ is positive semidefinite with kernel spanned by $`x`$. Indeed $`M=S^{*1/2}(\mathrm{Id}-S^{*-1/2}B^*S^{*-1/2})S^{*1/2}`$, and the largest eigenvalue 1 of the inner matrix is simple. Hence $`G`$ is positive definite on $`x^\perp`$. So $`f=0`$ if and only if $`K_f=0`$, and $`g=0`$ if and only if $`\kappa=0`$.

**(H)** We have $`f=g=0`$ if and only if all $`\delta_i`$ are equal and all row sums of $`B^*`$ are equal. If $`f=0`$ then the $`\delta_i`$ are equal, since $`x>0`$. Then $`g=0`$ gives equal $`x_i`$, and $`B^*x=S^*x`$ gives equal row sums. The converse is immediate. We call this the *homogeneous* case.

## Theorem A

Let $`X(0)\to p\,x+u`$ with $`0<p<1`$ and $`u\perp x`$. Put $`Y(t)=e^{-Mt}u`$ and

```math
\begin{aligned}
J&=\frac1{p\theta}\left[((1-p)g-ph)^\top Gu-\int_0^\infty(x\circ Y)^\top B^*Y\,dt\right],\\
H(q)&=\frac J{1-p}+K_f\log\frac{q(1-p)}{p(1-q)}-K_g\log\frac{1-p}{1-q}.
\end{aligned}
```

Then

```math
\lim I=\int_0^\infty|Y(t)|\,dt+\int_p^1\sqrt{\kappa^2+H(q)^2}\,dq.\qquad\text{(A)}
```

The first term is the fast transient. The second comes from an error of size $`O(R_0-1)`$ that lasts for a time of order $`1/(R_0-1)`$.

**Check.** With unit cures and equal row sums, $`f=g=h=0`$ and (A) is the formula of [proof.md](proof.md), Part III. Two nodes with seed $`(a,0)`$ give $`1/4+1/8=3/8`$.

**Example (stars, unit cures, parallel seed).** Let $`B^*`$ be the star with $`m`$ leaves, scaled, $`S=\mathrm{Id}`$, and let $`v(0)=p\,v_\infty`$ exactly. Then

```math
\lim I=(1-p)\,\frac{\sqrt m-1}{2(\sqrt m+1)}.
```

For the path on three nodes this is $`(1-p)(3-2\sqrt2)/2`$.

*Proof.* The hub has $`x`$-entry $`1/\sqrt2`$ and each leaf $`1/\sqrt{2m}`$. On vectors with equal leaf entries $`B^*`$ has eigenvalues $`1`$ and $`-1`$. Let $`e`$ be the unit eigenvector for $`-1`$. Here $`f=0`$, $`u=0`$, $`g=\Pi(x\circ x)`$ and $`h=\Pi B^*(x\circ x)=-g`$, so $`K_g=0`$ and $`H=0`$. As $`Me=2e`$, we have $`|Gg|=|g|/2`$. Finally $`|g|^2=\sum x_i^4-\theta^2=(1-1/\sqrt m)^2/8`$ and $`\theta=(1+1/\sqrt m)/(2\sqrt2)`$. ∎

## Theorem B

**(i)** If the limiting network is not homogeneous, then for every admissible seed sequence with $`0<c(0)<1`$: $`I\to0`$ if and only if $`c(0)\to1`$, that is, if and only if $`|v(0)-v_\infty|/|v_\infty|\to0`$. If $`c(0)\to0`$ and $`g\ne0`$, then $`\liminf I\ge\kappa>0`$.

**(ii)** If the limiting network is homogeneous and $`c(0)`$ is bounded away from 0, then $`I\to0`$ if and only if $`|\xi(0)|/|v_\infty|\to0`$.

**Not covered.** The case of a homogeneous limiting network with $`c(0)\to0`$ is not covered by (ii). There the answer depends on how the network approaches its limit. If the cures and the row sums are equal along the whole sequence and the seed is parallel, $`I=0`$. If they are equal only in the limit, $`I`$ can diverge for parallel seeds. A proof of the last sentence is in [small-seeds.md](small-seeds.md), section 2, and [CONJECTURES.md](CONJECTURES.md) has numbers.

## Theorem C

Let the limiting cures be unequal and $`c(0)\to0`$. There is $`k>0`$, depending on the sequence $`(B,S)`$, such that for all admissible seeds with $`c(0)\to0`$, far enough along the sequence,

```math
\sup_tE\ \ge\ k\min\{1,\ (R_0-1)\log(1/c(0))\},\qquad
I\ \ge\ k\min\{1/(R_0-1),\ \log(1/c(0))\}\ \to\ \infty .
```

**Consequence for Theorem 3 of the 2020 paper.** Take $`v(0)=c_nv_\infty`$ with $`c_n\to0`$. Then $`\xi(0)=0`$, all hypotheses of Theorem 3 hold with $`s=2`$, and (21)–(22) say $`\sup_tE\le\sigma(R_0-1)`$. Theorem C gives $`\sup_tE/(R_0-1)\to\infty`$. With $`c(0)`$ bounded away from 0 the estimates below agree with (22). The scope of Theorem 3, the step in its proof, a much shorter argument and a repair are in [small-seeds.md](small-seeds.md).

## Theorem D

**(i)** $`I\le C(1+\log(1/c(0)))`$ for every admissible seed with $`0<c(0)<1`$. Hence $`\frac1T\int_0^TE\,dt\to0`$ whenever $`T/(1+\log(1/c(0)))\to\infty`$. In particular let $`T`$ be the first time at which $`|v_i/v_{\infty,i}-1|\le\eta`$ for all $`i`$, with $`\eta<1/2`$ fixed and $`c(0)\le1-2\eta`$. Then $`\frac1T\int_0^TE\,dt=O(R_0-1)`$.

**(ii)** If $`(R_0-1)(1+\log(1/c(0)))^2\to0`$, then $`\int_0^\infty E^2\,dt\to0`$ if and only if $`|\xi(0)|/|v_\infty|\to0`$.

For unequal cures the condition in (ii) cannot be weakened to boundedness. By the proof of Theorem C, $`E\ge k\epsilon\log(1/c(0))`$ on a time window of length $`2/w`$ when $`\epsilon\log(1/c(0))\le1`$. So the integral of $`E^2`$ is at least a constant times $`\epsilon\log^2(1/c(0))`$. If $`\epsilon\log^2(1/c(0))\to k`$ with $`0<k<\infty`$, the integral tends to $`sK_f^2k/6`$, see [small-seeds.md](small-seeds.md), 5(g).

**The statistic in Section 6 of the 2020 paper** is a componentwise version of the average in (i). The paper stops averaging at the absolute tolerance $`|v_i-v_{\infty,i}|\le0.01`$, while part (i) uses a relative tolerance. For the range where $`v_\infty`$ is well above 0.01 the two are comparable. With a relative tolerance the averaging time grows like $`1/(R_0-1)`$, so a linear decrease of the average is what one expects when $`I`$ tends to a *positive* constant.

## Proofs

### Step 0. The steady state

$`A\omega=a\,\omega\circ B\omega`$. The numbers $`a`$ are bounded. At a limit point $`(a^*,\omega^*)`$ with $`a^*>0`$, pairing with $`x`$ gives $`\sum x_i\omega^*_i(B^*\omega^*)_i=0`$. So $`\omega^*\circ B^*\omega^*=0`$, hence $`A^*\omega^*=0`$ and $`\omega^*=x>0`$. This contradicts $`B^*x=S^*x>0`$. So $`a\to0`$ and $`\omega\to x`$. Pairing with $`x_1`$ gives $`\epsilon x_1^\top S\omega=a\,x_1^\top(\omega\circ B\omega)`$, so

```math
a/\epsilon\to s/\theta.\qquad\text{(1)}
```

Let $`e=\omega-x_1`$. Then $`Ae=a\,\omega\circ B\omega-\epsilon Sx_1=O(\epsilon)`$ and $`e^\top x_1=-|e|^2/2`$. $`A`$ is uniformly invertible on $`x_1^\perp`$ up to an error $`O(\epsilon)`$, so $`e=O(\epsilon)`$. Divide by $`\epsilon`$. Every limit $`\eta`$ of $`e/\epsilon`$ satisfies $`x^\top\eta=0`$ and $`-M\eta=(s/\theta)\,\delta\circ x\circ x-\delta\circ x=(s/\theta)g-f`$, where the $`x`$ components cancel. So $`\eta=G(f-(s/\theta)g)`$.

Put $`\theta_n=\omega^\top(\omega\circ B\omega)\to\theta`$, so $`a\theta_n=\omega^\top A\omega`$. Then $`a\theta_n-w=2e^\top Ax_1+e^\top Ae=2\epsilon e^\top Sx_1+e^\top Ae`$, which gives

```math
a\theta_n-w=\epsilon^2(\rho+o(1)),\qquad
\rho=2\eta^\top f-\eta^\top M\eta=f^\top Gf-(s/\theta)^2g^\top Gg.\qquad\text{(2)}
```

### Step 1. Equations and a priori bounds

Let $`Q=\mathrm{Id}-\omega\omega^\top`$, $`g_n=Q(\omega\circ B\omega)\to g`$ and $`h_n=QB(\omega\circ\omega)\to h`$. Projecting $`X'=AX-a\,X\circ BX`$ gives

```math
\begin{aligned}
\zeta'&=QAQ\zeta+a\psi g_n-a\,c\,Q(\omega\circ B\zeta+\zeta\circ B\omega)-a\,Q(\zeta\circ B\zeta),&&\text{(3)}\\
c'&=a\theta_n\psi+aF,\qquad F=(1-c)g_n^\top\zeta-c\,h_n^\top\zeta-(\omega\circ\zeta)^\top B\zeta.&&\text{(4)}
\end{aligned}
```

The box $`0\le X\le\omega`$ is invariant (Lemma 1 of the 2020 paper; [proof.md](proof.md), Part IV). From $`X\ge0`$ and $`\omega^\top X=c`$ we get $`|X|\le Cc`$. From $`\omega-X\ge0`$ and $`\omega^\top(\omega-X)=1-c`$ we get $`|\omega-X|\le C(1-c)`$. Projecting off $`\omega`$,

```math
|\zeta|\le C\min(c,1-c)\le2C\psi.\qquad\text{(5)}
```

By uniqueness $`0<c<1`$ for all $`t`$. From (4), $`|F|\le C|\zeta|`$, so $`\Lambda'=a\theta_n+aF/\psi`$ is $`O(a)`$, and $`(\log\psi)'=(1-2c)\Lambda'`$. Hence

```math
\psi(\tau)\le e^{Ca|t-\tau|}\psi(t).\qquad\text{(6)}
```

$`QAQ`$ converges to $`-M`$ and is at most $`-2\gamma`$ on $`\omega^\perp`$. By (3), $`|\zeta|'\le-\frac32\gamma|\zeta|+Ca\psi`$. With (6),

```math
|\zeta(t)|\le Ce^{-\gamma t}|\zeta(0)|+Ca\psi(t).\qquad\text{(7)}
```

By (5) and (6), $`|\zeta(0)|\le Ce^{Cat}\psi(t)`$, so

```math
|F|/\psi\le C(e^{-\gamma t/2}+a).\qquad\text{(8)}
```

Integrate $`\Lambda'-\Lambda_q'=a\theta_n-w+aF/\psi`$ and use (2). This gives

```math
|\Lambda-\Lambda_q|\le C\epsilon(1+\epsilon t).\qquad\text{(9)}
```

Also, for a constant $`t_0`$, $`\Lambda'\ge w/2`$ for $`t\ge t_0`$. Since $`c'=\psi\Lambda'`$,

```math
a\int_0^\infty\psi\,dt\le C(1-c(0))\le C.\qquad\text{(10)}
```

On $`[0,t_0]`$ use $`\psi\le C(1-c(0))`$, which follows from $`\Lambda'=O(a)`$. Afterwards $`\psi\le2c'/w`$.

**A uniform expansion.** Solve (3) by variation of constants. By (7) and (5) the last two terms at time $`\tau`$ are at most $`Ca\psi(e^{-\gamma\tau/2}+a)`$. In the source $`a\psi(\tau)g_n`$ replace $`\psi(\tau)`$ by $`\psi(t)`$. By (6) the error is $`O(a^2\psi(t))`$. Therefore

```math
\begin{aligned}
\zeta(t)&=a\psi(t)(Gg+o(1))+O(e^{-\gamma t/2})\psi(t),&&\text{(11)}\\
F/\psi&=a\left[(1-c)g^\top Gg-c\,h^\top Gg\right]+o(a)+O(e^{-\gamma t/2}).&&\text{(12)}
\end{aligned}
```

By (1), (2), (12) and $`\rho+(s/\theta)^2g^\top Gg=f^\top Gf=s^2K_f`$,

```math
\Lambda-\Lambda_q=\epsilon s(K_f+o(1))\,wt-\epsilon sK_g\,w\int_0^tc\,dr+O(\epsilon).\qquad\text{(13)}
```

### Step 2. Theorem A

Let $`T=\epsilon^{-1/2}`$.

*On $`[0,T]`$.* By (9), $`\int|c-q|\le C\epsilon T(1+\epsilon T)\to0`$. For fixed $`t`$, $`\zeta(t)\to Y(t)`$ by (3). By (7), $`|\zeta|\le Ce^{-\gamma t}+Ca`$, and $`aT\to0`$. So $`\int_0^TE\to\int_0^\infty|Y|`$ by dominated convergence.

*On $`[T,\infty)`$.* Use $`\tau=wt`$, so the contribution is the integral of $`E/w`$ in $`\tau`$. Fix $`\tau>0`$. By (9), $`c\to q(\tau)`$, where $`q`$ now denotes the logistic function with $`q'=q(1-q)`$ and $`q(0)=p`$. By (11) and $`a/w\to1/\theta`$,

```math
\zeta/w\to q(1-q)\,Gg/\theta.\qquad\text{(14)}
```

Next, $`(\Lambda-\Lambda_q)/w=\frac{a\theta_n-w}{w^2}\tau+\frac aw\int_0^tF/\psi`$. The first term tends to $`\rho\tau/s^2`$. In the second, split at $`T`$. On $`[0,T]`$, by (8), dominated convergence and $`c\to p`$, the limit is

```math
\frac1\theta\int_0^\infty\frac{((1-p)g-ph)^\top Y-(x\circ Y)^\top B^*Y}{p(1-p)}\,dt=\frac J{1-p},
```

since $`\int Y=Gu`$. On $`[T,t]`$, by (12), the limit is $`\theta^{-2}\int_0^\tau[(1-q)g^\top Gg-q\,h^\top Gg]\,d\tau'`$. Add these and use $`\rho/s^2=K_f-g^\top Gg/\theta^2`$:

```math
\frac{\Lambda-\Lambda_q}w\to\frac J{1-p}+K_f\tau-K_g\int_0^\tau q\,d\tau'=H(q(\tau)),\qquad\text{(15)}
```

because $`\tau=\log\frac{q(1-p)}{p(1-q)}`$ and $`\int_0^\tau q=\log\frac{1-p}{1-q}`$. So $`(c-q)/w\to q(1-q)H(q)`$.

*Domination.* By (9), both log-odds are at least $`\Lambda(0)+\tau/2-C`$. Let $`\varsigma(y)=1/(1+e^{-y})`$ be the logistic function. The mean value theorem and $`\varsigma'(y)\le e^{-y}`$ give $`|c-q|/w\le C_p(1+\tau)e^{-\tau/2}`$. By (7), $`|\zeta|/w\le(C/w)e^{-\gamma t}+C\psi`$. The first part has $`t`$-integral over $`[T,\infty)`$ tending to 0, and $`\psi\le C_pe^{-\tau/2}`$. Thus the contribution tends to $`\int_0^\infty q(1-q)\sqrt{\kappa^2+H^2}\,d\tau=\int_p^1\sqrt{\kappa^2+H(q)^2}\,dq`$. ∎

### Step 3. Theorem D

**(i)** By (7) and (10), $`\int|\zeta|\le C`$. By (9), $`\Lambda`$ and $`\Lambda_q`$ both lie between $`\Lambda(0)+(1-C\epsilon)\tau-C\epsilon`$ and $`\Lambda(0)+(1+C\epsilon)\tau+C\epsilon`$. Since $`\int_0^\infty(1-\varsigma(y+k\tau))\,d\tau=k^{-1}\log(1+e^{-y})`$, the area between the two bounding curves in $`\tau`$ is at most $`C\epsilon(1+\log(1/c(0)))`$. Divide by $`w`$. For the time $`T`$ in the statement, $`c=\sum\omega_i^2(v_i/v_{\infty,i})\ge1-\eta`$ at $`T`$, while $`c(0)\le1-2\eta`$ and $`\Lambda'\le C\epsilon`$. So $`T\ge C_\eta^{-1}(1+\log(1/c(0)))/\epsilon`$.

**(ii)** Since $`\varsigma'(y)\le e^{-|y|}`$, (9) gives $`\sup|c-q|\le C\epsilon(1+\log(1/c(0)))`$. If $`\epsilon\log(1/c(0))`$ is not small, use $`|c-q|\le1`$. With (i), $`\int(c-q)^2\le C\epsilon(1+\log(1/c(0)))^2\to0`$. By (7) and (10), $`\int|\zeta|^2\le C|\zeta(0)|^2+Ca`$. This proves "if". Conversely $`|\zeta'|\le C`$, so $`\int E^2\ge|\zeta(0)|^3/(3C)`$. ∎

### Step 4. Theorem C

Let $`c(0)\to0`$, $`K_f>0`$, $`\ell=\log(1/c(0))`$, and take $`t`$ with $`|wt-\ell|\le1`$. Then $`\Lambda_q(t)=wt-\ell+o(1)`$ lies in $`[-1-o(1),1+o(1)]`$. If $`\Lambda(t)>2`$, then $`\Lambda-\Lambda_q\ge1/2`$. If $`\Lambda(t)\le2`$, then $`\Lambda'\ge w/2`$ after $`t_0`$ gives $`c(r)\le e^{2-w(t-r)/2}`$ for $`r\ge t_0`$. So $`w\int_0^tc\le C`$, and (13) gives $`\Lambda-\Lambda_q\ge\epsilon s(K_f-o(1))(\ell-1)-C\epsilon`$. As $`\ell\to\infty`$, in both cases $`\Lambda-\Lambda_q\ge k'\min(1,\epsilon\ell)`$. The derivative $`\varsigma'`$ is bounded below on $`[-2,2]`$, so $`E\ge c-q\ge k\min(1,\epsilon\ell)`$ on this window. Its length is $`2/w`$. ∎

### Step 5. Theorem B

*If $`c(0)\to1`$, then $`I\to0`$.* By (5), (7) and (10), $`\int|\zeta|\le C(1-c(0))`$. By (9) and $`\varsigma'(y)\le e^{-y}`$, $`|c-q|\le C\epsilon(1+\tau)e^{-\tau/2}(1-c(0))/c(0)`$, with integral at most $`C(1-c(0))/c(0)`$. The equivalence with $`|X(0)-\omega|\to0`$ is $`1-c(0)\le|\omega-X(0)|\le C(1-c(0))`$.

*(i), only if.* Otherwise pass to a subsequence with $`X(0)\to p\,x+u`$, $`p<1`$, along which $`I\to0`$.

* If $`p>0`$, (A) forces $`\kappa=0`$, $`H=0`$ on $`(p,1)`$, and $`u=0`$. Then $`g=0`$, $`J=0`$ and $`K_g=0`$, so $`K_f=0`$ and $`f=0`$. This is the homogeneous case, excluded by (H).
* If $`p=0`$ and $`g\ne0`$, then by (11), for $`t\ge T=\epsilon^{-1/2}`$, $`|\zeta|\ge a\psi(|Gg|-o(1))`$. There $`\Lambda'=a\theta(1+o(1))`$ by (8), so $`a\int_T^\infty\psi=(1-c(T))(1+o(1))/\theta`$, and $`c(T)\to0`$. Hence $`\liminf I\ge\kappa`$.
* If $`p=0`$ and $`g=0`$, then $`f\ne0`$ and Theorem C applies.

*(ii)* Pass to subsequences. If $`p=1`$, then $`I\to0`$, and $`\zeta(0)\to0`$ by (5). If $`p<1`$, then $`\kappa=K_f=0`$ and $`K_g=0`$, so by (A) the limit is $`\int|Y|+|J|`$. It is positive if $`u\ne0`$ and zero if $`u=0`$. ∎

## Numerical confirmation

Two programs by two referees integrate the original equations. Values at $`R_0-1=10^{-4}`$ and the formula:

| Network and seed | Integral | Formula (A) | Referee |
|---|---|---|---|
| Path on 3 nodes, unit cures, $`v(0)=0.3v_\infty`$ | 0.060051 | 0.060051 | first |
| Star with 5 leaves, unit cures, $`v(0)=0.3v_\infty`$ | 0.133688 | 0.133688 | first |
| Two nodes, cures (1, 2), $`v(0)=0.3v_\infty`$ | 0.046568 | 0.046572 | first |
| Triangle with a tail, random cures and seed | 0.695574 | 0.695935 | first |
| Weighted path, cures (1, 1.7, 0.6), general seed | 0.30968 | 0.30971 | second |
| Same network, $`v(0)=0.3v_\infty`$ | 0.239373 | 0.239387 | second |
| Weighted path, equal cures, $`v(0)=0.3v_\infty`$ | 0.097630 | 0.097630 | second |
| 5-cycle, equal cures, $`v(0)=0.3v_\infty`$ | 0 | 0 | second |

The differences shrink in proportion to $`R_0-1`$. More cases, and the tests of Theorems C and D, are in [audit-opus/](audit-opus/). Numbers for small seeds are in [small-seeds.md](small-seeds.md).
