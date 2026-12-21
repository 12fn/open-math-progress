# Sharp loss against the realized prophet at large capacity

## 1. Statement and finite input

Consider any finite list of independent rewards, each equal to a known nonnegative weight with a known probability and zero otherwise. The order is fixed and known. On seeing each realization the decision maker may collect it irrevocably, collecting at most $k$ in total. Let $\rho_k$ be the infimum of the optimal adaptive expected return divided by the expectation of the sum of the $k$ largest realizations (pad with zeros and require a positive denominator).

**Theorem.** Let $W$ be standard Brownian motion from zero. Then
\[
 \lim_{k\to\infty}\sqrt{k}\,(\rho_k^{-1}-1)
 =\lim_{k\to\infty}\sqrt{k}\,(1-\rho_k)
 = c_*:=\sup_{0\le\tau\le 1,\ \mathbb E\tau>0}
 \frac{\mathbb E[W_1^+\,\mathbf{1}_{\{\tau=1\}}]}{\mathbb E\tau},        \tag{1}
\]
where the supremum uses stopping times for the natural Brownian filtration. Sections 2–5 prove the limits. Section 6 also gives the error $O(k^{-1/4}(\log k)^{3/4})$ in either scaled limit and an arbitrary-accuracy algorithm for $c_*$. Sections 7–9 certify $0.648014<c_*<0.648348$. Section 10 gives a second convergent algorithm based on simple random walks.

We use the [supplied all-capacity theorem](base/proof.md) §§1–6, including its [finite Bernoulli reduction](base/base/proof.md) §§1–6. In detail, take $k\ge2$, $m=k-1$, $C=1/\rho_k$, $\lambda=C-1$. For a rate-one Poisson process $N$ put
\[
 g(s)=\Pr(N(s)\ge k),\qquad d(s)=\mathbb E(k-N(s))^+ .
\]
These are deterministic functions. By equation (2) of the all-capacity proof and its root formula in §6 with empty prefix,
\[
 v_0=d,\quad v_j(s)=\int_0^\infty e^{-u}
 [v_{j-1}(s+u)-g(s+u)-\lambda]^+du,\qquad v_m(0)=\lambda .
\]
Indeed $U_m(0)=Cm-k+v_m(0)$ and $k+1-kC+U_m(0)=0$. This is the only finite extremal input. In particular its sharpness already concerns finite weighted Bernoulli lists, allowing a limiting sequence of lists for each $k$. To see explicitly how sharpness transfers, the supplied reduction approximates the minimizing Poisson blocks by finite binomials and realizes their count ratios in the limit of a rare last prize. For each $k$ choose such a list within $1/k$ of $\rho_k$. Then the scaled loss on these lists differs from $\sqrt k(1-\rho_k)$ by at most $1/\sqrt k$. All lists have ratio at least $\rho_k$.

Write $S_i$ for the successive arrival times, with $S_0=0$. Starting at $i=1$, see $S_i$ and either refuse and terminate, or accept and proceed, terminating on acceptance of $m$. Use decisions measurable in the times so far. Let $L$ be the number accepted, $A=\{L=m\}$, and $T$ the number observed. Put
\[
 X=\mathbf{1}_A d(S_m)-\sum_{i=1}^{L}g(S_i),\qquad
 Q=1+\mathbb E L=\mathbb E T+\Pr(A).
\]
Then
\[
 \lambda=\max\frac{\mathbb E X}{Q}.                              \tag{2}
\]
In fact $v_m(0)$ maximizes $\mathbb E(X-\lambda L)$ by conditioning on the first exponential wait and using backward induction. The positive part implements refusal and choosing a maximizing branch is measurable. Subtract $\lambda$ and divide by $Q$. In particular
\[
 1\le\mathbb E T\le Q,\qquad m\Pr(A)\le\mathbb E T.                 \tag{3}
\]
It is $T$, including the refusal when present, that is a stopping time for the observations. We use all $m$ random times on the probability space even when only a prefix is observed.

## 2. A terminal approximation

Use $a=\lceil k^{2/3}\rceil$, $b=k^{5/12}$ throughout for sufficiently large $k$. Call a sequence of exceptional events negligible if its probabilities are $O_D(k^{-D})$ for every fixed $D>0$. Any variable with second moment bounded by a polynomial contributes $O_D(k^{-D})$ in absolute expectation on such events, by Cauchy–Schwarz with a larger exponent.

Outside one negligible event common to every rule, we have
\[
 \left|d(S_m)-\sum_{i=1}^m g(S_i)-(k-S_m)\right|\le 3b,\qquad
 \sum_{i=1}^{m-2a}g(S_i)\le k e^{-a^2/(3k)}.                    \tag{4}
\]
For the details, sums of $n$ centered independent copies of a variable with all moments have absolute moments of order $2p$ bounded by $C_p n^p$ for integer $p\ge1$. Expand the power, discard terms with a singleton index by centering, and bound each remaining expectation by the absolute $2p$ moment using Hölder. There are at most $p$ distinct indices. Thus for the exponential waits we may impose $|S_j-j|\le a/2$ at $j=m,m-2a$ off a negligible event by Markov's inequality with arbitrarily large $p$. In particular $S_m\in[k-a,k+a]$, $S_{m-2a}\le k-a$. The exponential moment of a Poisson variable gives $g(k-a)\le \exp(k\log(1-a/k)+a)\le e^{-a^2/(2k)}$ by testing with $\log(k/(k-a))$. This proves the second assertion.

On $[l,r]=[k-a,k+a]$, put $M(u)=N(u)-N(l)-(u-l)$. At all integer points its modulus is at most $b-1$ except with negligible probability, by the same moment argument applied to centered Poisson unit increments and a union bound over $2a+1$ points. Monotonicity of $N$ gives $\sup|M|\le b$ there. Since $d'=g-1$ by differentiation of the finite Poisson sum and $d(0)=k$,
\[
 d(s)-\int_0^s g(u)\,du=k-s .
\]
Up to $l$ the sum and integral on the completed path are each at most $k g(l)$. Over $(l,S_m]$ the sum minus the integral is $\int_{(l,S_m]}g\,dM$, of modulus at most $2b$ by integration by parts, as $g$ is increasing and bounded by one. This proves (4). All expressions in (4) have polynomial second moments even without the event restriction.

## 3. Embedding the observations

On a Brownian motion $B$ started at zero let
\[
 H=\inf\{t\ge0:B_t-\min_{0\le s\le t}B_s=1\}.
\]
Then $H$ has all moments, $B_H$ has law $1-\operatorname{Exp}(1)$, and $\mathbb E H=1$.

Indeed a Brownian increment at least one on any unit interval ensures the rise has occurred by that interval's end. Thus $H$ has a geometric tail at integer times. To compute the law of the depth $-\min_{s\le H} B_s$, partition the descent to $-x$ into $n$ equal steps of size $z=x/n<1$ for any $x>0$. From each new descending level, until hitting the next, the moving upper barrier is between $1-z$ and $1$ above that level. The probability of reaching the next level first is between $1-z$ and $1/(1+z)$, by the two fixed-barrier exit probabilities (stop the bounded martingale in the interval). By strong Markov at the level hits the probability of depth at least $x$ is between $(1-z)^n$ and $(1+z)^{-n}$, both tending to $e^{-x}$. Continuity gives the stated law of $B_H$. Optional sampling for $B_t^2-t$ at $H\wedge n$ now gives $\mathbb E H=\mathbb E B_H^2=1$, since the stopped position is bounded in modulus by one plus the final depth.

Iterate on the fresh Brownian increments after each such stop. Write $H_i$ for the durations and $R_i=\sum_{j\le i}H_j$ with $R_0=0$. Strong Markov gives independent pairs of duration and displacement with the law just proved. Taking the waits to be one minus the respective displacements realizes the arrival law and gives
\[
                         B_{R_i}=i-S_i .
\]
The time $R_T$ is a Brownian stopping time, since $\{T=i\}$ is known at $R_i$. Also $\mathbb E R_T=\mathbb E T$ by summing $\mathbb E[H_i\mathbf{1}_{\{T\ge i\}}]$ and using independence from the past at $R_{i-1}$. No independence between duration and displacement within a pair is used.

## 4. Uniform upper bound

By optional sampling and Cauchy–Schwarz, the numerator in (1) is at most $(\mathbb E W_\tau^2\Pr(\tau=1))^{1/2}\le\mathbb E\tau$. Taking $\tau=1$ also gives $1/\sqrt{2\pi}\le c_*\le1$. By Brownian scaling, for any stopping time $\sigma\le h$,
\[
 \mathbb E[B_h^+\mathbf{1}_{\{\sigma=h\}}]\le c_*\mathbb E\sigma/\sqrt h.     \tag{5}
\]

Take the deterministic horizon $h=m-a$ and $\sigma=R_T\wedge h$. Outside a negligible event $|R_m-m|\le a/2$ by the moment estimate of §2. We may also require
\[
              \sup_{h\le t\le h+2a}|B_t-B_h|\le b
\]
by the Brownian reflection bound $4\Pr(B_{2a}>b)$ and the Gaussian tail. Thus on $A$ off the combined exceptions we have $\sigma=h$, and $k-S_m=1+B_{R_m}\le1+B_h+b$. On $A^c$ we have $X\le0$. Hence by (4), $|X|\le k$, and (5),
\[
 \mathbb E X\le \frac{c_*}{\sqrt h}\mathbb E T+(1+4b)\Pr(A)+O(k^{-2}).
\]
The bound is uniform. Dividing by $Q$ and multiplying by $\sqrt k$, (3) gives
\[
 \sqrt k\,(\rho_k^{-1}-1)
 \le c_* \sqrt{k/h}+\frac{(1+4b)\sqrt k}{m}+O(k^{-3/2}).         \tag{6}
\]
This also covers rules of bounded expected length. In particular the limsup is at most $c_*$.

## 5. Attaining the lower bound in the limit

For any finite deterministic grid $0=t_0<t_1<\cdots<t_n=1$, grid stopping may use the full past at each grid time. For a cost $c\ge0$ its maximum expected terminal reward minus $c$ times duration, with stopping allowed at zero, is $V_0(0)$ where
\[
 V_n(x)=x^+,\qquad
 V_i(x)=\left[\mathbb E V_{i+1}(x+\sqrt{t_{i+1}-t_i}\,Z)
                    -c(t_{i+1}-t_i)\right]^+,\qquad Z\sim N(0,1).      \tag{7}
\]
This follows by backward conditioning, since each next increment is independent of the entire past. The functions are increasing in the weak sense, convex and 1-Lipschitz by induction. Choose to continue exactly on strict positivity of the expression before the positive part. This is an upper interval, possibly empty or full. At positive decision times its boundary has probability zero by the Gaussian density.

Fix $0<c<c_*$. Some stopping time has strictly positive net expectation at cost $c$. Rounding up to a sufficiently fine uniform grid still gives positive net expectation, since it preserves completed paths, can only add nonnegative reward and increases the cost by at most $c$ times the mesh. Thus (7) gives a rule with positive net expectation continuing at zero. Denote its stopping time by $\tau$.

For $0<i<n$ use indices $j_i=\lfloor kt_i\rfloor$. These precede $j_*=m-2a$ for all sufficiently large $k$. Accept until a decision, applying the same continuation intervals at $j_i$ to $(j_i-S_{j_i})/\sqrt k$, with acceptance through that observed index even if quitting (then refuse the next). If still live at $j_*$, finish exactly when $(j_*-S_{j_*})/\sqrt k>0$, otherwise refuse the next. The latter decision costs asymptotically no fraction of the horizon.

The centered variables at these indices and $m$, scaled by $\sqrt k$, converge jointly in law to the Brownian grid values at the interior times and the pair $(W_1,W_1)$. Indeed the disjoint blocks through $j_*$ obey the classical central limit theorem independently, with block lengths divided by $k$ tending to the grid spacings. The last centered block divided by $\sqrt k$ tends to zero in $L^2$ by its variance $2a/k$. The zero-probability boundary observation, also for $W_1=0$, gives
\[
 Q/k\longrightarrow\mathbb E\tau,\qquad
 \mathbb E[\mathbf{1}_A(k-S_m)/\sqrt k]\longrightarrow
                  \mathbb E[\mathbf{1}_{\{\tau=1\}} W_1^+].
\]
For the first convergence use boundedness and that $j_*/k$ and $m/k$ both tend to one. For the second, uniform integrability follows from $\mathbb E(k-S_m)^2=m+1$. By (4) the same second limit holds for $\mathbb E X/\sqrt k$, since every abandonment has $L\le j_*$. The ratio of the two limits is strictly above $c$. Equation (2) and $c\uparrow c_*$ give the matching liminf. Finally $\rho_k\to1$ by (6), proving both limits in (1).

## 6. From an additive error to an upper bound for the ratio

Write $V(c)$ for the supremum in continuous time of expected terminal reward minus $c\mathbb E\tau$, including $\tau=0$. In particular $V(c)>0$ if and only if $c<c_*$. Just finding $V(c)$ small does not by itself rule out a large ratio on short rules.

**Lemma.** Suppose $c>0$, $V(c)\le e$, $0<r<1$, $z>0$, and
\[
                    e(z^{-2}+r^{-1})\le c .
\]
Then
\[
                    c_*\le c/\sqrt{1-r}+z.                       \tag{8}
\]

**Proof.** Work with payoff $(W_1-z)^+$ on completion and rate $c'=c/\sqrt{1-r}$. Fix any rule $\tau$ and let $\eta$ be the first hit of $z$ by $W$ capped at $r$. At $\eta$, the shifted position $W_\eta-z$ is nonpositive, and the remaining horizon $s=1-\eta$ is in $[1-r,1]$. Conditional on the past the optimal further net expectation is at most
$\sqrt s\, V(c'\sqrt s)\le e$ by strong Markov, increasing payoff in the starting position, scaling and $c'\sqrt s\ge c$. To see that this applies even to a rule depending on the past, on $\{\tau\ge\eta\}$ round the future stopping time up on the grid $\eta+js/n$, $0\le j\le n$. Conditional backward induction as in (7) applies since the grid spacings are known at $\eta$ and the future process is fresh. The original net payoff in conditional expectation is at most this bound plus $c'/n$. Let $n\to\infty$.

Put $u=\tau\wedge\eta$. The event $\{\tau\ge\eta\}$ is known at $\eta$, and on it either $W_u=z$ or $u=r$. Its probability is at most $\mathbb E W_u^2/z^2+\mathbb E u/r=(z^{-2}+r^{-1})\mathbb E u$. The total shifted net expectation is therefore at most $-c'\mathbb E u+e\Pr(\tau\ge\eta)\le0$. Undoing the shift adds at most $z\Pr(\tau=1)\le z\mathbb E\tau$ to expected reward, proving (8). $\square$

### Quantitative version of the limits

We give a second lower bound argument, using the embedding in reverse. It proves that both scaled limits in (1) have error
\[
                       O(k^{-1/4}(\log k)^{3/4}).
\]
For this subsection use
\[
 a=\lceil A_0\sqrt{k\log k}\rceil,\qquad b=B_0\sqrt{a\log k}
\]
with sufficiently large fixed constants. Use exceptions of probability $O(k^{-10})$ throughout this subsection in place of negligible events.

To justify the change, each centered variable used in the concentration arguments of §§2–4 (exponential wait, Poisson unit increment, duration $H$) has exponential moments near zero by its law or the geometric tail. For a common $K>0$ each log moment generating function is bounded by $K t^2$ for all sufficiently small $|t|$, by two derivatives at zero and centering. For any sum of at most $n$ independent copies of one such variable, testing at $\pm x/(2Kn)$ for $x=o(n)$ gives the two-sided bound $2\exp(-x^2/(4Kn))$. Use $(n,x)=(k,a/2)$ for waits and durations and $(2a,b-1)$ for the Poisson union bound. Choose $A_0$ large enough for the former bound to be $O(k^{-12})$ and for $k e^{-a^2/(3k)}\le k^{-10}$, then $B_0$ large enough for the latter bound to be $O(k^{-12})$ and the Brownian reflection estimate over a window of length $5a$ to be $O(k^{-12})$. This proves (4) and (6) with the new cutoffs and the stated exceptional probability (in (6) the horizon is still $m-a$). It gives the desired upper rate.

For the lower rate use the earlier horizon $h=m-4a$ and let $\tau\le h$ be **any** Brownian stopping time. Observe the embedded arrivals until the first $i$ with $R_i\ge\tau$, capped at $j_*=m-2a$. At this index, accept and finish all the way to $m$ if $R_i\ge h$, $\tau=h$ and $B_h>0$. Otherwise refuse at this index. These decisions are measurable at the observation times $R_i$. While this construction uses the entire stopped Brownian past, fresh waits after $R_i$ are independent of that past by strong Markov. Conditioning backwards exactly as in §1 thus gives $\mathbb E X\le\lambda Q$ even with this information.

Off the exceptional events we can require
\[
 R_{j_*}\ge h,\quad h\le R_m\le h+5a,\quad
 \sup_{h\le t\le h+5a}|B_t-B_h|\le b,
\]
by the estimates just given. On this event completion occurs exactly when $\tau=h$ and $B_h>0$. On completion within this event, $k-S_m=1+B_{R_m}\ge B_h-b$. On abandoned paths $L\le j_*$ so (4) also controls their costs. By Cauchy–Schwarz on the exceptions (use $|X|\le k$ and $\mathbb E B_h^2=h$),
\[
 \mathbb E[B_h^+\mathbf{1}_{\{\tau=h\}}]\le
               \mathbb E X+4b\Pr(\tau=h)+O(k^{-4}).
\]
If the rule refuses, $R_T\le \tau+\max_{i\le m}H_i$, including when it gets to the cap before $\tau$. If it completes, $\tau=h$ and $R_T=R_m$. Since the expected maximum is $O(\log k)$ by integrating the union bound on the geometric tails, and $\mathbb E R_m^2=O(k^2)$, we have
\[
 Q=\mathbb E R_T+\Pr(A)\le
       \mathbb E\tau+O(\log k)+(5a+1)\Pr(\tau=h).
\]
Here the identity for $\mathbb E R_T$ uses the same past independence as in §3. Putting the estimates together, using $\Pr(\tau=h)\le\mathbb E\tau/h$ and scaling to unit time gives
\[
 V(c_k)=O((\log k)/k),\qquad
 c_k=\lambda\sqrt h+\frac{4b+(5a+1)\lambda}{\sqrt h}.
\]
Indeed the leftover additive error before scaling is $O(\lambda\log k+k^{-4})$, uniformly in $\tau$, and $\lambda=O(1/\sqrt k)$ by (6). Every unit-horizon rule is covered by scaling. Now $c_k$ stays bounded above and away from zero by the already proved limit (or use $V(c_k)\ge1/\sqrt{2\pi}-c_k$). Apply (8) with $z=r=k^{-1/4}$, for which the required inequality holds for all large $k$. This gives $c_*\le\lambda\sqrt k+O(k^{-1/4}(\log k)^{3/4})$. The two scaled losses differ by $\sqrt k\,\lambda^2/(1+\lambda)=O(k^{-1/2})$, completing the rate proof.

### An arbitrary-accuracy algorithm

The following algorithm has an a priori error bound independent of the faster certification below. Take $n$ an even square at least 100. On the uniform grid of $n$ steps let $G(c)$ be the initial value $V_0(0)$ in (7). Rounding up as in §5 gives
\[
                      G(c)\le V(c)\le G(c)+c/n.                  \tag{9}
\]
At costs $c=1/4,1/4+1/n,\ldots,1$, enclose $G(c)$ in intervals of width at most $1/n$. Take the first $c$ with upper endpoint at most $2/n$. This exists by $V(1)=0$ and is above $1/4$ by waiting to one. At the preceding cost the upper endpoint exceeds $2/n$, so $G$ is positive by the width bound. Apply (8) with $e=3/n$, $r=25/n$, $z=5/\sqrt n$ (the product on the left is $6/25$). Thus
\[
       c-1/n<c_*\le c/(1-25/n)+5/\sqrt n.                        \tag{10}
\]
Both endpoints are rational and the width tends effectively to zero.

For a wholly finite implementation of the enclosure subroutine, clip each $Z$ at $\pm H$ and round to multiples of $1/H$, where $H=8n^2$. The mean absolute change is at most $2/H$ by the second moment. Replace the resulting finite probabilities by rational probabilities with sum of absolute errors at most $1/(4H n^2)$. This is effective by integrating the Taylor series for the normal density on finite intervals with the exponential Taylor remainder, using symmetry for tails, rounding probabilities down sufficiently accurately and assigning the missing mass to one site. For example, with $p$ sites, lower bounds each within $1/(8pH n^2)$ suffice. The normalizing constant can be evaluated as in §9 to any desired precision. The resulting rational recursion has a finite tree with rational states. At a single step applied to the exact next value, the error is at most $2/H+H/(4H n^2)$ by the Lipschitz property, subtracting its value at the current position for the probability change. The positive part and averaging propagate prior uniform error with factor at most one. Thus the error is at most $1/(2n)$ in total, as required.

## 7. Faster certification with a graded grid

The following refinements give a practical interval. We use an even integer $M$, an integer $J\ge0$, and spatial resolution $d\ge32$ (now a number, separately from the Poisson function in §1). The time blocks in chronological order have indices $J,J-1,\ldots,0$. In block $j$ use time step $\sigma_j^2$ with
\[
       \sigma_j=2^{-j}/M .
\]
Block $J$ runs from zero to $4^{-J}$ in $M^2$ steps. Each subsequent block $j$ runs from $4^{-j-1}$ to $4^{-j}$ in $3M^2/4$ steps. Write $N_g=M^2(1+3J/4)$ for the total, $h=4^{-J}/M^2$ for the initial step, $\Delta_i=t_i-t_{i-1}$ for step $i$.

Let $G_f$ be the initial Brownian grid value (7) with a deterministic nonnegative fee $f_i$ for taking step $i$ in place of $c\Delta_i$. We use two fee vectors.
* Ordinary fees $f_i=c\Delta_i$ give $G_f\le V(c)$.
* Delayed fees $f_1=ch$, $f_i=c\Delta_{i-1}$ for $i>1$ give
\[
                         V(c)\le G_f+ch .                         \tag{11}
\]
Indeed, rounding up any $\tau>0$ to $t_i$ incurs total fees $c(h+t_{i-1})\le c(h+\tau)$. Terminal reward can only increase. Relative to ordinary fees, only the first step of each block after the initial block changes, costing one quarter as much.

### Spatial interpolation and variance comparison

Start $Y_0=0$. In block $j$ add an independent $N(0,\sigma_j^2)$ increment at each step, then round the result randomly to its two enclosing nodes on the lattice of spacing $\sigma_j/d$, with probabilities preserving its conditional mean. Take independent fresh randomness. Let $D_f$ be the optimal grid value on this chain with terminal reward $Y_{N_g}^+$, stopping early for zero and paying the step fees up to stopping. The chain in this definition has unlimited range. Put
\[
 \gamma=1+\frac{1}{6d^2},\qquad
                G_f\le D_f\le\gamma G_{f/\gamma}+2M\cdot10^{-20}.  \tag{12}
\]
For the first inequality, Jensen on the exact Brownian next value, convex by (7), and backward induction suffice.

For the second inequality, first consider one standard normal $Z$ rounded in this manner on an arbitrary translate of the mesh of width $q=1/d$. Write $\widehat Z$ for its rounded version and $A(x)=\mathbb E(Z-x)^+$. At the lattice points the call function $\mathbb E(\widehat Z-x)^+$ agrees with $A(x)$ because the payoff as a function of $Z$ is affine on each cell. Between the points it is the linear interpolant. The error at $x$ is nonnegative and at most
\[
                  \frac{q^2}{8}\sup_{|v-x|\le q}\phi(v),
\]
where $\phi$ is the standard normal density. This follows from $A''=\phi$ by comparison with a quadratic of constant second derivative equal to the supremum. For $|x|\le9$, the supremum is at most $e^{9/32}\phi(x)<(4/3)\phi(x)$, using $\log(4/3)\ge2/7$ by integrating $1/u$ and Jensen. Also
\[
 \mathbb E(\gamma Z-x)^+-A(x)=\int_1^\gamma\phi(x/u)\,du
                        \ge(\gamma-1)\phi(x)
\]
by differentiation of the normal integral. Thus variance inflation absorbs the interpolation error here. For $|x|>9$ the error is below $10^{-20}$ since $(9-1/32)^2/2>40$ and $e^{-40}/8192<10^{-20}$ (use $e>8/3$).

The resulting upper comparison extends to any convex nondecreasing 1-Lipschitz test function with the same additive error. Indeed a piecewise linear such function with finitely many knots is an affine function plus a nonnegative sum of calls, with coefficients the increases in slope and total at most one. The affine expectations agree. For the general case interpolate on expanding intervals with vanishing mesh and extend linearly by the outermost slopes. Include 0 as a node and use dominated convergence with the common linear growth bound. After translation by any current state and scaling by $\sigma_j$, the error per step is at most $\sigma_j 10^{-20}$. Apply the comparison to the exact next value for the Brownian grid with increments multiplied by $\gamma$, which retains the required convexity and slope bounds. Induction propagates errors additively even at changes of mesh. The inflated grid value is $\gamma G_{f/\gamma}$ by homogeneity and $\sum_i\sqrt{\Delta_i}\le2M$. This proves (12).

## 8. Truncation and arithmetic errors

Keep only the indices $-R,\ldots,R$, $R=13Md$, at the end of each step in that step's lattice. In block $j$ this means $|Y_i|\le13\cdot2^{-j}$. For the unrestricted chain and every real $\theta$,
\[
 \mathbb E\exp(\theta Y_i)\le
               \exp((1+d^{-2})t_i\theta^2/2).
\]
Indeed, conditional on the Gaussian move, the rounding error is centered and bounded in modulus by $\sigma_j/d$. Its exponential moment is at most $\cosh(\theta\sigma_j/d)$ by the chord inequality, at most $\exp(\theta^2\sigma_j^2/(2d^2))$ by the power series. Now integrate the Gaussian and iterate. Similarly $\mathbb E Y_{N_g}^2\le1+d^{-2}<2$ by conditional centering. Since $t_i\le4^{-j}$ the probability of any range exit is at most
\[
     2N_g\exp(-169/(2(1+d^{-2})))\le N_g 2^{-119},
\]
using $169/(2(1+32^{-2}))>84$ and $e^{7/10}>2$ from the first four terms. Cauchy–Schwarz bounds the expected terminal reward on these paths by $\sqrt{2N_g2^{-119}}$.

Replace the transition weights by lower bounds with finite support. Suppose their missing total mass in any row, before applying the range cutoff, is at most $\eta$. A move to a discarded site or through discarded mass ends the path with zero future value, charging the step fee. This only lowers the value. Couple with the full chain by independently thinning each move given its endpoints in the ratio of retained to exact weight (ignore transitions of zero weight). Following an optimal full-chain rule up to killing can lose at most the full terminal positive part on killed paths, since killing saves any further fees. Outside the range exit event that terminal payoff is at most 13, and the chance of a discarded move by mass thinning is at most $N_g\eta$ by a union bound.

Finally use units $1/U$, $U=2^{59}$. Round the terminal values down, the step fees up, and each weighted sum down, always taking the positive part after subtracting the fee. Write $L_f$ for the resulting initial value in real units. Each further error propagates with factor at most one since the rows have mass at most one. Therefore
\[
 0\le D_f-L_f\le E_g:=
   \sqrt{2N_g 2^{-119}}+13N_g\eta+(2N_g+1)/U.                   \tag{13}
\]

These estimates separate the two certification tests.
1. With ordinary fees, if $L_f>2M\cdot10^{-20}$, then $G_{f/\gamma}>0$ by (12), proving $c_*>c/\gamma$.
2. With delayed fees take $e=L_f+E_g+ch$ in (8) by (11)–(13). This gives a certified upper bound including the possibility that $L_f$ is positive.

**Shifted lower test.** We can also use an ordinary-fee positive witness from a node $x>0$ at time zero. Write $L_f(x),D_f(x),G_f(x)$ for values from this node. Still $L_f(x)\le D_f(x)$ by downward rounding and killing. The variance comparison proof gives
\[
             D_f(x)\le \gamma G_{f/\gamma}(x/\gamma)+2M\cdot10^{-20},
\]
since the one-step comparison is independent of position. No tail bound from this node is needed. Thus $L_f(x)>2M\cdot10^{-20}$ implies $c_*>c/\gamma-x/\gamma$ by using the corresponding Brownian grid rule from zero and losing at most $(x/\gamma)\Pr(\tau=1)$ in expectation. We use the weaker $c/\gamma-x$.

## 9. Reproducible integer certificate

### Gaussian weights

Let $Q_0=2^{64}$, $B=2^{192}$. [kernel.py](kernel.py) gives lower weights in units $1/Q_0$. In units of the step standard deviation the destination sites relative to the starting point are
\[
           u=(i-\epsilon/2)/d,\quad
           -10d+\epsilon\le i\le10d,\quad \epsilon\in\{0,1\}.
\]
Spacing doubles at block changes, so these two rows suffice. The weight at $u$ is the Gaussian average of the tent function of height one at $u$ vanishing beyond $u\pm1/d$, hence
\[
              d\,[A(u-1/d)+A(u+1/d)-2A(u)].
\]
Missing tails do not require a density estimate. Subtracting the sum of the retained lower weights from one includes both the discarded tails and the errors in weights.

The kernel subroutine encloses $B A(x)$ with integer endpoints for $x=j/(2d)$. For $x\ge0$,
\[
 A(x)=-x/2+\phi(0)\left[
    1+\sum_{i\ge1}\frac{(-1)^{i-1}(x^2/2)^i}{i!(2i-1)}\right],
 \qquad A(-x)=A(x)+x .
\]
Indeed $A(0)=\phi(0)$, $A'(0)=-1/2$ and $A''=\phi$, so integrate the exponential series twice. The code accumulates the 320 nonconstant terms rounded down separately after multiplication by $B$. It checks $x^2/2\le320$ and $B(x^2/2)^{320}/320!<1$, so the omitted alternating tail is nonnegative and below one unit. Thus adding 321 units suffices for the upper endpoint.

For $\phi(0)$ use $\pi=16\arctan(1/5)-4\arctan(1/239)$, from the tangent double-angle and subtraction identities (the tangent after two doublings is $120/119$, then subtraction gives 1 with angle between zero and $\pi/2$). Sum 60 terms of each arctangent series, flooring each in $1/B$ units. The checked next term is positive and below one unit, so adding 61 units suffices. For $\pi\in[l/B,u/B]$, use $\lfloor\sqrt{\lfloor B^3/(2u)\rfloor}\rfloor$ and $\lfloor\sqrt{\lfloor B^3/(2l)\rfloor}\rfloor+1$ for the endpoints of $B\phi(0)$. All other products and sums use the indicated lower or upper endpoints with integer floor divisions and outward allowances. In particular taking the maximum of zero and the lower weight bound is valid by nonnegativity. The script checks symmetry and the row totals. All calculations here use Python integers.

### Backward pass

[grid.cpp](grid.cpp) computes integer values $U L_f$. The input rate is an integer divided by $10^8$. Terminal site $i$ has value $\lfloor U i^+/(Md)\rfloor$. Traverse blocks $0,\ldots,J$ backwards, processing each block from its final step through its first. Lattice states at a positive time are indexed in the spacing of the step just taken, with the initial step's spacing used at time zero. Except at changes of lattice, site $i$ uses the aligned row centered at $i$. In the first chronological step of block $j<J$, site $i$ instead uses the row $\epsilon=i-2\lfloor i/2\rfloor$ based at index $\lfloor i/2\rfloor$ in the destination array. Only on those steps with delayed fees is the fee divided by four. Integer ceiling division implements upward rounding of fees. The code takes the high 64 bits of the sum of weight times value products, subtracts the fee and clips at zero. Shifting by 64 implements downward rounding of the sum. Stored values are bounded by $13U<2^{64}$ inductively since integer weights sum to at most $2^{64}$. Hence even the full accumulator fits unsigned 128 bits. The largest fee denominator is bounded by $10^8\cdot256^2\cdot2^{42}$, and all fee numerators and the terminal products fit 128 bits as well.

Both arrays have $10d$ zero padding sites on either side. The lowest index of a positive destination value, or $R+1$ when none, is tracked as $p$ (initialized conservatively to zero for the terminal row). Any source with base index strictly below $p-10d$ sees only zero values, so the corresponding output entries can be set to zero without summation. The remaining sites in a row can be computed independently. The program reports the origin value and first positive index at each block start. [crosscheck.py](crosscheck.py) compares the final outputs on small test instances against a separate Python pass without skipping sites, using an explicit list of step scales and exact rational fees.

[certify.py](certify.py) verifies each certificate by generating both weight rows, checking their maximum deficit, recomputing both fee cases, then checking the inequalities with rational arithmetic. Each three-entry record gives the integer rate, origin value and first positive index. In (13) we round the square root up to $2^{-51}$ after checking $2N_g\le 2^{17}$. In (8) the checker uses the weaker upper bound $c/(1-r)+z$ to avoid square roots.

### Values

The [fine certificate](certificate.json) has $(M,d,J)=(80,36,11)$, $N_g=59200$, maximum mass deficit $322/2^{64}$, and the following final row statistics.

| Fees | $c$ | $U L_f(0)$ | First positive index |
|---|---:|---:|---:|
| ordinary | 0.648105 | 0 | 45 |
| delayed | 0.648340 | 0 | 1007 |

Use $x=45/(2^{11}\cdot80\cdot36)=1/131072$ for the lower test. Its value is at least $2^{-59}>160\cdot10^{-20}$. For the upper test the rounded-up bound on $e$ is $1702011912769/45035996273704960000000$. With $r=10^{-7}$ and $z=77\cdot10^{-7}$ we have $e(z^{-2}+r^{-1})<0.638<c$. Consequently
\[
 0.648014<\frac{2064222267883}{3185459200000}<c_*
 \le\frac{64834769999923}{99999990000000}<0.648348 .
\]
The [quick certificate](quick.json) uses $(12,32,5)$ and gives $0.64389<c_*<0.66284$. These fixed-precision runs are additional to the general evaluation algorithm of §6.

## 10. A convergent integer walk computation

We also prove convergence of the symmetric walk variant. This supplies executable arbitrary-accuracy bounds with particularly simple arithmetic, albeit conservative errors. Let $X_i$ be the simple symmetric random walk from zero and
\[
  w_n=\sqrt n\max_{1\le T\le n}
       \frac{\mathbb E[X_n^+\mathbf{1}_{\{T=n\}}]}{\mathbb E T},
\]
using stopping times of the walk. We have $w_n\le1$ by the stopped second moment as in §4. At a candidate $v$, take terminal value $x^+$, and at each earlier step average the two successor values, subtract $v/\sqrt n$ and take positive part. The initial value is positive exactly for $v<w_n$, by backward induction allowing time-zero refusal.

Embed steps by successive Brownian exits one unit from the current site. Write $R_i$ for the new accumulated times, $D$ for a single duration. The pairs of signs and durations are independent across steps by strong Markov and within each pair by reflection symmetry. The durations are a.s. finite with geometric tails by independent unit-time increments (an increment above 2 suffices for exit). Optional sampling of $B_t^2-t$ gives $\mathbb E D=1$ and the same calculation starting at $x$ in $[-1,1]$ gives mean exit time $1-x^2$.

For $0<t\le1/2$,
\[
 \mathbb E e^{tD}\le1/\cos(\sqrt{2t})\le(1-t)^{-1},\qquad
 \mathbb E e^{-tD}\le1/\cosh(\sqrt{2t})\le(1+t)^{-1}.
\]
Indeed $e^{tu}\cos(\sqrt{2t}B_u)$ and $e^{-tu}\cosh(\sqrt{2t}B_u)$ are martingales by the normal increment formulas. Stop at $D$ capped at an integer, where both are nonnegative, and use Fatou. Consequently $\log\mathbb E e^{\pm t(D-1)}\le t^2$ by the log series, so $\operatorname{Var}D\le2$. Set $m=\lceil\sqrt n\rceil$, $b=\lceil\sqrt{4\lceil\log_2 n\rceil}\rceil$, $a=2bm$, and suppose $2a\le n$ and $n\ge1024$. Testing at $t=a/(2n)$ gives
\[
           \Pr(\pm(R_n-n)\ge a)\le e^{-a^2/(4n)}\le n^{-4}
\]
on each side. Given $0\le l\le w_n\le u\le1$ with $u\ge1/4$, we claim
\[
 \frac{l(1-n^{-4})}{1+(a+2m)/n}
 \le c_* \le
 \frac{u(1+2a/(n-a))}{1-16/n}+\frac4{\sqrt n}.                     \tag{14}
\]

For the lower bound use the walk optimizer, quitting at $R_T$ if $T<n$ and continuing to horizon $h=n+a$ if $T=n$, always capping at $h$. On $T=n,R_n\le h$, conditional Jensen at $R_n$ gives at least $X_n^+$ in conditional expected reward. Independence of signs and durations therefore preserves at least $1-n^{-4}$ of the expected walk reward. The expected time is at most
\[
 \mathbb E T+\Pr(T=n)\mathbb E(h-R_n)^+
 \le \mathbb E T\,(1+(a+2m)/n)
\]
by $\mathbb E R_T=\mathbb E T$ and the variance bound. Apply (5) and $\sqrt h\ge\sqrt n$.

For the upper bound let $h=n-a$ and take any Brownian $\tau\le h$. Use $T=n$ if $\tau=h$, and otherwise stop at the first embedded observation $i\ge1$ at or after $\tau$, capped at $n$. This is a stopping time for the embedded observations with full past at each $R_i$. For $1\le i<n$, $\{T\le i\}=\{\tau<h,\tau\le R_i\}$ is known there. The same walk bound applies with this extra information by independence of fresh signs from the past. On $\{\tau=h,R_n\ge h\}$, known at $h$, conditional Jensen gives expected walk reward at least $B_h^+$ (sample at $h\vee R_n$, integrable with stopped positions uniformly integrable by the second moment bound for a finite-mean stop). The missed Brownian reward has expectation at most $\sqrt h\, n^{-2}$ by Cauchy–Schwarz. Hence
\[
 \mathbb E[B_h^+\mathbf{1}_{\{\tau=h\}}]\le (u/\sqrt n)\mathbb E T+\sqrt h\,n^{-2}.
\]
For $\tau<h$, if $R_n<\tau$ there is no positive time overshoot. Otherwise the mean additional wait until the next observation is at most one conditionally at $\tau$, by the interval exit formula and strong Markov (zero if already at an observation of positive index). For $\tau=h$ use $R_n\le h+2a+(R_n-n-a)^+$. Thus
\[
 \mathbb E T=\mathbb E R_T\le
 \mathbb E\tau+1+2a\Pr(\tau=h)+\sqrt{2n}\,n^{-2},
\]
using the upper tail probability and variance. After scaling to unit time and using $\Pr(\tau=h)\le\mathbb E\tau/h$ we have
\[
 V\big(u(1+2a/h)\big)\le
 \frac{u(1+\sqrt{2n}\,n^{-2})}{\sqrt{nh}}+n^{-2}\le 2/n ,
\]
since $h\ge n/2$. Apply (8) with $r=16/n$, $z=4/\sqrt n$ to get (14).

Taking $l=w_n$, $u=\max(w_n,1/4)$ in (14) shows $w_n>1/4$ eventually since $c_*>0.39$. Hence $w_n=c_*+O(\sqrt{(\log n)/n})$. [walk.py](walk.py) uses $n=m^2$, $m\ge32$ with $2a\le n$, and bisects on multiples of $1/n$ till the bracket for $w_n$ has width $1/n$. For test $v=q/n$ the row at time $i$ is stored multiplied by $mn\,2^{n-i}$, so the successor average becomes an integer sum and the fee becomes $q2^{n-i}$. The reported bounds use (14) intersected with $[0.39,1]$. The integers grow with $n$, with no fixed-precision assumption.
