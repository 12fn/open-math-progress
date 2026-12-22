# Optimal switching of identical two-state channels: proof

Written by an AI agent and read by two separate AI referees. No human has reviewed it. For a plain summary see [README.md](README.md), for credit see [PRIOR_WORK.md](PRIOR_WORK.md).

## Questions and answers

The source is Jiesen Wang, Yoni Nazarathy and Thomas Taimre, [arXiv:2101.03888v2](https://arxiv.org/pdf/2101.03888v2), [journal record](https://doi.org/10.1017/S0269964822000286). We read the arXiv version, and all section, theorem and equation numbers of the source refer to it. "Equation (2)" and "(15)" are always theirs. The conjectured clauses are

> π* is optimal in Case I for any n.

(§3, following the symbolic checks) and

> for n = 2 call-gapping (equivalent to cool-off) is optimal in the case of partial observation.

(§6). Use the normalization, policies and expected average criterion of §2. In the second clause we include staying, as an infinite gap, as Theorem 2.2 does for $`c\ge\gamma^2`$.

Write $`a=\gamma\in(0,1),\ b=1-a,\ m=2-a,\ d=b/a`$. The independent binary chains have rates 1 up and $`d`$ down. Put $`A_n=1-b^n`$.

1. **Full observation, every finite $`n\ge1`$.** Theorem 2.1's choice is optimal among all admissible policies. With $`h=\min(c,a)`$, the value is
   ```math
   h+(1-h/a)A_n.
   ```
2. **Partial observation, two channels.** For $`0<c<a^2`$, the unique positive gap from equation (2) yields an optimal policy among all admissible policies. With $`r=e^{-\tau/a}`$ and $`k=a/(m+a r^2)`$, the value is
   ```math
   \rho=a+2bkr.
   ```
   For $`c\ge a^2`$ staying is optimal with value $`a`$, in fact for any finite number of channels. At $`c=0`$ the two-channel value is $`A_2`$. It is the limit of the rewards of positive constant gaps as the gap tends to zero, and no positive constant gap attains it. An admissible policy with increasingly frequent decisions does. The source defines a positive gap in §2, allows the solution $`\tau^*=0`$ of equation (2) in Theorem 2.2, and discusses the zero-cost limit after (15) in §4. So the second conjecture holds at every positive cost, and the paper's zero-cost value is correct as a limit.

The prior results, all by Wang, Nazarathy and Taimre, include the full-observation policy reward for all $`n`$, optimality for two fully observed channels and reported computer-algebra checks for 2 to 8 channels, and, under partial observation, equation (2), the reward (15) and optimization within the two named families for two channels, together with the stated cutoff $`a^2`$ against those families for every $`n\ge2`$. The value $`a+2bkr`$ is their expression (15) at the gap from (2), simplified. What is added here is the comparison with all policies. It involves no extrapolation from finite examples.

## Controls and probability conventions

Start with any initial states or prior consistent with the model and an initially selected channel. Write $`U`$ for the selected index, $`I=X_U`$, $`N_T`$ for switches through $`T`$, and
```math
R_T=\int_0^T I_s\,ds-cN_T,\qquad
g=\liminf_{T\to\infty}\frac{\mathbb E R_T}{T}.
```
We prove upper bounds even for the limsup. Initial free choice or one initial paid intervention makes no difference to the conclusions.

Allow any nonanticipating rules using the entire observed history, time and independent private randomness. More explicitly, between successive changes the controller chooses the next stopping time using that history and the continuing observations, then chooses the new index before observing any newly accessed state. In Case I all chains are observed continuously. In Case II only the current chain is observed continuously. A natural jump at a decision time is processed first, so a reaction to it sees the updated state. One may also make a finite sequence of changes at the same time, observing after each. This extension can only strengthen the upper bounds.

**Every change is charged $`c`$, including consecutive changes at one instant.** This is our reading of the paper's cost rule, which counts instants $`t`$ with $`U(t^-)\ne U(t)`$. Without it, changing there and back at one instant would leave $`U`$ as it was and reveal the hidden channel for free. As usual, changes are locally finite almost surely (automatic for a càdlàg finite-valued selection with single changes). For positive costs, infinitely many changes with positive probability on a bounded interval, or infinite expected count there, give value $`-\infty`$. At zero the universal bound by the best channel applies even more broadly. Throughout the verification with positive cost take $`\mathbb E N_T<\infty`$ for each finite $`T`$.

## 1. Full observation

Let $`J_t=\max_j X_j(t)`$. Under the full chain filtration augmented by independent random seeds,
```math
M_j(t)=X_j(t)-X_j(0)-\int_0^t (1-X_j(s)/a)\,ds
```
is a martingale. Indeed the conditional mean change over length $`v`$ from state $`x`$ is $`(a-x)(1-e^{-v/a})`$, the integral of the conditional mean drift. Integrating against the bounded predictable indicators $`1_{\{U(s-)=j\}}`$ and summing gives a mean-zero martingale $`M`$ on each bounded horizon. Equivalently one can stop each selected martingale on successive holding intervals, including the ending natural jump. The martingales are square integrable on bounded horizons. At time zero take the initial selected state before any paid change as $`I_{\rm in}`$.

For each intervention $`\ell`$ at $`s`$, write $`\delta_\ell=X_{\rm new}(s)-X_{\rm old}(s)`$. Pathwise,
```math
I_T-I_{\rm in}=M_T+\int_0^T(1-I_s/a)\,ds+\sum_{\ell\le N_T}\delta_\ell.
```
Indeed, natural changes use the **old index** and interventions use **both post-natural states**. Several interventions at one instant telescope. Hence
```math
R_T+h(I_T-I_{\rm in})=hM_T+
\int_0^T[h+(1-h/a)I_s]ds+\sum_{\ell\le N_T}(h\delta_\ell-c).
```
The sum is nonpositive and $`1-h/a\ge0`$. Replace $`I`$ by $`J`$ for an upper bound. Conditional on the initial vector, the transition laws factor and each good probability tends to $`a`$, so $`\mathbb E J_t\to A_n`$. Taking expectations, dividing by $`T`$, and using Cesàro convergence and the bounded endpoint proves the asserted bound.

For $`c<a`$, switch exactly when bad and a good channel is available, to any such channel. This gives $`I=J`$ up to instantaneous decisions and every switch has $`\delta=1`$. The number of changes is bounded by one plus the number of natural jumps. For $`c\ge a`$ staying gives equality since the occupation coefficient vanishes. The actual average converges in both cases. The same identity for $`I`$ gives the aggressive policy's limiting expected switch rate $`A_n/a-1`$. This includes recoveries of an unselected channel when all were bad. For example at $`n=3,a=2/5`$ it gives $`24/25`$.

## 2. Partial observation and verification

For each hidden channel let $`p_j`$ be its conditional good probability. From belief $`p`$, after an unobserved duration $`v`$ it is
```math
F_v(p)=a+(p-a)e^{-v/a},\qquad \dot p=z(p)=1-p/a.
```
When a channel is dropped its new belief is its just-observed state. To see that these rules hold also at random switches, condition at entry to a holding interval on the observation history including the current state and the random seed. Given the full vector there, the strong Markov property gives independent future evolutions. The continuing current path has a law depending only on its known initial state. Thus it supplies no information about the hidden evolution. Conditioning even on this continuing path determines the next duration and destination without looking at a hidden future. Evaluating the hidden transition law at that duration proves the formula, including when a switch reacts to a failure. For several hidden channels their conditional independence propagates from independent priors by this argument and conditioning on the revealed coordinate. One can also disclose the entire initial vector for the upper bound, then apply this reasoning from known initial states. For two channels a single conditional marginal suffices.

In the two-channel problem write $`x`$ for the observed state and $`p`$ for the other belief. For bounded biases $`h_x`$ with bounded derivatives along the flow write
```math
Lh_0=z h_0'+h_1-h_0,\qquad
Lh_1=z h_1'-d(h_1-h_0).
```
A switch out of $`x`$ has conditional expected new bias
```math
Sh_x(p)=(1-p)h_0(x)+p h_1(x).
```
It suffices for an upper bound $`\rho`$ to show
```math
x+Lh_x(p)\le\rho,\qquad Sh_x(p)-c\le h_x(p).\qquad\text{(V)}
```
In fact, writing $`B`$ for current bias, one has
```math
\mathbb E[R_T+B_T-B_{\rm in}]
=\mathbb E\int_0^T (I_s+Lh_{I_s}(p_s))\,ds
+\mathbb E\sum_{\ell\le N_T}(Sh_{x_\ell}(p_\ell)-h_{x_\ell}(p_\ell)-c),\qquad\text{(3)}
```
where intervention arguments are immediately before each change, after any natural jump.

For detail, telescope along holding intervals stopped at $`T`$. Continuous changes in bias integrate its flow derivative. For jumps of the currently selected coordinate, the predictable integrand multiplying its natural increment is $`h_1(p_{s-})-h_0(p_{s-})`$, gated by its pre-jump selection indicator. Using the martingales of §1 in the larger full filtration gives the remaining generator term since the drift is 1 or $`-d`$. This also proves the identity with a bounded stopping horizon when inclusion of each intervention is decided before its reveal. The actual intervention increments have the stated conditional expectations by the filter argument. Summing is justified by bounded biases, finite expected counts and bounded rates. This derivation does not condition the natural jump on the decision to switch. For more channels the identical calculation uses the sum of hidden flow derivatives and the corresponding conditional reset. Dividing (3) by $`T`$ removes the bounded endpoint. Equality in the flow almost everywhere and at every intervention suffices for optimality. A transient with finite total expected slack is harmless as well.

### 2.1. High cost, any finite number of channels

Use
```math
B=a x+a\sum_{j\ne U}(p_j-a)^+,\qquad y^+=\max(y,0).
```
Each hidden positive part decays exactly by the factor $`e^{-v/a}`$, even starting at the kink. Reward plus drift is $`a-\sum_{j\ne U}(p_j-a)^+\le a`$. Switching to belief $`p`$ increases expected bias by
```math
a[p-x+(x-a)^+-(p-a)^+]=a[\min(p,a)-\min(x,a)]\le a^2.
```
Thus $`c\ge a^2`$ suffices, including equality. Staying earns $`a`$ by the transition formula. This avoids any singular limiting bias.

### 2.2. Cost and threshold for two channels

Take $`0<c<a^2`$. On substituting $`r=e^{-\tau/a}`$ and multiplying equation (2) of the source by $`r^2`$, one gets
```math
a^2-c=\Phi(r):=\frac{2a^2 r(1-b\log r)}{m+a r^2}.
```
Here $`\Phi(0)=0`$ by continuity and $`\Phi(1)=a^2`$. In the open interval the derivative has sign given by
```math
a m(1-r^2)-b\log r\,(m-a r^2)>0
```
after removal of the positive factor $`2a^2/(m+a r^2)^2`$. Thus there is exactly one solution, and it is interior.

*Remark on the source.* Section 4 obtains the single root from the statement that the left side $`f(\tau)`$ of (2) has $`f'<0`$. Close to $`\tau=0`$ the sign is in fact positive for $`c>0`$, since $`f(0)=2c`$ and $`f'(0)=2c(2-a)/a`$. The paper's conclusion of a single root is still true, because $`r^2f(\tau)=(m+a r^2)(\Phi(r)-(a^2-c))`$ with $`\Phi`$ strictly increasing.

Define
```math
q=a(1-r),\quad k=\frac{a}{m+a r^2},\quad H=mk,\quad \rho=a+2bkr.
```
We will use
```math
c=ak[m-2r+a r^2+2b r\log r].\qquad\text{(4)}
```

### 2.3. An explicit bias

Set $`D=h_1-h_0`$. For $`0\le p\le q`$, with $`z=1-p/a\ge r>0`$, put
```math
h_0=ak[-2br\log z+a r^2(1/z-1)],\qquad D=a-ak r^2/z.
```
For $`q\le p\le1`$ put
```math
h_0=Hp-c,\qquad D=a-akr-k(p-q).
```
In particular $`h_0(0)=0,\ h_1(0)=a-ak r^2=H`$. At $`q`$ both expressions for $`D`$ give $`a-akr`$. Equation (4) says exactly $`Hq-c=ak[-2br\log r+a(r-r^2)]`$, so the values match. The derivatives below $`q`$, with $`u=r/z\in[r,1]`$, are
```math
h_0'=k(2bu+a u^2),\qquad h_1'=bk(2u-u^2).
```
They match the upper slopes $`H,bk`$ at $`u=1`$. Both functions are bounded and continuously differentiable on the closed interval with one-sided derivatives at endpoints.

**Waiting.** Below $`q`$, substitution gives
```math
z h_0'+D=2bkr+ak r^2/z+a-ak r^2/z=\rho,\quad
1+z h_1'-dD=1+bk(2r-r^2/z)-b+bk r^2/z=\rho.
```
Above $`q`$ the second expression stays constant since its derivative is $`-bk/a+dk=0`$. The first is $`\rho-(H/a+k)(p-q)`$. The formulas include $`p\ge a`$, a region that matters for policies leaving a good channel.

**Leaving bad.** The expected new bias is $`pH`$. Above $`q`$ the switch inequality is equality. Below $`q`$, $`h_0'\le k(2b+a)=H`$, so $`h_0-(Hp-c)`$ is nonincreasing up to its zero at $`q`$.

**Leaving good.** The expected new bias is $`h_0(1)+pD(1)`$. Its slope satisfies
```math
D(1)=k[b+a(1-r)^2]\ge bk.
```
Everywhere $`h_1'\le bk`$, because $`2u-u^2=1-(1-u)^2`$. Thus $`h_1(p)-Sh_1(p)+c`$ is nonincreasing and at 1 equals $`c`$. In particular even switching solely for information has slack at least $`c`$ when the current state is good. If $`N_T^{(1)}`$ counts departures from good, (3) gives the quantitative bound
```math
\mathbb E R_T\le \rho T+2\|h\|_\infty-c\,\mathbb E N_T^{(1)},\qquad
\|h\|_\infty=\max_{x,p}|h_x(p)|.
```

This proves the upper bound. Switch just when $`x=0`$ and $`p\ge q`$. At each such switch the newly hidden channel is bad, so its belief subsequently reaches $`q`$ exactly after $`\tau=-a\log r`$. Hence from the first switch on this is precisely call-gapping, equivalently cool-off. The gap is positive so counts are locally bounded. All interventions have zero slack and waiting has zero slack except on a set of times of Lebesgue measure zero. Initializing an ordinary gap timer at zero instead only affects the first holding period. Its expected length is at most $`\tau+1/d`$, so any initial slack has finite expectation. The policy attains $`\rho`$ by (3).

### 2.4. Zero cost

For two channels $`I\le J`$ gives the upper bound $`A_2`$. In each interval $`[j,j+1)`$ for integers $`j\ge0`$, use $`j+1`$ equal subintervals. At each left endpoint switch once if the selected state is bad. Immediately after that decision the selection is best, even if both are bad. It remains best until at least the next natural jump. On a subinterval of length $`\Delta`$ the expected lost occupation relative to $`J`$ is at most $`2\max(1,d)\Delta^2`$, by the total rate bound. The expected loss per unit interval tends to zero, hence the time average loss vanishes. This rule has finitely many changes on each bounded interval.

The values for positive fixed gaps tend to $`A_2`$ as the gap tends to zero. Indeed, assign to each such gap the positive cost $`a^2-\Phi(e^{-\tau/a})`$. Removing that cost can only increase reward, and $`\rho\to a+ab=A_2`$ as $`r\uparrow1`$. To see that the zero-cost expected average at each fixed gap has an ordinary limit, it remains to check convergence of the expected switch rate. Then one can add back the cost in the already convergent positive-cost average.

After a switch, let $`i`$ be the new observed state. The next switch occurs after $`\tau`$ plus a wait of law $`\mathrm{Exp}(d)`$ if good then, and no extra wait otherwise. Given this duration $`W`$, the next observed state is good with probability $`F_W(0)\le a`$. At each entry into bad after a switch, both states are bad and the gap timer resets. By independence, symmetry and strong Markov, the cycles between such entries are i.i.d. in duration and count. The number of switches in a cycle has a tail bounded by a geometric tail with failure probability at most $`a<1`$ for each attempt to enter bad, and each holding period has conditional mean at most $`\tau+1/d`$. The initial delay to such an entry is finite almost surely by the same bounds after the first switch. The strong law for sums of cycle durations and counts, squeezing between consecutive completed-cycle totals, gives a limiting count per unit time equal to the ratio of means. The deterministic bound $`N_T\le 1+T/\tau`$ permits taking expectations for $`T\ge1`$. Hence adding back the assigned cost gives an ordinary limiting average.

For strict loss, put $`L=\tau+1/d`$. Conditional on entry into any holding period, its expected duration is at most $`L`$, including an initial fresh timer. Covering $`[0,t]`$ by the **full** periods starting by $`t`$ and conditioning at their starts gives $`t\le L(1+\mathbb E N_t)`$. At each switch the dropped channel is bad. For $`0<s<\tau`$ after the switch, given the new state $`i`$, the expected instantaneous loss is $`F_s(0)(1-F_s(i))`$ by independence. Its integral is at least
```math
\epsilon=\int_0^\tau a b (1-e^{-s/a})^2\,ds>0.
```
These protected intervals are disjoint up to endpoints. Summing conditional expectations over switches by $`T-\tau`$ gives expected loss at least $`\epsilon\,\mathbb E N_{T-\tau}`$, hence asymptotic loss at least $`\epsilon/L`$. Staying also loses since $`a<A_2`$. With a gap of exactly zero, the instruction "switch whenever the selected channel is bad" would change channels without end at one instant when both are bad. That happens with positive probability, for instance when a selected good channel fails while the other is bad. So the gap zero is best read as a limit, which is how §4 of the source computes the zero-cost value.

### 2.5. Sharp cutoff for staying

For every finite $`n\ge2`$ under partial observation, staying is optimal **if and only if** $`c\ge a^2`$. Sufficiency is §2.1, and this is the new half. The threshold itself is in Theorem 2.2 of the source, for staying against the two timer families. Necessity also follows from the source: below that cost one can ignore all but two channels, and (15) with a long enough gap already beats staying. In our notation, the two-channel value strictly exceeds $`a`$ because $`2bkr>0`$ at positive costs and $`A_2>a`$ at zero. This does not say how to switch optimally for $`n>2`$ at low costs.

The statement is about the long-run average. For $`c>a^2`$ a single switch from bad can still pay when the hidden belief exceeds $`c/a`$, which only an initial state or an earlier departure from a good channel can produce. That does not change the average.

## Scope of verification

The arguments above are analytic. No finite sample, numerical root, stationarity assumption on the controller or conjecture about index policies enters the proof. Lean checks the unique root in §2.2 and the pointwise equations and inequalities of §2.3, together with three scalar inequalities from §1 and §2.1. The stochastic identities, the use of conditional laws, attainment, the zero-cost case and the long-run limits are paper proofs. See [lean/faithfulness.md](lean/faithfulness.md).
