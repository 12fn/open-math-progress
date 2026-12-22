# A sufficient condition for the threshold to survive

This companion result gives a quantitative way to limit predictive information. It is a sufficient condition only. It concerns the same one-process discounted model (7), with general $`0<\alpha<1`$, energy parameters and independent channel and harvesting dynamics as in the Bellman equation. Take a finite channel alphabet with success probabilities in $`[0,1]`$. Use
```math
d(i,j)=\tfrac12\sum_z |P_{iz}-P_{jz}|
```
for the total variation distance between one-step rows.

**Proposition.** At a fixed eligible $`E,T,H`$, the advantage of sending over skipping is nondecreasing in success probability if, for all $`p_i\le p_j`$,
```math
2\alpha N_\alpha(T+1)d(i,j)\le T(p_j-p_i),
\qquad N_\alpha(u)=\frac{u}{1-\alpha}+\frac{\alpha}{(1-\alpha)^2}.
```
In particular, a simultaneous sufficient condition at every age is
```math
d(i,j)\ \le\ \frac{(1-\alpha)^2}{2\alpha(2-\alpha)}\,|p_j-p_i|
\quad\text{for all } i,j.
```
For $`\alpha=1/2`$ this coefficient is $`1/6`$. Under these conditions one may send on ties and use an upper threshold (allowing a cutoff above the largest available probability for an empty send set).

**Proof.** Extend the primary state by using the current belief $`\mu`$ in place of the last channel and lag. Waiting changes $`\mu`$ to $`\mu P`$, probing averages the post-probe minimum against $`\mu`$, and either post-probe choice uses the row of the observed channel next slot. On the paper's beliefs $`\mu=P^k_{c,\cdot}`$ this is exactly (7).

The never-send cost at age $`u`$ is $`N_\alpha(u)`$, an upper bound on every policy cost. The finite-horizon values starting at zero converge to the infinite optimum by the same prefix argument as in [five-state.md](five-state.md), with tail $`\alpha^n N_\alpha(u+n)`$. The stationary minimizer argument there carries over with the same bound. These values are nondecreasing in age for fixed other coordinates. Indeed at the induction step waiting and skipping preserve the order, the failure branch does too, and the success branch resets to 1 at both ages. Expectations and minima preserve the order. Pass to the limit.

For fixed energy, age $`u`$ and harvesting state, the value as a function of belief is Lipschitz with constant $`N_\alpha(u)`$ in total variation. To see this, induct from zero terminal cost. A probe averages a function of the revealed state with range in $`[0,N_\alpha(u)]`$ independent of the prior, so its change is at most $`N_\alpha(u)`$ times the distance. This expectation bound follows by summing separately the positive and negative parts of the difference of the probability vectors. A wait has Lipschitz constant at most $`\alpha N_\alpha(u+1)\le N_\alpha(u)`$ by induction, since multiplication by a stochastic matrix contracts total variation by the triangle inequality. The minimum of functions with a common Lipschitz bound has the same bound. Pass to the pointwise limit.

Write $`F_K(u,\mu)`$ and $`F_S(u,\mu)`$ for the discounted expected optimal continuation at next age $`u`$ and belief $`\mu`$ after paying for skip or send respectively. The expectation over arrivals and next harvesting state has the same law across current channels. Thus the Lipschitz constants are at most $`\alpha N_\alpha(u)`$. At a hypothetical success probability $`p`$ and next belief $`\mu`$, skip cost minus send cost is
```math
G(p,\mu)=Tp + F_K(T+1,\mu)
-(1-p)F_S(T+1,\mu)-pF_S(1,\mu).
```
At fixed belief the slope in $`p`$ is at least $`T`$, by age monotonicity. At fixed $`p`$ its Lipschitz constant in belief is at most $`2\alpha N_\alpha(T+1)`$. Consequently
```math
G(p_j,P_j)-G(p_i,P_i)
\ge T(p_j-p_i)-2\alpha N_\alpha(T+1)d(i,j).
```
This proves the first assertion, including equality of advantages at equal probabilities under the hypothesis. For the second, $`N_\alpha(T+1)/T=1/(1-\alpha)+1/[T(1-\alpha)^2]`$ is largest at $`T=1`$. Substitution proves the claimed coefficient. The nonnegative advantages form an upper set in a finite ordered list, which gives the threshold. $`\square`$

This proof is on paper only and is not in Lean. The condition does not need any order of the rows. We do not claim that it is sharp. In the three-state example of [proof.md](proof.md), Section 3, the largest ratio $`d(i,j)/|p_i-p_j|`$ is $`0.8/0.1=8`$. So at $`\alpha=1/2`$ the coefficient $`1/6`$ cannot be replaced by 8 or more. The gap between the two numbers is an [open question](CONJECTURES.md).
