# The five-state example

This is the example checked in Lean. The simpler examples with three and two states are in [proof.md](proof.md). The words used here for the actions are wait, probe, skip and send. "Send" is the paper's "sample".

## Claim and scope

In the single-process discounted Markov decision problem in [Jaiswal, Chattopadhyay and Varma, arXiv:2201.02787v2, §IV, (7) and Conjecture 5](https://arxiv.org/pdf/2201.02787v2#page=7), there need not be an optimal upper threshold in current success probability after probing. We exhibit one primary state with a unique optimal probe decision, where every optimal policy must send on observing probability $`1/4`$ and skip on observing $`1/3`$. Both observations have positive probability. We also prove the result for a reversible channel with strictly positive ordered minors of size two.

Sections II-A and II-B of the [source](https://arxiv.org/pdf/2201.02787v2#page=4) allow a general finite Markov channel, perfect instantaneous probes and a two-state Markov modulator with conditionally i.i.d. arrivals in its harvesting state. There is no row-order restriction. The two-state Gilbert–Elliott channel in §VI-C is an example, and that section says similar results hold for any finite m-state channel. Section IV explicitly studies the discounted version. The same example also contradicts the second half of the paper's Conjecture 3, see [proof.md](proof.md), Section 5. We draw no conclusion about the average objective (1), the authors' exact two-state parameters in §VI-C, the age threshold for probing in Conjecture 4, or the i.i.d. theorem.

## Data and timing

Take discount $`1/2`$, battery capacity 3, probe cost 1 and combined sampling and transmission cost 1. Write $`h=0`$ for $`H_2`$ (dry), $`h=1`$ for $`H_1`$ (harvesting). The arrival is exactly $`h`$, so the conditional harvesting mean is 1. The modulator flips with probability $`1/100`$ in either direction. Make it independent of the channel. Given the channel, use independent success trials with the stated probabilities, independent of the transitions.

Use labels $`s,l,r,b,g`$ for channels $`0,1,2,3,4`$. Here $`s`$ is the previous observation at the starting state. The probabilities and transition matrix are
```math
p=(1/2,1/4,1/3,1/100,99/100),\qquad
P=\frac1{1000}
\begin{pmatrix}
2&497&497&2&2\\
2&2&2&992&2\\
2&2&2&2&992\\
2&2&2&992&2\\
2&2&2&2&992
\end{pmatrix}.
```
Equivalently each row mixes its specified noiseless row with 1% uniform noise.

The primary state is $`(e,T,k,c,h)`$ with energy before spending, age before the slot, lag since probing, last observed channel and current modulator. Start at $`(3,2,1,s,0)`$. This is admissible with $`1\le k\le T`$. The conjecture is stated for every state, so this initial state is enough. With this battery the exact state cannot recur after a success, because a success leaves at most two units at age 1. The same reversal does occur at states that recur. After a success, a wait can lead to $`(3,2,2,c,0)`$. The skip and send costs do not depend on the lag or on the last channel, so they are unchanged there, and value iteration finds probing strictly optimal for every $`c`$.

With expenditure $`d`$, next energy is $`\min(3,e-d+h)`$. Availability is tested before that arrival. Waiting is the sole choice for $`e<2`$. Otherwise either wait or probe, and after probing either skip or send. The following table uses realized costs, whose conditional expectations give (7).

| Outcome | $`d`$ | Cost | Next age | Next lag and last channel |
|---|---:|---:|---:|---|
| Wait | 0 | $`T`$ | $`T+1`$ | $`k+1,c`$ |
| Probe $`i`$, skip | 1 | $`T`$ | $`T+1`$ | $`1,i`$ |
| Probe $`i`$, send, fail | 2 | $`T`$ | $`T+1`$ | $`1,i`$ |
| Probe $`i`$, send, succeed | 2 | $`0`$ | $`1`$ | $`1,i`$ |

At the probe, $`i`$ has law $`(P^k)_{c,\cdot}`$. A skipped probe still changes tomorrow's law to $`P_{i,\cdot}`$. On waiting the belief advances without a new observation. The table and the independent dynamics give the conditional laws given any observed history in this instance.

## Discounted optimality on the unbounded state space

For a function $`f`$ on primary states write
```math
F_d(f;u,j,i)=
\frac{99 f(e',u,j,i,h)+f(e',u,j,i,1-h)}{200},
\qquad e'=\min(3,e-d+h).
```
This includes the discount. Suppressing fixed arguments, define
```math
\begin{aligned}
A(f)&=T+F_0(f;T+1,k+1,c),\\
K_i(f)&=T+F_1(f;T+1,1,i),\\
S_i(f)&=(1-p_i)\big[T+F_2(f;T+1,1,i)\big]+p_i F_2(f;1,1,i),\\
Q(f)&=\sum_i (P^k)_{ci}\min\{K_i(f),S_i(f)\}.
\end{aligned}
```
Thus $`A,K,S,Q`$ are wait, skip, send and probe costs. The operator $`\mathcal B f`$ equals $`A(f)`$ below energy 2 and $`\min(A(f),Q(f))`$ otherwise. This is (7), including its dry-state prescription.

Finite backward induction, conditioning first on the primary decision and then on the observed channel, gives $`J_n=\mathcal B^n0`$ for the minimum expected cost of $`n`$ slots. The minimizers exist because the action sets are finite. Randomization and extra remembered history cannot improve these conditional minima. The same induction with a specified first decision gives the corresponding constrained values, including when starting just after a specified probe outcome.

At time $`j`$ counted from zero the realized cost is between 0 and $`T+j`$. For every policy the omitted discounted cost is therefore at most
```math
R_n(T)=\sum_{j=n}^\infty 2^{-j}(T+j)=2^{-n}[2(T+n)+2].
```
The identity follows from the geometric sum and $`\sum_{j\ge0}j2^{-j}=2`$. The bound tends to zero. Taking policy infima, using an arbitrary feasible extension of a minimizing prefix, gives $`J_n\le J_*\le J_n+R_n(T)`$ for the infinite-horizon infimum $`J_*`$. Exactly the same bounds hold for the constrained values with $`n\ge1`$, with no extra discount for the intermediate decision. Finite sums and minima commute with this pointwise limit, so $`J_*=\mathcal B J_*`$ and the action values above evaluated at $`J_*`$ are the infinite ones.

Choosing deterministic stationary minimizers at both stages attains $`J_*`$. Indeed, iterate the equality under these choices for $`n`$ slots. The expected discounted residual is at most $`2^{-n}[2(T+n)+2]`$ by the never-send bound $`J_*(u)\le 2u+2`$ at age $`u`$. It vanishes. A strict first-action gap forces the minimizing action with probability one in any optimal policy from this state. After an optimal probe the same argument applies separately to each positive-probability observation, since a positive conditional loss cannot be offset below the minima on other branches.

## Proof 1 — exact ten-slot certificate

The file `checks/certificate.json` gives $`A(J_9),Q(J_9)`$ and all five pairs $`K_i(J_9),S_i(J_9)`$ at the stated root. The verifier checks the following signed gaps. For each displayed decimal $`x`$ it proves $`|\text{gap}-x|<1/200000`$ by integer or rational arithmetic.

| Difference of ten-slot costs | $`x`$ |
|---|---:|
| Wait minus probe | 0.47304 |
| Skip minus send at $`l`$ | 0.95742 |
| Send minus skip at $`r`$ | 1.58513 |

For each difference the infinite gap is at least the exact finite gap minus $`R_{10}(2)=13/512`$. Only the subtracted quantity needs the upper error allowance, by nonnegativity of every omitted cost. All three signs persist.

**Reproduction.** In `checks/`, run `python3 check.py`. It recomputes the table bottom-up on a superset of possible histories at slot $`t`$, with ages $`1,\ldots,t+2`$ and lags $`1,\ldots,\min(t+1,T)`$. Children stay in these ranges at $`t+1`$. If $`D`$ is the next layer's denominator, the current denominator is $`D\cdot200\cdot300\cdot1000^{t+1}`$. This absorbs the discount and modulator, success probabilities and any channel path denominator $`1000^k`$. It computes path counts by integer matrix recurrence and checks every division for a probe expectation. The terminal layer is zero. It compares all twelve reduced cost strings with `certificate.json`. The separate generator `unroll.py` recursively propagates rational beliefs with shared subtrees. Neither program imports the other.

## Proof 2 — analytic bounds, including ordered channels

This argument requires no ten-slot calculation. Keep the same root, $`p_l,p_r,p_b,p_g`$ and row $`P_s`$. Allow any $`p_s`$ in $`[0,1]`$ and any stochastic rows satisfying
```math
P_{bb},P_{lb},P_{rg}\ \ge\ 124/125.
```
Only choices with distinct probabilities are needed here. The original matrix satisfies these tests.

### Savings and an upper bound

Put $`N(T)=2T+2`$, the discounted cost of never sending, and $`V=N-J_*`$. Transform also each action cost into savings by subtracting it from $`N(T)`$. Minima become maxima. Waiting and skipping produce just the respective $`F_d(V;\cdot)`$. Sending gives
```math
p_i\big[2T+F_2(V;1,1,i)\big]+(1-p_i)F_2(V;T+1,1,i).
```
Indeed $`N(T)=T+N(T+1)/2`$ and $`N(T)-N(1)/2=2T`$. A success earns $`2T`$ in this recursion. Write $`\mathcal S`$ for the resulting maximization operator. It is monotone because all weights are nonnegative. Then $`\mathcal S^n0`$ gives the optimal savings when forced to never send after slot $`n-1`$, by the same identities. These savings increase to $`V`$, since this terminal rule costs at most $`R_n(T)`$ from the root. In particular $`V\ge0`$.

Define
```math
L(T)=(T+3)/10,\qquad U(T)=3(T+2),\qquad
D_x(u)=\frac{99(L(u)+2ux)+U(u)}{200},\qquad \epsilon=1/125.
```
For an underlying current channel $`i`$, use the cap
```math
M(e,T,h,i)=
\begin{cases}
U(T)&h=1,\\
L(T)&h=0,\quad e<2\ \text{or}\ i=b,\\
L(T)+2T&\text{otherwise}.
\end{cases}
```
Let $`\bar M`$ be the expectation of this cap under the primary belief. We will prove $`\mathcal S\bar M\le\bar M`$, so monotonicity starting from zero gives $`V\le\bar M`$.

Here is all the affine arithmetic for the bound. Each row expresses a nonnegative slack as $`a+d(T-1)`$ for $`T\ge1`$.

| Slack | $`a`$ | $`d`$ |
|---|---:|---:|
| $`U(T)-L(T)-2T`$ | $`33/5`$ | $`9/10`$ |
| $`U(T)-U(T+1)/2`$ | 3 | $`3/2`$ |
| $`U(T)-2T-U(1)/2`$ | $`5/2`$ | 1 |
| $`L(T)-D_\epsilon(T+1)`$ | $`3833/50000`$ | $`1379/50000`$ |
| $`L(T)+2T-D_1(T+1)`$ | $`9/80`$ | $`2091/2000`$ |
| $`L(T)-D_0(1)`$ | $`157/1000`$ | $`1/10`$ |
| $`L(T)-(2T+D_0(1))/100-99D_0(T+1)/100`$ | $`14629/200000`$ | $`3229/200000`$ |

* **Harvesting.** Every future cap is at most $`U`$ at its age. The second and third rows cover a nonsuccess and a success respectively, regardless of new energy.
* **Dry, wait or skip.** Condition on underlying $`i`$ for the estimate. The discounted continuation at next age $`u=T+1`$ is bounded by $`D_x(u)`$, where $`x=0`$ if next energy is below 2 and otherwise $`x=1-P_{ib}`$. This averages tomorrow's dry cap and harvesting cap exactly. If $`e<2`$, energy stays below 2. If $`i=b`$, then $`x\le\epsilon`$. The fourth and fifth rows cover all cases because $`D_x`$ increases with $`x`$. For a wait the current channel is hidden, but averaging this estimate uses precisely $`P^kP=P^{k+1}`$. No observation is given to the waiting controller.
* **Dry, send.** Next energy is at most 1. The two conditional savings are bounded by $`2T+D_0(1)`$ and $`D_0(T+1)`$. For $`i\ne b`$ each is at most $`L(T)+2T`$ by rows six and four. At $`i=b`$ use their actual mixture with $`p_b=1/100`$ and row seven.

Thus even the better post-probe action is capped pointwise, and both primary choices are capped in expectation. This proves the desired bound.

### Strict choices

The following comparisons are in savings, so larger is better.

1. At $`l`$, sending yields at least $`4p_l=1`$. Skipping yields at most $`D_\epsilon(3)=4947/12500<1`$.
2. At $`r`$, skipping leaves energy 2 at age 3. In either modulator state one may probe next slot and send on observing $`g`$. That next-slot value is at least $`(124/125)\cdot 6\cdot(99/100)>29/5`$. Thus skipping saves at least $`29/10`$ now, whereas sending saves at most
   ```math
   (4+D_0(1)+2D_0(3))/3=4987/3000<29/10.
   ```
3. A probe therefore saves at least $`(497/1000)(1+29/10)>19/10`$, using only $`l,r`$. Waiting saves at most
   ```math
   \frac{499D_\epsilon(3)+501D_1(3)}{1000}
   =5849457/3125000<19/10,
   ```
   since $`l,b`$ together have mass $`499/1000`$ and each predicts $`b`$ with probability at least $`124/125`$.

These strict inequalities prove the reversal. Both $`l,r`$ have mass $`497/1000`$. An upper threshold taking the required send action at $`1/4`$ must send at $`1/3`$ as well, a contradiction. Even allowing the threshold to use the entire pre-probe history would not resolve this conflict at a common history.

### Two ordered variants

First replace only $`p_s`$ by $`3/10`$. The increasing order is now $`b,l,s,r,g`$. The noiseless rows in order are point masses at $`b,b`$, the half-half mixture on $`l,r`$, and point masses at $`g,g`$. They are stochastically nondecreasing. Adding the common uniform component preserves every upper-tail comparison.

For a stronger variant retain $`p_s=3/10`$, use that same increasing order indexed $`0,\ldots,4`$ **only in this construction**, and put $`w=(2,497,2,497,2)`$, $`R=100000`$. Use
```math
K_{ij}=w_j R^{(i-2)(j-2)},\qquad Z_i=\sum_j K_{ij},\qquad P_{ij}=K_{ij}/Z_i.
```
The middle row is the required $`P_s`$. For $`i=0,1`$, the ratio of total weight outside column 0 to weight at 0 is at most $`998/(2R)<1/125`$. Hence the mass at 0 exceeds $`124/125`$. Reflection gives the required bound at $`g`$ for $`r`$. All hypotheses of the analytic argument hold.

For $`i<i'`$ and $`j<j'`$, the ratio $`P_{ij}P_{i'j'}/(P_{ij'}P_{i'j})`$ is $`R^{(i'-i)(j'-j)}>1`$. Thus every ordered minor of size two is positive (strict TP2). Summing these minor inequalities over columns below and above any nontrivial cutoff proves strict stochastic ordering. The positive weights $`w_i Z_i`$ satisfy detailed balance by symmetry of $`w_iK_{ij}`$. Normalizing them proves reversibility.

`bounds.py` verifies the displayed arithmetic and both ordered constructions using exact fractions. `ordered.json` stores $`K`$ multiplied rowwise by $`R^{2|i-2|}`$ to clear denominators. The checker reconstructs the rows from endpoint values and ratios, verifies all ordered minors for the tilted matrix and checks detailed balance. The Lean development treats the original instance. The two ordered variants follow from the paper proof here.
