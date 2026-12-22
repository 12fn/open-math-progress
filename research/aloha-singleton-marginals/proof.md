# Proof: which reception probabilities determine stability in slotted ALOHA?

This page proves Theorems 1 and 2 of the [README](README.md). Theorems 3 and 4, where the access probabilities may be chosen, are in [access.md](access.md). "The paper" means Naware, Mergen and Tong (2005). Its equations are cited with a P, so (P25) is equation (25) there. Numbers without a P are equations of this page.

## 1. Question and answer

Naware, Mergen and Tong, [*IEEE Transactions on Information Theory* 51 (2005)](https://doi.org/10.1109/TIT.2005.850060), p. 2643, §VI-B, immediately before (P25), write

> We conjecture that the marginal probabilities of success are sufficient to completely characterize the stability region for a fixed transmission probability.

**Theorem 1.** With the individual marginals of (P25), this is false. At fixed access $`(1,1,1)`$ there are two channels with the same individual marginals, even with pathwise dummy-packet dominance, for which an open neighborhood of $`(1/4,1/4,33/160)`$ is stable in one and disjoint from the closed stability region of the other.

For a transmitting set $`T`$ let $`W(T)\subseteq T`$ be the random set received. The data of (P25) are $`\Pr(i\in W(T))`$ for every $`i\in T`$ and $`T`$. Order $`k`$ data here means **through** order $`k`$, i.e. $`q_{R|T}=\Pr(R\subseteq W(T))`$ for $`1\le |R|\le k`$, $`R\subseteq T`$. Equation (P2) allows arbitrary $`R`$. With all orders, setting $`q_{\varnothing|T}=1`$, the probability of exactly $`B`$ is
```math
\sum_{B\subseteq R\subseteq T}(-1)^{|R|-|B|}q_{R|T}.
```
Indeed a realization containing $`B`$ contributes $`(1-1)^{|W(T)\setminus B|}`$ and all other realizations contribute zero. So for the reading "all subsets" there would be nothing to prove. Section 5 below gives a sharp order theorem under a coupling hypothesis.

Use infinite queues, slot-beginning lengths, i.i.d. Bernoulli arrivals independent across users, independent access attempts with fixed probabilities $`p_i`$ for nonempty users, and fresh memoryless reception randomness. All sources of randomness are independent except for the specified dependence inside a decoder draw. If $`S_i(t)`$ is a potential unit of service, (P5) reads
```math
Q_i(t+1)=(Q_i(t)-S_i(t))^+ + A_i(t).
```
A service bit at an empty queue is unused. *Stability* means convergence of the queue lengths to a proper joint law, as in (P8). The paper calls a system *substable* if its queue lengths stay bounded in probability, as in (P9), and *unstable* if it is not even substable. We check closure as in Definition 3 with the access vector held fixed throughout.

## 2. Two decoders

Draw the following coins **every** slot, even for users that will not transmit.

* In channel I, $`B_1,B_2`$ are independent fair bits. In channel C, $`B_1=B_2=B`$ for a fair bit $`B`$.
* $`D`$ is independent Bernoulli with parameter $`4/5`$ in either channel.

For every $`T`$ receive those $`i\in T\cap\{1,2\}`$ with $`B_i=1`$. Receive user 3 exactly when $`T=\{3\}`$ and $`D=1`$. This is a complete law of the form (P1). The marginals are $`1/2`$ for each of users 1 and 2 whenever transmitting, and $`4/5`$ alone or zero with company for user 3. For example, reception of both 1 and 2 given $`\{1,2\}`$ has probability $`1/4`$ in I and $`1/2`$ in C.

For $`T\subseteq T'`$ the same coins give $`W(T')\cap T\subseteq W(T)`$. Thus, starting in ordered states, adding dummy attempts in the larger system preserves queue order with the same arrivals. A positive queue in the smaller system also transmits in the larger one, and success there implies success here. An empty smaller queue has zero remaining after service. Iteration proves dominance for **every** persistent subset.

For any interior arrival vector the original chain on $`\mathbb N_0^3`$ is irreducible. With no arrivals and all coins successful for long enough, first queues 1 and 2 and then queue 3 drain. With all coins failing, prescribed arrivals build any target from zero. Each finite prescription has positive probability. Zero has a self-loop, giving aperiodicity.

## 3. Stationary service opportunities and actual stability

Use two-sided i.i.d. slot innovations indexed by $`\mathbb Z`$. The shift is ergodic (events depending on finite windows are independent at sufficiently large shifts, and such events approximate arbitrary events in probability). Every shift-equivariant measurable function of this sequence is stationary and ergodic by pulling invariant events back to the innovations.

Here is the strict-drift argument, including the late-arrival convention. For a jointly stationary ergodic pair $`(A,S)`$ of bit processes with $`\mathbb EA<\mathbb ES`$, put
```math
H(t)=\sup_{n\ge0}\left\{A(t-1-n)+
\sum_{u=t-n}^{t-1}(A(u)-S(u))\right\}.\qquad\text{(1)}
```
By the pointwise ergodic theorem applied backwards, the sum divided by $`n`$ has strictly negative limit, so this is a finite nonnegative integer almost surely, simultaneously at all times. The $`n=0`$ term at $`t+1`$ is $`A(t)`$, and the other terms have supremum $`H(t)+A(t)-S(t)`$. This proves the recursion. The construction is measurable, causal and shift-equivariant. If instead $`\mathbb EA>\mathbb ES`$, every finite initial queue driven by this pair tends to infinity almost surely, by the lower bound $`Q(0)+\sum_{u=0}^{t-1}(A(u)-S(u))`$ and the forward ergodic theorem.

For clarity, two queues with the same future inputs of negative mean net drift coalesce in finite time whenever the forward sums tend to $`-\infty`$. Run the larger initial queue with those inputs. Until it first has $`Q(t)\le S(t)`$ its increments are exactly $`A(t)-S(t)`$, so such a slot must occur. In that slot both queues reset to $`A(t)`$. This argument works after any finite random time since deleting a finite prefix preserves divergence of the sums.

Write $`a_1,a_2,b`$ for the three rates, with $`0<a_i<1/2`$ and $`0<b<1`$. Use (1) with $`S_i=B_i`$ for $`i=1,2`$. These autonomous queues ignore queue 3. In this stationary environment the potential service for user 3 is
```math
S_3(t)=D(t)\mathbf1_{\{Q_1(t)=Q_2(t)=0\}},\qquad
\mu=\mathbb ES_3(t)=\tfrac45\Pr(Q_1=Q_2=0).
```
The process $`(A_3,S_3)`$ is a joint factor of the i.i.d. innovations. In particular the mean here counts opportunities, including unused ones.

* If $`b<\mu`$, (1) for queue 3 completes a finite stationary **joint** process. Its present state uses only past innovations, so it has the intended Markov transitions. From any finite initial state, couple to it using the same future innovations. First the two autonomous coordinates coalesce, then the two copies of queue 3 coalesce by the same negative-drift argument. The probability of disagreement at time $`t`$ tends to zero, proving (P8).
* If $`b>\mu`$, couple the autonomous coordinates in just the same way. After their coalescence, the positive-drift lower bound applies to queue 3 with only a finite prefix lost. Thus $`Q_3(t)\to\infty`$ almost surely from every finite initial state, so the system is not even substable, (P9).

No critical-drift theorem is needed.

## 4. The gap

A single autonomous queue with arrival probability $`a`$ has stationary masses $`z=\Pr(Q=0)`$ and $`h=\Pr(Q=1)`$. Stationarity applied to $`\min(Q,K)`$ and then bounded convergence on its one-step **difference** give $`a=(1-z)/2`$ (the difference is bounded by one, and the current bit is independent of the queue). Flux across $`\{0\}`$ gives $`az=h(1-a)/2`$. Thus
```math
z=1-2a,\qquad h=2az/(1-a).
```
Across subsequent adjacent levels the mass ratio is $`a/(1-a)`$ by the same flux argument. At $`a=1/4`$ we get $`z=1/2`$, $`h=1/3`$.

In I the two stationary queues are independent by (1), so $`\mu_I=(4/5)z_1 z_2`$. In C at equal rates let $`\mathcal B`$ be the whole past shared bit history through slot $`t-1`$. The queues at $`t`$ are conditionally i.i.d. given $`\mathcal B`$, since (1) then uses independent arrival histories with the same law. For $`G=\Pr(Q_1(t)=0\mid\mathcal B)`$ the joint empty probability is $`\mathbb EG^2`$. Conditioning down to $`B(t-1)`$ gives
```math
g_0=(1-a)z,\quad g_1=(1-a)(z+h),\qquad
\mathbb EG^2\ge (g_0^2+g_1^2)/2 .
```
Here the state just before that bit is independent of it, and zero after the slot requires no late arrival. The inequality is conditional Jensen. At the test point $`g_0=3/8`$, $`g_1=5/8`$, hence
```math
\mu_I=\frac15 < \frac{33}{160} < \frac{17}{80}
=\frac45\,\frac{(3/8)^2+(5/8)^2}{2}\le\mu_C .\qquad\text{(2)}
```
The two displayed strict gaps each equal $`1/160`$.

To see separation in the full space, use the continuous formula for $`\mu_I`$. In C for unequal $`a_1,a_2`$ increase both rates to $`a=\max(a_1,a_2)`$ using the same i.i.d. arrival uniforms for each respective stream. Formula (1) is nondecreasing in arrivals, so the equal-rate lower bound evaluated at this $`a`$ is still a lower bound. It too is continuous here. Thus an open ball satisfies the strict inequalities, establishing Theorem 1 even after closure. We do not identify $`17/80`$ with the actual threshold.

### A second derivation, used in Lean

Start the autonomous queues independently with their stationary **individual** laws at rate $`1/4`$. Their single strict CDF is $`F(0)=0`$, $`F(i)=1-\frac12(1/3)^{i-1}`$ for $`i\ge1`$. Under service bit $`s`$ the preimage cutoff of $`Q'<i`$ is zero for $`i\le A`$, and $`i-A+s`$ otherwise. Averaging over the late arrival gives a CDF $`g_s(i)`$ with $`g_1\ge g_0`$ and $`(g_0+g_1)/2=F`$. Thus on the product CDF the shared transition exceeds the independent transition by
```math
(g_1(i)-g_0(i))(g_1(j)-g_0(j))/4.
```
The joint CDF transition preserves pointwise order because it averages preimage values. Induction gives the same lower bound over the product at every positive time. Taking $`i=j=1`$ gives (2) in the limit by the coalescence just proved. This start is used only in this argument. The 24-step computation in `checks/check.py` starts from empty queues.

## 5. A sharp marginal-order theorem

Here is a generalization with explicit hypotheses. Fix $`N\ge2`$ and **any** access vector $`p\in(0,1]^N`$. Restrict to channels whose full queue chain is irreducible on $`\mathbb N_0^N`$ for interior rates and which satisfy the following condition.

**Nested coupling.** Whenever $`T\subseteq T'`$, the two reception laws can be coupled so that $`W(T')\cap T\subseteq W(T)`$ almost surely. The coupling may depend on the two sets. This is a hypothesis about joint laws, stronger than merely decreasing individual success probabilities.

**Theorem 2.** In this class the least order sufficient in the worst case to determine the closure of stable rates in $`(0,1)^N`$ is $`N-1`$ (closure taken in $`[0,1]^N`$).

For $`N=2`$ the sufficiency half is Lemma 1 of Naware et al., whose hypotheses $`q_{i|\{i\}}\ge q_{i|\{1,2\}}`$ are then equivalent to nested coupling.

The restriction to interior input rates before closure is explicit. For instance zero arrival in a coordinate would violate irreducibility on the full orthant. Aperiodicity in the interior follows from the zero self-loop. Theorem 1 is independent of the following upper-bound argument.

### 5.1. Upper bound by admitting one queue at a time

This is a saturation argument in the tradition of Szpankowski's [fixed-access collision result](https://doi.org/10.2307/1427448) and of §VI-B of the paper. There (P26)–(P28) and Theorem 5 give the inner bound: rates that pass such a test are stable. That half is not new. We give the whole argument because an inner bound alone would not establish the order claim. Related tests that decide both stability and instability are due to [Borst, Jonckheere and Leskelä](https://arxiv.org/abs/1001.1560) and to [Ozawa](https://arxiv.org/abs/1208.3043), see [PRIOR_WORK.md](PRIOR_WORK.md).

Let $`M`$ be all users. In the system indexed by $`J\subseteq M`$ keep only queues in $`J`$ and regard all of $`M\setminus J`$ as permanently backlogged, attempting at their ordinary probabilities. Call $`J`$ viable at rates $`\lambda_J`$ if the laws from empty of these retained queues form a tight family over all times. The empty set is viable.

Two elementary facts will be useful.

1. With the same access coins and ordered arrivals (couple by uniforms), bigger queues and more forced backlogs preserve the order of retained lengths. Indeed the attempted sets are nested, so use the specified pair coupling afresh given the states and attempts. On common coordinates this is exactly the one-step argument of §2. It also works when one extra queue has real length but attempts even when empty in the larger system. The smaller chain in such a comparison has its prescribed conditional transition law given the past.
2. Viability is equivalent to existence of an invariant probability. An invariant law dominates the empty start by fact 1. Conversely tightness gives a convergent subsequence of the Cesàro averages of the laws by diagonal extraction on the countable space. Tightness makes the limit a probability and gives total variation convergence along this subsequence. Applying the transition kernel changes an average by at most $`1/n`$ in total variation, proving invariance.

For precision about reduced chains, any invariant probability is unique and gives an ergodic stationary chain here. By the countable-state Markov chain decomposition, invariant probabilities are supported on closed positive recurrent classes (a state of positive stationary mass is recurrent by recurrence of the shift, with finite mean return time by the return-time formula). Any such class contains zero. In fact take a state of minimum total retained length in the class. If positive, no retained departure can have positive probability there, since no arrivals independently has positive probability. Consequently the currently nonempty retained users are all blocked, even when more users become nonempty, by fact 1 applied to attempts and reception. They remain blocked forever and grow by their positive-rate arrivals, contradicting recurrence. Thus the minimum is zero. There is at most one such class and the stationary law on it is ergodic by irreducibility. In particular, for the full chain viability is stability by the irreducible aperiodic countable-chain convergence theorem, and stability implies tightness directly.

For viable $`J\ne M`$ run its stationary version and let $`m_i(J)`$ be the mean success per slot of a saturated $`i\notin J`$ (including the probability of attempting). Dependence on $`\lambda_J`$ is understood. Slot marks including attempts, joint receptions and independent extra arrivals can be taken jointly stationary ergodic with this process. Indeed take the two-sided stationary Markov chain with marks drawn by the slot kernel from each current state, giving the next state. This consistent process exists by the usual extension theorem. The chain of pairs (current state, discrete slot mark) is irreducible on its stationary support: after the marked transition, reach any desired supported state in the recurrent class and then take its desired positive-probability mark. Hence its stationary shift is ergodic. All mark alphabets needed here are finite.

Test a rate vector by starting with $`J=\varnothing`$ and adjoining one $`i\notin J`$ at a time subject to
```math
\lambda_i < m_i(J).\qquad\text{(3)}
```
Let $`L`$ be the vectors for which some order reaches $`M`$.

**Sufficiency.** When (3) holds, run a real queue $`i`$ using its saturated service marks and independent arrivals at $`\lambda_i`$. It transmits dummies at empty according to its attempt coin. Formula (1) gives a finite stationary version jointly with $`J`$. The past-based construction leaves the next slot kernel unchanged conditional on the current reduced state and the past. This system dominates the one with $`J\cup\{i\}`$ retained started from zero, by fact 1 (the larger system forces $`i`$ to be backlogged for access). So $`J\cup\{i\}`$ is viable. This proves that the test is well defined along every successful prefix and $`L`$ consists of stable vectors.

**Necessity up to closure.** Suppose $`v`$ is stable and $`0<\lambda_i<v_i`$ for every $`i`$. At any viable prefix $`J\ne M`$ at $`\lambda_J`$, some remaining user must pass (3). Otherwise $`v_i>\lambda_i\ge m_i(J)`$ for every $`i`$ outside $`J`$. Consider the full chain with mixed rates $`\lambda_J,v_{M\setminus J}`$. It is viable by comparison with $`v`$, hence positive recurrent and irreducible.

In the stationary saturated environment for $`J`$, give the outside users arrivals of their respective rates $`v_i`$. For each, cumulative arrivals minus cumulative saturated successes tend to $`+\infty`$ almost surely by ergodicity. The joint infimum over all times and all these finitely many users is finite below almost surely. Thus for some deterministic positive integer $`K`$ there is positive probability all the cumulative sums, including at time zero, stay strictly above $`-K`$. Start the mixed full system with the stationary $`J`$ state and length $`K`$ at each outside user. Use the same marks while all outside users are nonempty. On this event their lengths stay positive forever by induction, so the coupling never breaks. This contradicts almost-sure hitting of zero from every finite state. The argument uses only future marks generated from the sampled initial state, without conditioning the chain's law on the positive-probability event.

Hence $`\lambda\in L`$ by induction. Every stable interior $`v`$ can be approximated by such $`\lambda`$, so the closure of $`L`$ is exactly the closed stability region.

**Data used.** For proper $`J`$, given attempts $`T`$ we need the distribution of $`W(T)\cap J`$ to form its transition kernel. Inversion within $`T\cap J`$ uses only orders through $`|J|`$. Once the stationary law is known, $`m_i(J)`$ is an average of singleton probabilities with the attempt weights. Even the last addition needs no transition kernel for the full chain. Thus order $`N-1`$ suffices. The argument determines a region mathematically and makes no assertion of efficient computation.

### 5.2. Lower bound by varying a single joint interaction

Let $`m=N-1\ge2`$. For users $`1,\ldots,m`$ draw a vector $`B\in\{0,1\}^m`$ fresh each slot. Compare the uniform law with
```math
P_\epsilon(B=u)=2^{-m}\left(1+\epsilon\prod_{i=1}^m(2u_i-1)\right),
\qquad 0<\epsilon<1.\qquad\text{(4)}
```
All masses are positive and summing over even one coordinate cancels the second term. Hence all proper subvectors are uniform. Use the corresponding bit for each transmitting user among the first $`m`$, regardless of company. The last user succeeds only alone with independent probability $`4/5`$. These laws agree through order $`m-1`$ for **every** transmitting set, including those containing the last user. They have nested coupling by the same marks, and the irreducibility paths of §2 still work by requiring all access coins on. For $`m=2`$ the endpoint $`\epsilon=1`$ is also permitted and gives channel C, with positive all-zero and all-one atoms.

Take independent Bernoulli arrivals $`0<a_i<r_i=p_i/2`$ for $`i\le m`$. Their autonomous queues have potential service $`U_i B_i`$, with $`U_i`$ the independent attempt coin of mean $`p_i`$, drawn even at empty. As in §4, their individual stationary masses at zero and one are
```math
z_i=1-a_i/r_i,\qquad h_i=\frac{a_i z_i}{r_i(1-a_i)}.
```
Let $`f_i(q)=1-p_i\mathbf1_{\{q>0\}}`$. Given the present queues, $`\prod_i f_i(Q_i)`$ is the probability none of the first $`m`$ attempts. Write $`c=4p_N/5`$. The last queue has mean opportunity under the uniform law
```math
\mu_0=c\prod_{i=1}^m(1-p_i(1-z_i)).
```
We claim that under (4)
```math
\mu_\epsilon \ \ge\
\mu_0+c\epsilon\,2^{-m}\prod_{i=1}^m\left[p_i^2(1-a_i)h_i\right].\qquad\text{(5)}
```

To prove it, start the first $`m`$ queues in independent stationary individual laws. At a fixed positive horizon $`t`$, replace the uniform slot laws by (4) one at a time, **most recent slot first**. For a replacement in slot $`s<t`$, freeze the initial lengths, all arrivals and attempts, and all other service vectors through $`t-1`$. The observable $`\prod_i f_i(Q_i(t))`$ is then a product $`\prod_i F_i(B_i(s))`$, each factor nondecreasing in its bit by the scalar recursion. The change in conditional expectation under this replacement is exactly
```math
\epsilon 2^{-m}\prod_i (F_i(1)-F_i(0))\ \ge 0
```
by expanding the sum in (4). At the first replacement $`s=t-1`$ the histories across users are independent. The $`i`$th difference is $`p_i`$ exactly on the event of length one, attempt coin on, and no late arrival, and zero otherwise. Its expectation is $`p_i^2 h_i(1-a_i)`$. Independence gives the asserted product gain, and subsequent replacements cannot decrease it. This proves the bound at every positive horizon, with the factor $`c`$ accounting for the last user's attempt and decoder coin. Coalescence in each autonomous coordinate as in §3 transfers it to stationarity.

The gain is positive, and both the baseline and the explicit lower bound are continuous in the first $`m`$ rates. For example take $`a_i=p_i/4`$ and choose the last rate midway between the two expressions. It lies strictly in $`(0,1)`$ since the upper expression is at most $`\mu_\epsilon\le1`$. The argument of §3, now with $`m`$ autonomous queues and the current attempt coins in the service indicator, again proves opposite stability behavior on an open set. This establishes necessity of order $`N-1`$. For $`N=2`$ even order zero fails: independent decoders with fixed success probabilities $`q_i\in(0,1)`$ regardless of company reduce to separate queues of potential means $`p_i q_i`$. Vary one $`q_i`$ and choose an arrival rate strictly between the resulting means, with the other queue strictly subcritical. The same drain, build and drift arguments apply.

In particular the missing statistic in the three-user example already occurs in the joint response to a pair. Even with all the individual probabilities specified, the time fraction when a third user faces no competitors can change.

### 5.3. Strictness, and what a finite-time computation measures

In fact (5) is strict for the stated laws, including the shared pair. At horizons $`t\ge2`$ also consider the second replacement, at $`t-2`$. Before it the queues at that slot have the independent stationary individual laws. Require them all to be one, all their attempt coins in slot $`t-2`$ to be on, no arrivals to them in either of the last two slots, and all bits at $`t-1`$ to be zero. This event has a fixed positive probability independent of the horizon (the most recent vector has already been replaced). Then each difference for the second replacement equals $`p_i`$. This adds a strictly positive horizon-independent term beyond (5), which persists in the limit.

The finite-horizon service means **from empty** instead approach the respective stationary means from above. To see monotonicity compare starts at $`-t-1`$ and $`-t`$ with identical innovations thereafter and observe at zero. The earlier start has weakly larger queue lengths. The comparison is strict in expectation for each finite $`t`$ because with positive probability the extra slot has an arrival to the first queue and none to the others, and then no queue has an arrival or a service through slot $`-1`$. The observable then differs by $`p_1>0`$. Coalescence yields the limits. So a finite-time comparison alone would not establish (2).
