# The region when the access probabilities may be chosen

> **Status:** written by the AI referee of this project. Two further AI agents went through the proofs line by line and agree, and so does a third on our other machine. One of them made the condition $`0<q_i<1`$ at the end explicit. No human review. Nothing on this page is in Lean. `python3 audit-opus/witness_check.py` checks the numbers of part (b) in exact fractions.

The notation is that of [proof.md](proof.md), whose equations are cited as (1) to (5). Equations of Naware, Mergen and Tong are cited with a P. For a reception law and an access vector $`p`$, consider the arrival rates that are stable at $`p`$. Let $`\mathfrak S_{\rm ALOHA}`$ be the region defined in the paragraph after Definition 3 of the paper: the rates for which **some** $`p\in[0,1]^N`$ gives a stable network. The results below hold with or without taking the closure of this set.

## Theorem 3: individual probabilities are not enough

**Theorem 3.** There are two three-user reception laws with the same individual success probabilities (P25), with dominance under dummy packets in every slot, and with this property: an open neighbourhood of a rate vector $`\lambda`$ is stable in the second law at one access vector $`p^*`$, while in the first law every rate vector in it is unstable at **every** $`p\in[0,1]^3`$. One can take

* **(a)** the channels I and C of Theorem 1, with $`\lambda=(1/4,1/4,33/160)`$ and $`p^*=(1,1,1)`$;
* **(b)** two laws in which every reception outcome has probability strictly between 0 and 1, with $`\lambda=(1/4,1/4,53/250)`$ and $`p^*=(99/100,99/100,99/100)`$.

So the individual probabilities determine neither the region at the fixed vector $`p^*`$ nor $`\mathfrak S_{\rm ALOHA}`$.

**The laws.** Both parts use one family with parameters $`0\le\epsilon\le1`$ and $`0\le\delta<4/5`$. In each slot draw $`(B_1,B_2)`$ with

```math
\Pr\big((B_1,B_2)=(u_1,u_2)\big)=\tfrac14\big(1+\epsilon(2u_1-1)(2u_2-1)\big)
```

and an independent $`V`$, uniform on $`[0,1]`$. For $`i\le2`$, a transmitting user $`i`$ succeeds exactly when $`B_i=1`$. A transmitting user 3 succeeds exactly when $`V<4/5`$ if alone, and exactly when $`V<\delta`$ in company. The individual probabilities are $`1/2`$ for users 1 and 2, and $`4/5`$ alone or $`\delta`$ in company for user 3. They do not depend on $`\epsilon`$. The same draws give $`W(T')\cap T\subseteq W(T)`$ for $`T\subseteq T'`$, which is dominance.

In part (a), $`\delta=0`$, with $`\epsilon=0`$ for channel I and $`\epsilon=1`$ for channel C. In part (b), $`\delta=1/100`$, with $`\epsilon=0`$ for the first law and $`\epsilon=9/10`$ for the second. In (b) every outcome has positive probability, and the smallest one is $`\frac{1-9/10}4\cdot\frac1{100}=\frac1{4000}`$.

**Service opportunities.** Let $`U_i`$ be the access coin of user $`i`$, with mean $`p_i`$, drawn in every slot. Queues 1 and 2 are autonomous, with potential service $`U_iB_i`$ of mean $`p_i/2`$. Put $`f_i(q)=1-p_i\mathbf 1_{\{q>0\}}`$, the probability that user $`i`$ does not transmit when its queue has length $`q`$. If queues 1 and 2 are stationary, let $`\sigma=\mathbb E f_1(Q_1)f_2(Q_2)`$ be the probability that neither transmits. The mean opportunity of user 3 is

```math
\mu=p_3\Big[\delta+\big(\tfrac45-\delta\big)\sigma\Big].
```

As in §3 of proof.md, when queues 1 and 2 have positive arrival rates $`a_i<p_i/2`$, the network is stable if the arrival rate $`b`$ of user 3 is below $`\mu`$, and $`Q_3\to\infty`$ almost surely if $`b>\mu`$. The only change there is that the potential service bits now contain the access coins.

**First law, all access vectors at once.** Let $`0<a_1,a_2<1/2`$.

* *Both $`p_i>2a_i`$.* Arrivals and departures of queue $`i`$ balance, so $`a_i=\frac{p_i}2\Pr(Q_i>0)`$. Hence $`\Pr(Q_i>0)=2a_i/p_i`$ and $`\mathbb E f_i(Q_i)=1-2a_i`$, **whatever $`p_i`$ is**. For $`\epsilon=0`$ the two queues are independent, so $`\sigma=(1-2a_1)(1-2a_2)`$ and
  ```math
  \mu\le M(a_1,a_2):=\delta+\big(\tfrac45-\delta\big)(1-2a_1)(1-2a_2).
  ```
  So the network is unstable when $`b>M(a_1,a_2)`$.
* *$`0<p_i\le 2a_i`$ for $`i=1`$ or $`i=2`$.* Queue $`i`$ alone is an irreducible aperiodic chain on $`\mathbb N_0`$. A stationary law would give $`a_i=\frac{p_i}2\Pr(Q_i>0)`$, hence $`\Pr(Q_i=0)\le0`$. This is impossible for an irreducible chain. So there is none, $`\Pr(Q_i=x)\to0`$ for each $`x`$, and the network is not even substable, (P9).
* *$`p_i=0`$ for $`i=1`$ or $`i=2`$.* That queue only receives arrivals and grows without limit.

So every rate vector with $`0<a_1,a_2<1/2`$ and $`b>M(a_1,a_2)`$ is unstable at all $`p\in[0,1]^3`$. This is an open condition, since $`M`$ is continuous. In part (a), $`M(\frac14,\frac14)=\frac45\cdot\frac14=\frac15<\frac{33}{160}`$. In part (b), $`M(\frac14,\frac14)=\frac1{100}+\frac{79}{400}=\frac{83}{400}<\frac{53}{250}`$.

**Second law.** In part (a), Theorem 1 gives an open neighbourhood of $`\lambda`$ that is stable at $`p^*=(1,1,1)`$. In part (b), take $`p_i=99/100`$ and $`a_i=1/4`$. In the notation of §5.2 of proof.md,

```math
r=\tfrac{99}{200},\qquad z=1-\tfrac{1/4}{r}=\tfrac{49}{99},\qquad h=\frac{z/4}{r\cdot 3/4}=\tfrac{9800}{29403},\qquad p^2(1-a)h=\tfrac{49}{200}.
```

The bound (5) there, divided by its factor $`c`$, bounds the probability that users 1 to $`m`$ are all silent. With $`m=2`$ it gives

```math
\sigma\ge\frac14+\frac{9}{10}\cdot\frac14\Big(\frac{49}{200}\Big)^2=\frac{421609}{1600000},
\qquad
\mu\ge\frac{99}{100}\Big[\frac1{100}+\frac{79}{100}\cdot\frac{421609}{1600000}\Big]=\frac{3455803989}{16000000000}>0.21598>\frac{53}{250}.
```

So the network is stable at $`\lambda`$. The lower bound (5) is continuous in $`a_1,a_2`$, so an open neighbourhood of $`\lambda`$ is stable too. $`\square`$

The exact limit for user 3 in the second law of (b) at this $`p`$ is numerically $`0.2269123`$.

## Theorem 4: the order is still N − 1

**Theorem 4.** Fix $`N\ge2`$. Take the class of reception laws of Theorem 2, with irreducibility required at every $`p\in(0,1]^N`$. The least order of marginals that always determines the closure of the set of rates in $`(0,1)^N`$ that are stable at some $`p\in[0,1]^N`$ is $`N-1`$.

**Order $`N-1`$ is enough.** An access vector with a zero entry stabilises no rate vector in $`(0,1)^N`$, because that user's queue is never served. For $`p\in(0,1]^N`$ let $`S_p`$ and $`S'_p`$ be the stable sets in $`(0,1)^N`$ of two laws that agree through order $`N-1`$. By Theorem 2, $`\overline{S_p}=\overline{S'_p}`$ for each $`p`$. The closure of a union depends only on the closures of its members, that is, $`\overline{\bigcup_pS_p}=\overline{\bigcup_p\overline{S_p}}`$. So the two closed regions are equal.

**Order $`N-2`$ is not enough for $`N\ge3`$.** Use the laws (4) of proof.md with $`m=N-1`$ and $`0<\epsilon<1`$, and compare with the uniform law. They agree through order $`N-2`$. They have nested coupling and are irreducible at every $`p\in(0,1]^N`$. Let $`0<a_i<1/2`$ for $`i\le m`$, and let $`b`$ be the arrival rate of the last user.

For the uniform law the first $`m`$ queues are independent. As in the proof of Theorem 3, $`\mathbb E\prod_i f_i(Q_i)=\prod_i(1-2a_i)`$ whenever all $`p_i>2a_i`$, and otherwise the network is unstable. So no $`p`$ is stable when

```math
b>\tfrac45\prod_{i\le m}(1-2a_i).
```

For the law with $`\epsilon`$ at $`p=(1,\ldots,1)`$, (5) gives

```math
\mu_\epsilon\ge\tfrac45\Big[\prod_{i\le m}(1-2a_i)+\epsilon\,2^{-m}\prod_{i\le m}(1-a_i)h_i\Big],
```

where $`h_i>0`$ is the probability that queue $`i`$ has length one. This is strictly larger. Both sides are continuous in the $`a_i`$, so there is an open set of rates between them. Those rates are stable at some $`p`$ for one law and at no $`p`$ for the other.

**Order $`0`$ is not enough for $`N=2`$.** Order zero carries no information. Let the two users succeed independently with probabilities $`q_1,q_2\in(0,1)`$, whatever the company. The queues are separate, and rates $`\lambda_i<p_iq_i`$ are stable. The closure of the region over all $`p`$ is $`[0,q_1]\times[0,q_2]`$, which depends on $`q_1`$ and $`q_2`$. $`\square`$
