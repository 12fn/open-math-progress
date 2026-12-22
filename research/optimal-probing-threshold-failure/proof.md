# Proofs

The five-state example has its own page, [five-state.md](five-state.md). Sections 2 to 4 and 6 below were added by the referee. A second session of the same vendor's model checked them. The two-state example in Section 5 was written by that second session, after a floating-point example by the referee, and no referee has read it.

## 1. The model and one error bound

We use equation (7) of [arXiv:2201.02787v2](https://arxiv.org/pdf/2201.02787v2#page=7). A state is $`(E,T,\tau,C_{\mathrm{prev}},H)`$: stored energy, age, slots since the last probe, channel state seen then, and harvesting state $`H_1`$ (harvesting) or $`H_2`$ (dry). The discount factor is $`\alpha`$, the battery holds $`B`$ units, a probe costs $`E_p`$ and a transmission $`E_s`$. The channel is a Markov chain with matrix $`P`$, independent of the harvesting chain. The probability of going from $`H_1`$ to $`H_2`$ is $`h_{12}`$, and back $`h_{21}`$.

In each slot the controller waits or, if $`E\ge E_p+E_s`$, probes. Waiting costs $`T`$. The probe shows channel state $`i`$ with probability $`(P^\tau)_{C_{\mathrm{prev}},i}`$. Then skipping costs $`T`$, and sending costs $`T(1-p_i)`$ on average. After a success the next age is 1, otherwise it is $`T+1`$. Energy that arrives in the slot is added after the energy is spent, up to $`B`$. Let $`J^*`$ be the optimal discounted cost.

**Never sending.** From age $`u`$ this costs

```math
N(u)=\sum_{j\ge0}\alpha^j(u+j)=\frac{u}{1-\alpha}+\frac{\alpha}{(1-\alpha)^2}.
```

So $`0\le J^*\le N`$.

**Savings.** It is often easier to count what is saved compared with never sending. The identities $`N(T)=T+\alpha N(T+1)`$ and $`N(T)-\alpha N(1)=T/(1-\alpha)`$ show that a success at age $`T`$ saves $`T/(1-\alpha)`$. Waiting, skipping and failing save nothing by themselves. All future savings are discounted. Total savings from age $`u`$ are at most $`N(u)`$.

**Finite horizons.** Let $`J_n`$ be the optimal cost of the first $`n`$ slots alone. All costs are nonnegative, and the cost in slot $`j`$, counted from 0, is at most $`T+j`$ under any policy. Hence, from age $`T`$,

```math
J_n\le J^*\le J_n+\alpha^nN(T+n).
```

The same holds for the best cost after a prescribed first action. So a finite computation with exact or outward-rounded arithmetic gives rigorous bounds for the infinite horizon. The program `checks/second_check.py` uses exactly this, on all states that can be reached from the starting state, with no cut-off for the age. The referee's `audit-opus/enclose.py` works differently: it iterates (7) once from 0, rounding down, and once from $`N`$, rounding up, and the true value lies between because the equation is monotone.

## 2. Three states with the paper's other settings

The channel states $`x,y,g`$ have

```math
p=\Bigl(\frac25,\frac12,\frac9{10}\Bigr),\qquad
P=\frac1{10}\begin{pmatrix}8&2&0\\1&1&8\\0&1&9\end{pmatrix}.
```

Each row is stochastically larger than the one before, and every ordered two-by-two minor is nonnegative. The chain moves only between neighbours, so it is reversible.

Everything else is as stated in §VI-C of the paper: $`B=9`$, $`E_p=E_s=1`$, $`h_{12}=h_{21}=3/10`$, and one unit arriving with probability $`2/5`$ in each harvesting slot.

| | $`\alpha=9/10`$, state $`(3,6,6,g,H_2)`$ | $`\alpha=4/5`$, state $`(3,4,4,y,H_2)`$ |
|---|---:|---:|
| cost of waiting minus cost of probing, at least | 0.88466 | 0.92370 |
| at $`p=2/5`$: skip / send | 69.38177 / 65.45137, **send** | 25.39375 / 23.29965, **send** |
| at $`p=1/2`$: skip / send | 56.04245 / 57.26532, **skip** | 18.92482 / 20.15064, **skip** |
| at $`p=9/10`$: skip / send | 53.62346 / 43.50345, **send** | 17.98939 / 13.99071, **send** |

These are the referee's values, correct to within 0.00002. All three observations have positive probability. The second program confirms all the strict comparisons independently. Its error bound at $`\alpha=9/10`$ is 0.21, after 80 slots, which is small enough for the signs. At $`\alpha=4/5`$ it is 0.0006.

This disproves Conjecture 5 for the discounted problem. The minima in each column (65.45, 56.04, 43.50 and 23.30, 18.92, 13.99) do decrease as $`p`$ grows, so this example says nothing against Conjecture 3.

**Are such states ever visited?** In a floating-point computation (`audit-opus/reach.py`) the optimal policy, started with a full battery at age 1, keeps visiting both. At $`\alpha=9/10`$ it is in state $`(3,6,6,g,H_2)`$ in about 0.12% of the slots, and about 0.5% of the slots have a probe in some state with a reversal. At $`\alpha=4/5`$ such probes occur in only about 0.08% of the slots. These frequencies are not proved.

## 3. The same channel, by hand

**Claim.** Take the same $`p`$ and $`P`$, $`\alpha=1/2`$, $`E_p=E_s=1`$, any $`B\ge3`$, any $`h_{12}`$, any arrival law, and $`h_{21}<313/12500=0.02504`$. At $`(3,2,1,x,H_2)`$ probing is strictly optimal. Sending is strictly optimal on seeing $`x`$ (where $`p=2/5`$), and skipping is strictly optimal on seeing $`y`$ (where $`p=1/2`$). These have probabilities $`4/5`$ and $`1/5`$.

**Proof when no energy ever arrives** ($`h_{21}=0`$). We count savings. A success at age $`T`$ saves $`2T`$.

Three units pay for at most one transmission. After a skipped probe two units are left, which is one more probe followed by a send. After a send at most one unit is left, which is useless.

The average success probability one slot after seeing $`x,y,g`$ is $`Pp=(0.42,\,0.81,\,0.86)`$. Two slots after $`x`$ it is $`(P^2p)_x=0.498`$.

After a skip at age $`T`$ in state $`c`$, the only plan of any use is to probe and send $`n`$ slots later, for some fixed $`n\ge1`$. Nothing is learned while waiting, and after the second probe nothing is gained by keeping the last unit. This saves $`2^{-n}\cdot2(T+n)(P^np)_c`$. The value of skipping is the largest of these numbers.

* **On $`x`$ at age 2.** Sending saves $`4\cdot0.4=1.6`$. Skipping saves $`1.26`$ with $`n=1`$, $`0.996`$ with $`n=2`$, and at most $`0.9\cdot1.25=1.125`$ with $`n\ge3`$. Sending wins by $`17/50`$.
* **On $`y`$ at age 2.** Sending saves $`4\cdot0.5=2`$. Skipping saves $`3\cdot0.81=2.43`$ with $`n=1`$, at most $`1.8`$ with $`n=2`$, and at most $`1.125`$ with $`n\ge3`$. Skipping wins by $`43/100`$.
* **Probing now** therefore saves $`0.8\cdot1.6+0.2\cdot2.43=1.766`$.
* **Waiting one slot, then probing at age 3.** The states are seen with probabilities $`(0.66,\,0.18,\,0.16)`$. The best actions save $`2.4`$ (send), $`3.24`$ (skip) and $`5.4`$ (send). With the discount this is $`\frac12(0.66\cdot2.4+0.18\cdot3.24+0.16\cdot5.4)=1.5156`$.
* **Waiting two slots.** The probabilities are $`(0.546,\,0.166,\,0.288)`$, and the best actions at age 4 save $`3.2`$, $`4.05`$ and $`7.2`$. With the discount this is less than $`1.1233`$.
* **Waiting three or more slots.** The single transmission saves at most $`0.9\cdot1.25=1.125`$.

So probing wins by $`1.766-1.5156=313/1250=0.2504`$.

**When energy may arrive.** Compare each action with its value in the dry case. It saves at least as much, because the dry plan is still possible. It saves at most $`10\,h_{21}`$ more. To see this, follow any policy until the first harvesting slot. Up to then its savings are at most the dry value. The first harvesting slot comes $`n`$ slots later with probability at most $`h_{21}`$. From then on at most $`N(2+n)=2n+6`$ is saved, discounted by $`2^{-n}`$. And

```math
\sum_{n\ge1}2^{-n}(2n+6)=4+6=10.
```

Each of the three gaps $`313/1250`$, $`17/50`$, $`43/100`$ is larger than $`10\,h_{21}`$ when $`h_{21}<313/12500`$. ∎

`audit-opus/three_state.py` checks the numbers in exact fractions. `checks/second_check.py` finds the three gaps again from equation (7), to nine digits, and also confirms the reversal at $`h_{21}=1/40`$ with $`B=4`$.

## 4. Two states that change slowly

The states are "bad" with $`p=2/5`$ and "good" with $`p=9/10`$, the two values used in the paper. The channel changes with probability $`1/100`$ per slot in either direction. Take $`\alpha=9/10`$, $`B=2`$, $`E_p=E_s=1`$, one unit arriving in every harvesting slot, $`h_{12}=1/2`$ and $`h_{21}=1/20`$. At $`(2,2,2,\text{bad},H_1)`$:

| state seen | probability | skip | send | best |
|---|---:|---:|---:|---|
| bad, $`p=2/5`$ | 0.9802 | 78.23861 | 77.92611 | **send**, by at least 0.3124 |
| good, $`p=9/10`$ | 0.0198 | 56.92770 | 57.06905 | **skip**, by at least 0.1413 |

Waiting costs at least 0.3089 more than probing. So a threshold can fail with only two channel states. The referee proved this with two separate programs, `enclose.py` and `two_state.py`. The second session's program confirms it with an error bound of 0.03.

The state comes back under the optimal policy. The optimal play is to probe, usually see "bad", and send. If this succeeds and harvesting goes on, one unit is left at age 1. The next slot must be a wait, one unit arrives, and with harvesting still on the system is in the same state again.

The paper's own two-state channel changes with probability $`1/10`$, not $`1/100`$. At this one state, with $`1/10`$ in place of $`1/100`$, the same programs show that the usual order holds. We do not know whether a reversal occurs there for other settings, see [CONJECTURES.md](CONJECTURES.md).

## 5. The second half of Conjecture 3

Conjecture 3 of the paper says that the value function is increasing in $`T`$, and that the best cost after a probe, $`W^*(E,T,C,H)`$, is decreasing in $`p(C)`$. The second part fails.

**In the five-state example.** At $`(3,2,C,H_2)`$ the best cost is about $`3.977`$ when $`p(C)=1/2`$ but about $`3.030`$ when $`p(C)=1/3`$. Over ten slots the gap is more than $`0.94`$, far above the tail bound $`13/512`$. The referee noticed this. It uses the value $`1/2`$ of the first success probability in [five-state.md](five-state.md), and does not hold for the two ordered variants there, where that value is $`3/10`$.

**With two states, by hand.** Let the channel alternate strictly between a state $`a`$ with $`p_a=1/10`$ and a state $`b`$ with $`p_b=1`$. Take $`\alpha=3/5`$, $`E_p=E_s=1`$, $`E=3`$, $`T=1`$, and a dry source that stays dry. As in Section 3, at most one transmission can be paid for. A success $`n`$ slots from now saves $`\alpha^n(1+n)/(1-\alpha)`$, which is $`2.5,\ 3,\ 2.7`$ for $`n=0,1,2`$ and at most $`2.16`$ after that.

* From $`a`$, skip and send in the next slot, which is certain to succeed. This saves $`3`$, the most possible.
* From $`b`$, sending now saves $`2.5`$. The next slot is $`a`$, which gives only $`0.3`$. The slot after that gives $`2.7`$. So the best is $`2.7`$.

Since $`N(1)=25/4`$, the best costs are $`W^*=13/4`$ at $`p=1/10`$ and $`W^*=71/20`$ at $`p=1`$. The cost is *higher* at the better state. By the last step of Section 3 this remains true when the source leaves the dry state with a small enough positive probability. `checks/second_check.py` confirms both values.

This does not contradict the paper's statement for channels without memory (Lemma 1), and it says nothing about the first half of Conjecture 3.

## 6. When only one transmission is left

**Proposition.** Suppose harvesting never resumes ($`H_2`$ is absorbing and the current state is $`H_2`$), $`E_p+E_s\le E<2(E_p+E_s)`$, and all success probabilities are positive. The number of channel states is arbitrary. If sending is optimal at a state with the smallest $`p`$, then it is optimal at a state with the largest $`p`$. So with two channel states a threshold is optimal at these $`(E,T,H_2)`$.

**Proof.** At most one more transmission can be paid for. If $`E<2E_p+E_s`$, nothing can be sent after a skipped probe, so sending is optimal in every channel state. Otherwise put $`g(n)=\alpha^n(T+n)`$. A success $`n`$ slots later saves $`g(n)/(1-\alpha)`$.

From the worst state, skipping now and sending exactly $`n`$ slots later saves at least $`g(n)\,p_{\min}/(1-\alpha)`$. If sending now is optimal there, then $`T\,p_{\min}\ge g(n)\,p_{\min}`$. So $`g(n)\le T`$ for every $`n\ge1`$.

From the best state, any plan after a skip makes at most one attempt, at a random later time $`\nu`$. It saves at most $`\mathbb E[g(\nu)]\,p_{\max}/(1-\alpha)\le T\,p_{\max}/(1-\alpha)`$. That is what sending now saves. ∎

So a reversal with two states needs energy for a second transmission, stored or harvested. Three states can fail without it, by Section 3 with $`h_{21}=0`$.
