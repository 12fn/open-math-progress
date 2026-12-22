# Proofs

Contents: [1. Model and rule](#1-model-and-rule) · [2. How one bound covers all policies](#2-how-one-bound-covers-all-policies) · [3. Counterexamples in the paper's own Table 7](#3-counterexamples-in-the-papers-own-table-7) · [4. A small example, checked in Lean](#4-a-small-example-checked-in-lean) · [5. The loss has no upper limit](#5-the-loss-has-no-upper-limit) · [6. A stopping rule that is always right](#6-a-stopping-rule-that-is-always-right) · [7. Regular orders that take time](#7-regular-orders-that-take-time)

**Status of each part.** "Builder" is the AI agent that built this page.

| Part | Written by | Read or checked by |
|---|---|---|
| §§1, 2 and the first stop in §4 | writer (GPT-6.3 Astra) | referee (Claude), builder (Claude); §4 also in Lean |
| §3 seven false stops, the global minimum in §4, §7 | referee | builder, with new programs |
| §3 the other 273 rows proved | builder, by program | a second AI referee read and reran the program; two separate floating-point searches agree |
| §§5 and 6 | referee, reworded by the builder | builder, line by line |

## 1. Model and rule

The source is Poormoaied and Demirci, [*Analysis of an inventory system with emergency ordering option at the time of supply disruption*](https://doi.org/10.1007/s00291-021-00636-x), *OR Spectrum* 43 (2021), 1007–1045.

Customers arrive at rate $`\lambda`$ and take one unit each. The regular supplier is on or off. It fails at rate $`\mu`$ and recovers at rate $`\nu`$. All times are exponential and independent. A policy is $`(s,S,t,T)=(s_1,S_1,s_2,S_2)`$, whole numbers with

```math
0\le s<S,\qquad s\le t\le T .
```

These are the constraints of problem (P) on p. 1020. They put no order between $`S`$ and $`T`$.

* **Regular order.** While the supplier is on and stock falls to $`s`$, order up to $`S`$. If the supplier recovers and stock is at most $`s`$, order up to $`S`$ too.
* **Emergency order.** At the moment the supplier fails, if stock is at most $`t`$, order up to $`T`$ from another source.
* Orders arrive at once. A customer who finds no stock is lost.

The costs are $`h`$ per unit in stock and unit of time, $`b`$ per lost sale, $`K_o+c_o x`$ for a regular order of $`x`$ units, and $`K_e+c_e x`$ for an emergency order. Let $`C(s,S,t,T)`$ be the long-run average cost, and

```math
F(S)=\min_{s,t,T}C(s,S,t,T).
```

**The rule.** Conjecture 1 (p. 1020) says of inequality (22), $`F(S+1)-F(S)\ge0`$: "The smallest $`S_1`$ that satisfies the following inequality determines the optimal $`S_1`$ together with $`s_1`$, $`s_2`$, and $`S_2`$." We call that $`S`$ the *first stop*. It is a *false stop* if some policy costs less than $`F(S)`$.

**Stock above $`S`$.** If $`T>S`$, stock can lie above $`S`$. Several ranges in the paper's Table 2 are printed only up to $`S`$. We follow its text and state space: above $`S`$, customers still arrive and the supplier still fails and recovers. The authors' numbers confirm this. Their Table 5 prints the policy $`(0,11,4,20)`$ at 41.84 and Table 7 prints $`(0,10,84,97)`$ at 103.60, and the dynamics used here give both. Read literally, the printed ranges would leave no way out of stock $`T`$ in the off mode, and the costs would be 20 and 97.

**Emergency orders at $`t=T`$.** At stock $`T`$ such an order has size zero. If it is charged, it only adds cost, and if not, the policy equals the one with threshold $`t-1`$. No policy named below has $`t=T`$, so either convention gives the same results.

**The minimum exists.** Fix $`S`$ and $`s`$ and let $`T`$ grow. Stock starts a cycle at $`T`$ and falls to $`t`$ one unit at a time. The mean time from there to the next emergency order is bounded, for $`t\ge S`$ by $`1/\mu+1/\nu`$, and for smaller $`t`$ there are only finitely many cases. So the time average of the stock is at least a constant times $`T`$: if $`t<T/2`$ the fall alone gives this, and if $`t\ge T/2`$ all stock down to the first event at $`t`$ is at least $`T/2`$. The holding cost therefore tends to infinity with $`T`$, and only finitely many $`T`$ matter.

## 2. How one bound covers all policies

A state is $`F_i`$ (off, stock $`i`$) or $`N_i`$ (on, stock $`i`$). Under a fixed policy stock ends up at most $`\max(S,T)`$ and stays there. From any state the chain can reach $`F_0`$: fail, with or without an emergency order, then serve customers until stock is gone. So there is one recurrent class and one stationary law $`\pi`$, and $`C`$ is the average cost rate under $`\pi`$.

Give every state a bounded number $`V`$. For a state $`x`$ and an allowed action put

```math
r(x)=(\text{holding and lost-sale cost rate in }x)+\sum_{\text{events}}(\text{rate})\,\bigl(\text{order cost}+V(\text{next state})-V(x)\bigr).
```

Averaged over $`\pi`$, the terms with $`V`$ cancel. So the cost of the policy is the average of $`r`$.

* **Lower bound.** If $`r\ge g`$ in every state and **for every emergency target $`y\ge i`$**, including no order, then every policy with this pair $`(s,S)`$ costs at least $`g`$.
* **Exact cost.** If $`r=g`$ in every state a policy visits, under its own actions, it costs exactly $`g`$.

**No cut-off is needed.** Choose $`V`$ constant above a level $`L\ge S`$, separately in the two modes. An emergency order to $`y>L`$ then leads to the same value as one to $`L`$ and costs at least as much. In states above $`L`$ the only term that changes with the stock is the holding cost, which grows. So it is enough to check finitely many states, plus the two states at stock $`L+1`$ without an order.

The numbers $`V`$ come from floating-point calculations and need not be exact. *Any* numbers give a valid bound. They are rounded to fractions, and all inequalities are then checked in whole numbers. The code for this is `lower` and `exact_cost` in [model.py](checks/model.py).

## 3. Counterexamples in the paper's own Table 7

**Headline row.** $`\lambda=5`$, $`\mu=1/2`$, $`\nu=1`$, $`h=1`$, $`b=100`$, $`K_o=10`$, $`K_e=30`$, $`c_o=c_e=5`$.

The values $`F(1),\dots,F(9)`$ fall strictly, and $`F(9)<F(10)`$:

| Policy | Cost | Role |
|---|---|---|
| $`(0,9,13,25)`$ | 49.399324015 | $`F(9)`$, the first stop |
| best with $`S=10`$ | 49.414795616 | $`F(10)`$ |
| $`(0,24,12,24)`$ | 49.294199 | first stop if only $`T\le S`$ is searched |
| $`(0,23,12,25)`$ | 49.268242039 | the minimum over all policies |

The minimum is exactly

```math
\frac{52803594977887431644888106807867662119}{1071757237377901195159895811052396396}.
```

It is the policy that the paper's Table 7 prints, at 49.27 (p. 1031). That nothing is cheaper is proved with the bound of [§6](#6-a-stopping-rule-that-is-always-right).

**Searching the two cases separately.** The paper says that the cases $`T\le S`$ and $`T>S`$ need to be optimized separately. If the rule is applied inside each case, the search over $`T\le S`$ stops at 24. The search over $`T>S`$ stops at 9, because the best policies for $`S=1,\dots,10`$ all have $`T>S`$. The better of the two, 49.294199, is still above the minimum. The excess is small, 0.053%.

**All seven false stops in Tables 5 to 8.** The tables vary $`b`$, $`K_o`$, $`K_e`$, $`\mu`$ and $`\nu`$ over 280 parameter sets, all with $`\lambda=5`$, $`h=1`$, $`c_o=c_e=5`$.

> **Result.** In exactly 7 of the 280 sets, the first stop of the joint search is false. In the other 273, $`F`$ at the first stop is the minimum over all policies.

The seven all have $`b=100`$, $`K_o=10`$, $`\nu=1`$:

| $`K_e`$ | $`\mu`$ | First stop | Cost there | Minimum | attained at | Loss | Stop for $`T\le S`$ | Loss, better of two searches |
|---|---|---|---|---|---|---|---|---|
| 30 | 1 | 8 | 53.846649 | 53.276149 | (14,28) | 1.07% | 28 | none |
| 30 | 0.8 | 8 | 52.552571 | 52.161954 | (0,26,13,27) | 0.75% | 27 | 0.002% |
| 30 | 0.5 | 9 | 49.399324 | 49.268242 | (0,23,12,25) | 0.27% | 24 | 0.053% |
| 50 | 1 | 8 | 57.813902 | 53.276149 | (14,28) | 8.52% | 28 | none |
| 50 | 0.8 | 8 | 56.511216 | 52.941141 | (14,27) | 6.74% | 27 | none |
| 50 | 0.5 | 9 | 53.173909 | 51.997425 | (12,26) | 2.26% | 26 | none |
| 50 | 0.25 | 9 | 47.531947 | 47.064648 | (0,20,10,24) | 0.99% | 22 | 0.21% |

Two numbers mean that no emergency orders are used. The printed optimal costs in these seven rows agree with ours. All numbers in the table are our own.

*Checks.* The seven rows are in [check_zero_lead.py](checks/check_zero_lead.py). The statement about all 280 sets is in [prove_tables.py](checks/prove_tables.py), with its output in [tables.log](checks/tables.log). It uses the bounds of §§2 and 6 for each set. It concerns the joint search only. We did not test separate searches on the 273 other sets.

## 4. A small example, checked in Lean

$`\lambda=h=c_o=1`$, $`\mu=\nu=1/10`$, $`b=50`$, $`K_o=4`$, $`K_e=29`$, $`c_e=8`$. For $`S\le6`$ the best policy is $`(0,S,7,13)`$:

| $`S`$ | $`F(S)`$ exactly | Rounded |
|---|---|---|
| 1 | 386659808107165 / 20615497688071 | 18.755783 |
| 2 | 7849312155250465 / 432925451449491 | 18.130863 |
| 3 | 122544272203471615 / 6823729734751501 | 17.958547 |
| 4 | 1712659633380352765 / 95676524770337511 | 17.900521 |
| 5 | 22515179154640530415 / 1258596749354422621 | **17.889113** |
| 6 | 284747367331997334565 / 15906114011705748831 | 17.901756 |

So the first stop is 5. But

```math
C(0,11,7,13)=\frac{4397184937947510680215}{246969394238454237141}\approx17.804574<F(5).
```

The certificate has whole-number values $`V`$ for each of the 21 pairs $`(s,S)`$ with $`S\le6`$ and for $`(0,11)`$, constant above stock 23, and separate stationary weights that confirm the seven costs. [check.py](checks/check.py) checks it with whole numbers only, and [the Lean files](lean/faithfulness.md) prove the same statement.

Lean describes a policy's long-run behaviour by whole-number weights on the states that satisfy the balance equations. This loses nothing: by §2 there is one stationary law, all rates are rational, so its probabilities are rational and become whole numbers after multiplication by a common denominator.

**Consequence for convexity.** Just before Conjecture 1 the authors conjecture that $`F`$ is convex. This fails as well: a convex function that has once risen cannot fall below that level later.

**The global minimum,** not in Lean, is

```math
F(13)=\frac{4845571228025775680215}{272754889768094237141}\approx17.765296\quad\text{at }(0,13,7,13).
```

The false stop costs 0.697% too much.

**What this example does not cover.** Searching only $`T\le S`$ stops at 13, which is optimal. So separate searches succeed here, and only §3 answers that reading.

**Other readings of the constraints.** In both examples the rule still fails if one also requires $`t\le S`$ (first stops 12 in the headline row and 6 here), or $`s\ge1`$ (first stops 10 and 6). For the class $`T\le S`$ alone there is a third example: $`\lambda=1`$, $`\mu=0.08`$, $`\nu=0.06`$, $`h=1`$, $`b=70`$, $`K_o=5`$, $`K_e=200`$, $`c_o=c_e=1`$. The search stops at 21 with cost 27.135835, and $`(0,24,10,24)`$ costs 27.047223.

## 5. The loss has no upper limit

**One exact example.** $`\lambda=1`$, $`\mu=4`$, $`\nu=1`$, $`h=0.05`$, $`b=200`$, $`K_o=5`$, $`K_e=120`$, $`c_o=c_e=0.5`$. The first stop is 4, with cost 4.259563. The minimum is 1.622607, at $`(7,22)`$ without emergency orders. The stop costs 162.5% too much.

**Theorem.** Fix $`\lambda=1`$, $`\mu,\nu,K_o>0`$ and $`c_o=c_e=0`$. Let $`K_e=1/h`$ and $`b=h^{-k}`$, where $`k`$ is a large enough constant that depends on $`\mu`$ and $`\nu`$. As $`h\to0`$, the cost at the first stop of the joint search is at least $`\sqrt2-O(h)`$, while the minimum is $`O(\sqrt h)`$. So the ratio of the two is unbounded.

*Proof.* By the remark on $`t=T`$ in §1, assume $`t<T`$ whenever emergency orders are used. Put

```math
\theta=\frac1{1+\mu},\qquad D=\frac1\mu+\frac1\nu,\qquad S_0=\left\lceil\frac{2\log(1/h)}{\log(1+\mu)}\right\rceil .
```

Here $`\theta`$ is the chance that a customer comes before a failure, and $`\theta^{S_0}\le h^2`$. In the letters $`a,a'`$ below we collect positive constants that depend only on $`\mu`$ and $`\nu`$. All claims are for small enough $`h`$.

**(a) High thresholds, $`t\ge S`$.** Cut time at the emergency orders. A cycle starts off with stock $`T`$, and customers bring it down to $`t`$. From the first later moment when the supplier is on, stock is at most $`t`$, so the next failure triggers the next emergency order. Therefore the length of the cycle and the lost sales do not depend on $`s`$ or $`S`$. These two matter only during the last on-period of the cycle, which has an exponential length with rate $`\mu`$.

*$`s=0`$ is best.* Compare $`s`$ with $`0`$ for the same customers and failures. After $`m`$ customers, the rule $`s`$ has placed an order for each full $`S-s`$ units after the first order point, and the rule $`0`$ for each full $`S`$ units after a later first order point. So the rule $`0`$ has never placed more. For holding, the number of customers before the failure is geometric with ratio $`\theta`$. Starting from $`N_S`$, the expected holding cost up to the failure is $`h/\mu`$ times

```math
A_s=\text{average of }S-j\text{ over }0\le j<S-s\text{ with weights }\theta^j .
```

Lowering $`s`$ adds smaller terms to the average, so $`A_0\le A_s`$. Also $`A_s>s`$. Now start from any other stock. Both rules agree until the rule $`s`$ first orders. From then on its average is $`A_s`$, while the average for rule $`0`$ is a mixture of values at most $`s`$ and of $`A_0`$, hence at most $`A_s`$. So $`C(0,S,t,T)\le C(s,S,t,T)`$.

*Dependence on $`S`$.* Let $`s=0`$, and let $`\alpha(S)`$ be the expected cost from $`N_S`$ until the next failure. Then

```math
\alpha(S)=\frac h\mu\bigl(S-m(S)\bigr)+\frac{K_o\theta^S}{1-\theta^S},\qquad m(S)=\frac\theta{1-\theta}-\frac{S\theta^S}{1-\theta^S}.
```

As $`m(S+1)-m(S)\le S\theta^S/(1-\theta)`$,

```math
\alpha(S+1)-\alpha(S)\ \ge\ \frac h\mu\left(1-\frac{S\theta^S}{1-\theta}\right)-\frac{K_o\theta^S}{1-\theta}.
```

At $`S=S_0`$ the last term is $`O(h^2)`$, so the difference is positive. Let $`t\ge S_0+1`$. Under the targets $`S_0`$ and $`S_0+1`$ a cycle is the same up to its first regular order, which happens with the same positive probability. From there the expected costs are $`\alpha(S_0)`$ and $`\alpha(S_0+1)`$. Hence

```math
C(0,S_0+1,t,T)>C(0,S_0,t,T)\qquad(t\ge S_0+1).\qquad\text{(1)}
```

*A lower bound.* Let $`d=T-t`$. The fall from $`T`$ to $`t`$ takes mean time $`d`$ and holds at least $`d+(d-1)+\dots+1\ge d^2/2`$. The rest of the cycle has mean length at most $`D`$. With $`x=d+D`$ the cost is at least

```math
\frac{1/h+hd^2/2}{d+D}\ \ge\ \frac1{hx}+\frac{hx}2-hD\ \ge\ \sqrt2-hD .
```

**(b) Good policies with a high threshold.** Let $`t_1=\lceil(k+1)\log(1/h)/\log(1+\nu)\rceil`$ and $`T_1=t_1+\lceil\sqrt2/h\rceil`$. For large $`k`$ we have $`t_1\ge S_0+1`$. Let $`S`$ be $`S_0`$ or $`S_0+1`$ and $`s=0`$. Sales are lost in a cycle only if stock falls from $`t_1`$ to 0 within one off-period. That has probability at most $`(1+\nu)^{-t_1}\le h^{k+1}`$, and then $`1/\nu`$ sales are lost on average. So lost sales cost at most $`h/\nu`$ per cycle. The mean number of regular orders per cycle is at most $`1+1/\mu`$. The holding cost of a cycle is $`1/h+o(1/h)`$, because $`ht_1\to0`$. With the fee $`1/h`$ and the cycle length at least $`\sqrt2/h`$, the cost tends to $`\sqrt2`$. So $`F(S_0)`$ and $`F(S_0+1)`$ are below $`3/2`$.

**(c) Low thresholds are ruinous.** Let $`M=S_0+1`$ and $`S\le M`$, and let $`t\le S_0`$ or let emergency orders be unused. Since $`M=O(\log(1/h))`$, a given sequence of at most $`2M+3`$ events has probability at least $`h^a`$.

*If stock stays at most $`M`$ in the long run:* from any state, $`M+1`$ events (a failure if the supplier is on, then customers) lead to $`F_0`$. So $`F_0`$ has stationary probability at least $`h^{a'}`$, and the cost is at least $`b\,h^{a'}`$.

*Otherwise* emergency orders are used and $`T>M`$. In each cycle stock falls through $`M`$ once. A failure there triggers nothing, because $`t<M`$, and $`M+1`$ customers in a row then lose a sale. So a cycle loses at least $`b\,h^a`$ on average. From any state with stock at most $`M`$, a sequence of at most $`2M+3`$ events leads to an emergency order: recover, sell down to stock $`s+1\le t`$ while on, fail. So the mean time from reaching $`M`$ to the next emergency order is at most $`D'=h^{-a'}`$. With $`d=T-M`$ the cost is at least

```math
\frac{b\,h^a+hd^2/2}{d+D'} .
```

If $`d\le D'`$ this is at least $`b\,h^{a+a'}/2`$. If $`d>D'`$ it is at least $`b\,h^a/(2d)+hd/4\ge\sqrt{b\,h^{a+1}/2}`$.

For $`b=h^{-k}`$ with $`k`$ large, all these bounds tend to infinity. So every policy in (c) costs more than 2.

**(d) The first stop.** The minimum $`F(S_0+1)`$ is attained and is below $`3/2`$ by (b). By (c) the best policy there has $`t\ge S_0+1`$, and by (a) we may take $`s=0`$. By (1),

```math
F(S_0+1)=C(0,S_0+1,t,T)>C(0,S_0,t,T)\ge F(S_0).
```

So the rule stops at some $`S\le S_0`$. The best policy at that $`S`$ either has $`t\ge S_0+1>S`$ and costs at least $`\sqrt2-hD`$ by (a), or falls under (c) and costs more than 2.

**(e) A cheap policy.** Let $`n=\lceil h^{-1/2}\rceil`$ and take $`s=n`$, $`S=2n`$, without emergency orders. Holding costs at most $`2nh`$. Each order has at least $`n`$ units, and at most one unit is sold per unit of time, so ordering costs at most $`K_o/n`$. Each off-period starts with more than $`n`$ units, so lost sales cost at most $`b\mu(1+\nu)^{-n}/\nu`$, which vanishes faster than any power of $`h`$. The total is $`O(\sqrt h)`$. ∎

**Positive unit costs.** Let $`c_o=c_e=c`$. In the long run units ordered equal units sold. So the cost with $`(b+c,c)`$ is $`c`$ plus the cost with $`(b,0)`$, for every policy. The first stop does not move. With $`c=\sqrt h`$ the ratio is still unbounded.

**What the theorem does not say.** It concerns the joint search. The cheap policy in (e) uses no emergency orders, so a separate search over $`T\le S`$ may find it. We have no such theorem for separate searches.

**Exact values for $`\mu=4`$, $`\nu=1`$, $`K_o=1`$, $`k=3`$.** The exponent 3 is not claimed to be large enough for the proof. The last column is a lower bound, because the cheap policy is only one policy.

| $`h`$ | First stop | Cost there | A cheap policy | Its cost | Loss at least |
|---|---|---|---|---|---|
| 0.1 | 3 | 2.3591 | (10,15) | 1.5519 | 52% |
| 0.05 | 3 | 2.0392 | (13,21) | 1.0524 | 94% |
| 0.02 | 4 | 1.7444 | (18,29) | 0.5876 | 197% |
| 0.01 | 4 | 1.6094 | (22,37) | 0.3708 | 334% |
| 0.005 | 5 | 1.5268 | (25,46) | 0.2324 | 557% |

In the last row the referee's floating-point table had the stop 4. Exactly, $`F(5)`$ is smaller than $`F(4)`$ by less than $`10^{-12}`$, so the first stop is 5. The rounded costs are the same.

## 6. A stopping rule that is always right

For $`R\ge1`$ consider an easier problem. While the supplier is on, at a sale or a recovery, one may order from any stock $`j`$ up to any level $`y\ge R`$ with $`y>j`$, for $`K_o+c_o(y-j)`$. At stock 0 one must order. At a failure any emergency order is allowed. Let $`g(R)`$ be the infimum of the average cost over stationary rules that have a stationary law.

**Rule.** For $`S=1,2,\dots`$ let $`B(S)=\min(F(1),\dots,F(S))`$. Stop at the first $`S`$ with $`g(S+1)\ge B(S)`$.

**It is right.** Every policy whose regular target is at least $`R`$ is allowed in the easier problem, at the same cost. So $`F(S')\ge g(S+1)\ge B(S)`$ for all $`S'>S`$, and $`B(S)`$ is the minimum over all policies. The same argument works with any lower bound in place of $`g`$. ∎

**It stops,** if $`\lambda,\mu,\nu,h>0`$ and $`g`$ is known exactly. Let $`B=F(1)`$ and suppose $`g(R)<B`$. Take a stationary rule of the easier problem that costs less than $`B`$. The off mode has probability $`p=\mu/(\mu+\nu)`$, and mean stock is at most $`B/h`$. By Markov's inequality, with probability at least $`p/2`$ the supplier is off and stock is at most $`m=\lceil2B/(hp)\rceil`$. From there $`m`$ customers in a row lead to $`F_0`$. So $`F_0`$ has stationary probability at least

```math
a=\frac p2\left(\frac\lambda{\lambda+\mu+\nu}\right)^m,
```

which does not depend on $`R`$. In a stationary start, with probability at least $`a(1-e^{-\nu})`$ the state is $`F_0`$ and the supplier recovers within one unit of time. That forces an order up to at least $`R`$. At the end of the unit of time, stock is then at least $`R`$ minus the customers who came. So mean stock is at least $`a(1-e^{-\nu})R-\lambda`$. This exceeds $`B/h`$ for all large $`R`$, a contradiction. So $`g(R)\ge F(1)\ge B(R-1)`$ for all large $`R`$, and the rule stops. ∎

**What is not proved.** Our program replaces $`g`$ by a rounded lower bound, `relaxed_lower` in [model.py](checks/model.py). Its answers are right whenever it stops. We have no proof that it always stops. It did so in every case we ran. Each value $`F(S)`$ also needs its own bound over all $`s,t,T`$, as in §2. The rule is stated only for zero lead time.

**How it does.** In the seven rows of §3, in the order of the table, it stops at 29, 26, 23, 28, 27, 28 and 20. That is at most two levels past the optimal target. It stops at 13 in §4, exactly at the optimum, and at 22 in the example of §5, also at the optimum.

## 7. Regular orders that take time

In §4 of the paper a regular order takes an exponential time with rate $`\ell`$, and it arrives only while the supplier is on. No emergency order is placed while a regular order is outstanding. Conjecture 1 itself is stated for zero lead time. For this model the authors "again conjecture" that the minimized cost is convex in $`S`$ (p. 1024), and an increase would again end the search.

**Result.** This fails too, at a row of their Table 10 (p. 1037): $`\lambda=5`$, $`\mu=1`$, $`\nu=4`$, $`\ell=1`$, $`h=1`$, $`b=100`$, $`K_o=10`$, $`K_e=30`$, $`c_o=c_e=5`$. With $`F`$ now the least cost in this model,

```math
F(35)\le60.5547655<60.5555640\le F(36),\qquad F(S)\ge60.1817\ \ (1\le S\le35),
```

while the policy that the paper prints as optimal, $`(22,41)`$ without emergency orders, costs at most $`60.0197468`$. So the first stop is at 35 or earlier, every such stop is false, and $`F`$ is not convex.

*Proof.* The averaging argument of §2 applies unchanged, with the events of the paper's Table 3. [check_lead_time.py](checks/check_lead_time.py) checks all pairs $`(s,S)`$ with $`S\le36`$ in whole numbers, for every emergency target. ∎

*Numerical only, by the referee:* the first stop is exactly 35, which costs 0.89% too much, and none of the other 34 rows of Table 10 has a false stop for $`S\le72`$.
