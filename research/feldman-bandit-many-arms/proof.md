# The proof: always playing the likeliest good arm is best, for any number of arms

> AI-generated, read by one AI referee, no human review. The versions with finitely many results are also checked in Lean, see [section 5](#5-lean).

An *arm* is a slot machine. Sections 1 to 3 give the statement and the proof. Section 4 gives examples in which the rule fails.

## 1. Statement

There are $`m\ge2`$ arms. Each arm is good (pay-offs with law $`F`$) or bad (pay-offs with law $`G`$). Given the types, the pay-offs of all plays are independent. The prior weight of "the good arms are exactly those in $`S`$" is

```math
c_{|S|}\,\prod_{j\in S}p_j\,\prod_{j\notin S}(1-p_j),\qquad p_j\in[0,1],\quad c_0,\dots,c_m\ge0\text{ arbitrary, not all weights zero.}\qquad\text{(P)}
```

So the arms are independent (all $`c_r`$ equal), or independent and then conditioned or reweighted on the number of good arms. *One good arm:* only $`c_1`$ is not zero. *One bad arm:* only $`c_{m-1}`$ is not zero. In these two cases every prior on the special arm has the form (P).

With $`n`$ plays and starting fund $`u`$, a strategy earns $`E\,\phi(u+X_1+\dots+X_n)`$, where $`X_t`$ is the pay-off of play $`t`$. The condition is (1.4) of Chen, Lin and Zhang ([arXiv:2206.00821](https://arxiv.org/abs/2206.00821)):

```math
c(u):=E\,\phi(u+X^F)-E\,\phi(u+X^G)\ge0\qquad\text{for every }u.\qquad\text{(C)}
```

Here $`X^F`$ and $`X^G`$ have the laws $`F`$ and $`G`$. The function $`\phi`$ is measurable, and $`\phi(u+Y_1+\dots+Y_r)`$ is integrable for every $`u`$, every $`r\le n`$ and independent $`Y_t`$ with laws in $`\{F,G\}`$.

**Theorem.** Under (P) and (C), a strategy that always plays an arm with the largest current $`p_j`$ (ties broken in any way) is optimal, for every $`m`$, $`n`$ and $`u`$.

"Current" means updated by Bayes' rule. Let $`f`$ and $`g`$ be densities of $`F`$ and $`G`$. A play of arm $`i`$ with result $`x`$ replaces $`p_i:(1-p_i)`$ by $`p_if(x):(1-p_i)g(x)`$ and leaves the other $`p_j`$ alone.

**"Largest $`p_j`$" and "most likely to be good".** With exactly one good arm, or exactly one bad arm, an arm with the largest current $`p_j`$ is an arm with the largest posterior probability of being good. In general, if $`p_i\ge p_j`$, then $`P(i\text{ good})\ge P(j\text{ good})`$: the difference is a nonnegative multiple of $`p_i(1-p_j)-p_j(1-p_i)=p_i-p_j`$. Suppose that $`P(i\text{ good})=P(j\text{ good})`$ although $`p_i>p_j`$. Then the multiple is 0, so "exactly one of $`i`$ and $`j`$ is good" has probability 0. Exchanging $`i`$ and $`j`$ then does not change the prior, and playing $`i`$ or $`j`$ now has the same value. So the theorem also holds for every strategy that always plays an arm most likely to be good.

**Corollary 1 (conjecture of Nouiehed and Ross, both halves).** One arm wins with probability $`\alpha`$, the others with probability $`\beta`$. Always playing the arm most likely to be good maximises the probability of at least $`k`$ wins in $`n`$ games, for all $`k`$, $`n`$, $`m`$, whether $`\alpha>\beta`$ (one good arm) or $`\alpha<\beta`$ (one bad arm).

*Proof.* Take $`\phi(t)=1`$ for $`t\ge k`$ and $`\phi(t)=0`$ otherwise. It is nondecreasing. For win/lose pay-offs with win probabilities $`a>b`$ we get $`c(u)=(a-b)(\phi(u+1)-\phi(u))\ge0`$. ∎

**Corollary 2.** The rule depends neither on $`n`$ nor on $`\phi`$. So it also maximises $`\sum_td_t\,E\,\phi_t(S_t)`$, where $`S_t`$ is the fund after $`t`$ plays, for weights $`d_t\ge0`$ and utilities $`\phi_t`$ that all satisfy (C), as long as the sum converges absolutely, uniformly over strategies. This covers discounting, and a random number of plays that is independent of the game.

*Proof.* The first $`t`$ plays of the rule are the rule for $`t`$ plays, so it maximises each term. ∎

**(C) cannot be dropped.** For $`n=1`$ the value of arm $`b`$ minus that of arm $`a`$ is $`c(u)`$ times a nonnegative number. This number is positive if $`p_b>p_a`$ and "exactly one of $`a`$ and $`b`$ is good" has positive probability. So if $`c(u)<0`$ for some $`u`$, the rule fails for one play from $`u`$ under every such prior with $`p_b`$ largest. For one good arm this means every prior that is not uniform. Hence the rule is optimal for all priors and all funds $`u`$ only if (C) holds. For two arms this is known, with the same argument (Chen, Lin and Zhang).

**Remark (only some funds matter).** The proof uses $`c(u)\ge0`$ only at funds that can be reached after exactly $`n-1`$ plays.

**Remark (more general rewards).** The fund enters only through $`u+x+y=u+y+x`$. So $`\phi`$ of the sum may be replaced by any symmetric function of the list of results, with (C) read accordingly.

## 2. Proof if g > 0 almost everywhere and all p_j < 1

Densities $`f`$, $`g`$ are taken with respect to a common measure $`\mu`$. Write $`\rho(x)=f(x)/g(x)\in[0,\infty)`$. Use the odds $`w_j=p_j/(1-p_j)\ge0`$. Without the common factor $`\prod(1-p_j)`$ the prior total is

```math
E(w)=\sum_Sc_{|S|}\prod_{j\in S}w_j ,
```

which is symmetric in $`w`$. A result $`x`$ from arm $`i`$ multiplies $`w_i`$ by $`\rho(x)`$ and the total weight by $`g(x)`$. Hence the unnormalised optimal value satisfies

```math
V_0(w,u)=E(w)\,\phi(u),\qquad V_{n+1}(w,u)=\max_iU^i_n(w,u),
```
```math
U^i_n(w,u)=\int g(x)\,V_n\bigl(w\text{ with }w_i\to w_i\rho(x),\;u+x\bigr)\,\mu(dx).
```

All integrals are finite by the integrability assumption: $`|V_n|`$ is at most a finite sum, over type sets and sequences of laws, of integrals of $`|\phi|`$. Also $`V_n`$ is jointly measurable, and it is symmetric in $`w`$.

**Regret.** Put $`R^i_n(w,u)=V_{n+1}(w,u)-U^i_n(w,u)\ge0`$. This is the loss from playing $`i`$ now, with $`n+1`$ plays left, and then playing optimally. By symmetry it depends only on $`w_i`$ and on the multiset of the other odds. Write $`R_n(a;\,b,T)`$ for own odds $`a`$, one selected rival with odds $`b`$, and other odds $`T`$ (a list of $`m-2`$ numbers). The fund is not written.

**Interchange identity.** Let arm $`i`$ have odds $`a`$, arm $`k`$ odds $`b`$, and the others $`T`$. For $`n\ge0`$,

```math
U^k_{n+1}-U^i_{n+1}=\int g(x)\bigl[R_n(a;\,b\rho,T)-R_n(b;\,a\rho,T)\bigr]\mu(dx),\qquad\rho=\rho(x),\text{ fund }u+x.\qquad\text{(1)}
```

*Proof.* Playing $`k`$, then $`i`$, then optimally has the same value as playing $`i`$, then $`k`$, then optimally (Fubini, and the two updates commute). Subtract this common value from each side. Then $`U^k_{n+1}`$ minus it is $`\int g(x)\,(V_{n+1}-U^i_n)\,\mu(dx)`$, taken at the state after $`k`$ gave $`x`$. This is the integral of the regret of $`i`$, whose odds are still $`a`$, while the rival has $`b\rho`$. The other term is the same with $`i`$ and $`k`$ exchanged. ∎

**Claims.** For every $`n\ge0`$ and every $`u`$:

* **($`\mathrm{Rule}_n`$)** An arm with the largest odds has zero regret.
* **($`\mathrm{Mono}_n`$)** $`R_n(\text{own};\text{others})`$ is nonincreasing in the own odds and nondecreasing in each of the other odds.
* **($`\mathrm{Cross}_n`$)** Let $`A\le B'`$ and $`A'\le B`$. Then $`T\mapsto R_n(A;\,B,T)-R_n(B';\,A',T)`$ is nondecreasing in each entry of $`T`$, on the set where all entries of $`T`$ are $`\le B'`$.

$`\mathrm{Rule}_n`$ for all $`n`$ is the theorem in this section.

**A common reduction.** Suppose $`\mathrm{Rule}_n`$ and $`\mathrm{Mono}_n`$ hold. In $`\mathrm{Cross}_n`$, if $`A'\le B'`$, then the own odds $`B'`$ are the largest of $`B',A',T`$. So the second term is 0, and the claim is $`\mathrm{Mono}_n`$. Hence assume $`B'\lt A'`$. Then

```math
A\le B'\lt A'\le B\text{ and }T\le B':\qquad B\text{ leads }\{A,B,T\}\text{ and }A'\text{ leads }\{B',A',T\}.\qquad\text{(2)}
```

When an arm with odds $`b`$ leads, $`\mathrm{Rule}_n`$ gives $`R_n(a;\,b,T)=U^b_n-U^a_n`$.

### Base n = 0

Fix arms with odds $`a`$, $`b`$ and the rest $`T`$. Then $`E(w)=E_0(T)+(a+b)E_1(T)+ab\,E_2(T)`$, where $`E_1(T)=\sum_Sc_{|S|+1}\prod_{j\in S}w_j`$ is a sum over the sets $`S`$ of the other arms. So $`E_1\ge0`$, and $`E_1`$ is nondecreasing in each entry of $`T`$. Direct computation gives

```math
U^b_0-U^a_0=(b-a)\,E_1(T)\,c(u).\qquad\text{(3)}
```

* **$`\mathrm{Rule}_0`$:** the right side of (3) is $`\ge0`$ if $`b\ge a`$.
* **$`\mathrm{Mono}_0`$:** let $`b`$ lead in $`w`$, and let $`w'`$ have smaller or equal own odds $`a'`$ and larger or equal other odds. If $`b`$ is the own arm, the regret at $`w`$ is 0. Otherwise $`R_0(w)=(b-a)E_1(T)c(u)\le(b'-a')E_1(T')c(u)\le R_0(w')`$. The last step holds because $`V_1\ge U^b_0`$.
* **$`\mathrm{Cross}_0`$:** under (2) the difference is $`[(B-A)-(A'-B')]\,E_1(T)\,c(u)`$. The bracket is $`(B-A')+(B'-A)\ge0`$, so the difference is nondecreasing in $`T`$.

### Step from n to n+1

Assume $`\mathrm{Rule}_n`$, $`\mathrm{Mono}_n`$ and $`\mathrm{Cross}_n`$.

**$`\mathrm{Rule}_{n+1}`$.** Let $`b`$ be the largest odds and $`a`$ another. In (1), going from $`R_n(b;\,a\rho,T)`$ to $`R_n(a;\,b\rho,T)`$ lowers the own odds and raises those of a rival. By $`\mathrm{Mono}_n`$ the integrand is $`\ge0`$. So $`U^b_{n+1}\ge U^a_{n+1}`$ for every $`a`$.

**$`\mathrm{Mono}_{n+1}`$, first case:** the same rival arm $`k`$, with odds $`b`$, leads before and after the change. Then the regret is given by (1). Change $`a`$ and $`b`$ first and $`T`$ last, so that $`k`$ leads all the time.

* $`a`$ decreases: $`R_n(a;\,b\rho,T)`$ goes up and $`R_n(b;\,a\rho,T)`$ goes down, by $`\mathrm{Mono}_n`$.
* $`b`$ increases: the same two directions, by $`\mathrm{Mono}_n`$.
* $`T`$ increases and stays $`\le b`$: use $`\mathrm{Cross}_n`$ with $`A=a`$, $`B=b\rho`$, $`B'=b`$, $`A'=a\rho`$. Its conditions $`A\le B'`$, $`A'\le B`$, $`T\le B'`$ all hold.

**$`\mathrm{Mono}_{n+1}`$, general case.** Let $`w\to w'`$ (own odds down, others up), with leaders $`k`$ for $`w`$ and $`l`$ for $`w'`$.

* If $`k`$ is the own arm, the regret at $`w`$ is 0.
* If $`l`$ is the own arm, then at $`w`$ the own arm leads too, since $`w_j\le w'_j\le w'_{\mathrm{own}}\le w_{\mathrm{own}}`$ for every other $`j`$. The regret at $`w`$ is 0 again.
* Otherwise let $`y`$ be $`w`$ with the odds of arm $`l`$ raised to $`w_k`$. Then $`k`$ leads both $`w`$ and $`y`$, and $`l`$ leads both $`y`$ and $`w'`$ (note $`w_k\le w'_k\le w'_l`$). The first case applies to $`w\to y`$ and to $`y\to w'`$.

**$`\mathrm{Cross}_{n+1}`$.** $`\mathrm{Rule}_{n+1}`$ and $`\mathrm{Mono}_{n+1}`$ are now known, so by the reduction we may assume (2). Both regrets are given by (1). Their difference is the integral of $`g(x)`$ times

```math
\bigl[R_n(A;\,B\rho,T)-R_n(B';\,A'\rho,T)\bigr]+\bigl[R_n(A';\,B'\rho,T)-R_n(B;\,A\rho,T)\bigr].
```

Each bracket is nondecreasing in $`T`$ by $`\mathrm{Cross}_n`$:

* first bracket: $`A\le B'`$, $`A'\rho\le B\rho`$, $`T\le B'`$;
* second bracket: $`A'\le B`$, $`A\rho\le B'\rho`$, $`T\le B'\le B`$.

This completes the induction. ∎

## 3. Removing the two restrictions

Now $`F`$ and $`G`$ are general and $`p_j\in[0,1]`$. Restrict $`\mu`$ to $`\{f+g\gt0\}`$. For $`0\lt e\lt1`$ put

```math
f_e=(1-\tfrac e2)f+\tfrac e2\,g,\qquad g_e=(1-\tfrac e2)g+\tfrac e2\,f,\qquad p_j^e=\frac{p_j+e}{1+2e}.
```

Then $`g_e\gt0`$, and the new condition holds because $`c_e(u)=(1-e)\,c(u)\ge0`$. The $`p_j^e`$ lie in $`(0,1)`$ and keep the order of the arms. Section 2 applies to the changed problem. Its integrability follows by expanding the mixtures.

For a strategy $`s`$ the value is a finite sum over $`S`$ of (weight of $`S`$) times $`E^s_S\,\phi`$. The weights converge as $`e\to0`$. The density of a path under $`S`$ and $`s`$ for the changed laws is $`(1-\tfrac e2)^n`$ times the original one plus a remainder. The remainder is at most $`C\,e`$ times the sum of the densities of all $`2^n`$ product laws with factors in $`\{F,G\}`$, where $`C`$ depends on $`n`$ only. That sum integrates $`|\phi|`$ to a finite number that does not depend on $`s`$. So the values converge uniformly in $`s`$.

Let $`i`$ have the largest $`p_i`$. In the changed problem the supremum over strategies that start with $`i`$ equals the supremum over all strategies. By uniform convergence the same holds in the original problem. Now use induction on $`n`$. After $`i`$ gives $`x`$, the updated $`p_j`$ again form a prior of type (P), with $`n-1`$ plays left. (Results after which all weights vanish have probability zero and are ignored. Strategies are assumed measurable.) The rule is optimal there by induction, so it attains the supremum over strategies that start with $`i`$. ∎

Randomised strategies are mixtures of the ones considered, so they do no better.

## 4. Where the rule fails

All numbers here are computed by [checks/examples.py](checks/examples.py), which tries every strategy with exact fractions, and again by [checks/check_tree.cpp](checks/check_tree.cpp).

### 4.1 An arbitrary prior on pairs

(P) cannot be replaced by an arbitrary prior on the set of good arms. Take four arms, exactly two of them bad. Good arms always win. Bad arms win with probability $`2/3`$. The bad pair has the probabilities

```math
\{1,3\}:\tfrac39,\quad\{2,3\}:\tfrac39,\quad\{1,4\}:\tfrac19,\quad\{2,4\}:\tfrac19,\quad\{3,4\}:\tfrac19,\quad\{1,2\}:0.
```

There are two plays, and the goal is at least one win. The arms 1, 2, 3, 4 are bad with probability $`4/9,\ 4/9,\ 7/9,\ 3/9`$. So arm 4 is the only likeliest good arm.

* Arm 1 and then arm 2 wins at least once with probability 1, because they are never both bad.
* Start with arm 4. It loses with probability $`\tfrac39\cdot\tfrac13=\tfrac19`$. It is then known to be bad, and each other arm is the second bad one with probability $`1/3`$. So the second play loses with probability $`1/9`$. The probability of success is $`1-\tfrac1{81}=\tfrac{80}{81}\lt1`$.

### 4.2 Three arms, if the number of good arms may vary

This example is by the referee. Good arms always win, bad arms never do, and one win in two plays is wanted. The set of good arms is $`\{1,2\}`$ or $`\{1,3\}`$ with probability $`1/3`$ each, and $`\{2\}`$ or $`\{3\}`$ with probability $`1/6`$ each. Arm 1 is good with probability $`2/3`$, arms 2 and 3 with probability $`1/2`$ each.

* Arm 2 and then arm 3 wins with probability 1, because one of them is always good.
* Start with arm 1. It fails with probability $`1/3`$. Then arms 2 and 3 are equally likely to be the good one, so the goal is missed with probability $`1/6`$ and reached with probability $`5/6`$.

### 4.3 If the player may stop early

This example is also by the referee. The theorem is about exactly $`n`$ plays. If the player may stop after any play and keep $`\phi`$ of the fund, the rule can fail even with two arms, (C), and a nondecreasing $`\phi`$.

There are at most two plays, and the aim is a final fund of at least 1, starting from 0. The good arm pays $`+2`$ with probability $`2/3`$ and $`-1`$ with $`1/3`$. The bad arm pays $`+1`$ with probability $`1/3`$ and $`-1`$ with $`2/3`$. Exactly one arm is good, and it is arm 1 with probability $`2/3`$. After a gain it is best to stop. After $`-1`$ only the pay-off $`+2`$ helps, and only the good arm pays it.

* **Start with arm 1** (the likeliest). The first play gives $`-1`$ with probability $`\tfrac23\cdot\tfrac13+\tfrac13\cdot\tfrac23=\tfrac49`$. Then both arms are equally likely to be good, and the second play succeeds with probability $`\tfrac12\cdot\tfrac23=\tfrac13`$. The total is $`\tfrac59+\tfrac49\cdot\tfrac13=\tfrac{19}{27}`$.
* **Start with arm 2.** The first play gives $`-1`$ with probability $`\tfrac13\cdot\tfrac13+\tfrac23\cdot\tfrac23=\tfrac59`$. Then arm 1 is good with probability $`\tfrac49/\tfrac59=\tfrac45`$, and playing it succeeds with probability $`\tfrac45\cdot\tfrac23=\tfrac8{15}`$. The total is $`\tfrac49+\tfrac59\cdot\tfrac8{15}=\tfrac{20}{27}`$.

Without the right to stop both starts give $`\tfrac{18}{27}`$, so there is no conflict with the theorem. For pay-offs 0 and 1 and a nondecreasing $`\phi`$, stopping early never helps, and the theorem applies.

## 5. Lean

Lean 4.33.1 with Mathlib. Both files have no `sorry` and use only the axioms `propext`, `Classical.choice`, `Quot.sound`.

* [lean/Feldman.lean](lean/Feldman.lean): exactly one special arm, a finite set of results, laws that may have zeros, any prior. `greedy_optimal` covers (C) with either sign. `one_good_arm` and `one_bad_arm` are Corollary 1. The proof is the same induction, with weights in place of odds.
* [lean/FeldmanOdds.lean](lean/FeldmanOdds.lean): the theorem of section 2 for a finite set of results with $`g\gt0`$ and finite odds (`greedy_optimal`).

Not covered by Lean: section 3 and continuous laws, Corollary 2, randomised strategies, the need for (C), and section 4. The [README of the Lean folder](lean/README.md) puts every definition beside its meaning in words.
