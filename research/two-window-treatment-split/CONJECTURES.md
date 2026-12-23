# Open questions

Nothing here is proved. Notation follows [proof.md](proof.md). The searches use floating point.

## 1. The second clause for the paper's own schedule

**Question.** Take 30 windows, cap 3, total 60, $`T=31`$, the steady-state start and ratio 3 for both types. Can a minimizer be a critical point of the objective?

**Known.**

* No, under the conditions of Proposition B. With this start these are $`r_1,r_2\le\gamma_1+\gamma_2`$.
* Yes for two windows, cap and total 3, and weights (0, 1), with all rates in the ranges of Table 1 (section 6.5 of the proofs). For weights (1, 1) we have such an example only with rates outside Table 1.
* **Partly answered.** Yes for this schedule with weights (1, 0) or (0, 1), for some coefficients far outside Table 1: Theorem 3 of [dose-splitting-criterion](../dose-splitting-criterion/README.md). Still open: weights (1, 1), and rates in the ranges of Table 1.

**Evidence.** None found. In a referee's floating-point search with 30 windows, 120 random coefficient sets gave no best schedule with all amounts between the limits.

**An earlier version** asked whether equal ratios exclude a critical minimizer. They do not. Our search (`./explore stem 200000 1`) missed this because it fixed $`T=2`$ and $`\alpha_1\ge\alpha_2`$.

## 2. No time after the last window

**Question.** Let $`T`$ be the end of the last window, and let both weights be bounded away from 0, for example (1, 1). Can a minimizer be a critical point?

Theorem A+ needs $`T`$ strictly after the last window, since the free space must have time to be refilled. In its proof the growth rate $`r_2`$ tends to infinity as $`T`$ approaches the end of the last window. Theorem A allows $`T`$ to be the end, but only for weights near (0, 1).

## 3. Starting from a steady state

**Question.** For every $`N\ge2`$ and $`1\le m<N`$, is there an example as in Theorem A+ that starts in the steady state of the untreated exchange, as the paper assumes in its simulations?

For $`N=2`$, $`m=1`$ the certified examples do. For weights at or near (0, 1) the answer is yes for every $`N`$ and $`m`$, also when $`T`$ is the end of the last window: in the proof of Theorem A take $`\mu=K-\nu`$, and at the end $`\gamma=\eta\,(\nu,K-\nu)`$ with small $`\eta>0`$. Then $`n(0)=(K-\nu,\nu)`$ is the steady state. For other weights the construction for general $`N`$ does not start there. With $`T`$ after the last window, Theorem 3 of [dose-splitting-criterion](../dose-splitting-criterion/README.md) gives examples for weights (1, 0) and (0, 1) that start in the steady state and also have equal ratios $`\alpha_i/\beta_i`$. Other weights stay open.

## 4. Splits for ratio 3 and every number of windows

**Question.** For all $`N\ge2`$ and $`1\le m<N`$, are there positive coefficients with $`\alpha_i/\beta_i=3`$ for both types and weights (1, 1), for which no minimizer is on/off?

Theorem 1 proves this for $`(N,m)=(2,1)`$ and $`(30,20)`$. Without the condition on the ratios, Theorem A+ proves it for all $`N`$ and $`m`$, with $`T`$ after the last window.

**Answered: yes.** Theorem 2 of [dose-splitting-criterion](../dose-splitting-criterion/README.md) proves it for all $`N>m\ge1`$, with the steady-state start. The value of $`\alpha_1`$ there is large and $`\alpha_2`$ is small.

## 5. Splits are common in the paper's parameter ranges

**Conjecture.** Take the paper's schedule: 30 windows, cap 3, total 60, steady-state start, weights (1, 1), $`\beta=\alpha/3`$, and window length 0.02 day. Draw $`r_i`$ uniformly from the range of Table 1, $`\gamma_i`$ uniformly from $`[0,0.3]`$, and $`\ln\alpha_i`$ uniformly from $`[-10,0]`$. Then at least 5% of the coefficient sets have no on/off minimizer.

**Evidence.** A mixed schedule beat every on/off schedule found by more than $`10^{-6}`$ relative in 391 of 3000 draws, and by more than $`10^{-3}`$ in 245.

    cc -O2 -o explore30 checks/explore30.c -lm
    ./explore30 random 3000 2 4

With two windows and random window lengths, a strict split was best on a grid in 30,019 of 1,000,000 draws.

    ./explore table 1000000 1

**Weakness.** The search over on/off schedules improves a schedule by exchanging days. It does not try all of them, so some of the 391 can be false. An earlier version of the program had an error and its counts were discarded.

## 6. The border between splitting and on/off

**Question.** Give an explicit bound that separates Propositions C and D: how large must $`\beta`$ be, compared with the difference of the two values of $`\alpha`$, so that on/off is best?

**Answered without growth, uniformly over the switching rates.** For equal $`\beta`$ the border is $`\beta=\frac4{D_{\max}^2}\ln\cosh\frac{\lvert\alpha_1-\alpha_2\rvert D_{\max}}4`$. At or above it some on/off schedule is optimal for all switching rates, starts and weights. Below it there are, for every $`N>m\ge1`$, switching rates for which none is. See [dose-splitting-criterion](../dose-splitting-criterion/README.md), also for unequal $`\beta`$ and slow growth. For equal $`\beta`$ and equal switching rates the border is the same for each single rate, if the number of windows, the start and the weights are free. Still open: the border for one given switching rate, number of windows and start.

## 7. Uniqueness

**Question.** Is the minimizer unique in the examples of sections 6.2 and 6.5 of the proofs? In floating point it is.
