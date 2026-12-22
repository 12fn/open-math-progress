# Open questions

Nothing here is proved. Notation follows [proof.md](proof.md). The searches use floating point.

## 1. The second clause for equal ratios

**Question.** Let $`\alpha_1/\beta_1=\alpha_2/\beta_2`$, for example 3 as in the paper's simulations. Can a minimizer be a critical point of the objective?

**Known.**

* No, under the conditions of Proposition B. With the paper's steady-state start these are $`r_1,r_2\le\gamma_1+\gamma_2`$. So only the case where some growth rate is larger is open.
* The counterexamples in section 6 of the proofs have ratios far apart, and in a certain limit equal ratios exclude them (section 8).

**Evidence.** Weak. We drew 200,000 random coefficient sets with ratio 3, weights (0, 1) and two windows. The best grid point left part of the total unused in 16,405 of them, but never with both amounts positive. A critical point inside the feasible set needs both positive. The searched range is narrow.

    cc -O2 -o explore checks/explore.c -lm
    ./explore stem 200000 1

## 2. No time after the last window

**Question.** Let $`T`$ be the end of the last window, and let both weights be bounded away from 0, for example (1, 1). Can a minimizer be a critical point?

Theorem A+ needs $`T`$ strictly after the last window, since the free space must have time to be refilled. In its proof the growth rate $`r_2`$ tends to infinity as $`T`$ approaches the end of the last window. Theorem A allows $`T`$ to be the end, but only for weights near (0, 1).

## 3. Starting from a steady state

**Question.** For every $`N\ge2`$ and $`1\le m<N`$, is there an example as in Theorem A+ that starts in the steady state of the untreated exchange, as the paper assumes in its simulations?

For $`N=2`$, $`m=1`$ the certified examples do. The construction for general $`N`$ does not start there.

## 4. Splits for ratio 3 and every number of windows

**Question.** For all $`N\ge2`$ and $`1\le m<N`$, are there positive coefficients with $`\alpha_i/\beta_i=3`$ for both types and weights (1, 1), for which no minimizer is on/off?

Theorem 1 proves this for $`(N,m)=(2,1)`$ and $`(30,20)`$. Without the condition on the ratios, Theorem A+ proves it for all $`N`$ and $`m`$, with $`T`$ after the last window.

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

## 7. Uniqueness

**Question.** Is the minimizer unique in the examples of sections 6.2 and 6.5 of the proofs? In floating point it is.
