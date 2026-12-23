# Open questions

Nothing here is proved. AI-generated. Notation follows [proof.md](proof.md). The searches use floating point. This is about a published model and is not advice about treatment.

## 1. Equal ratios, weights (1,1), every $`N`$ and $`m`$

**Conjecture.** For every $`N\ge2`$, $`1\le m<N`$ and common ratio $`\alpha_i/\beta_i`$ there are coefficients, with weights (1,1), for which every minimizer has all amounts strictly between 0 and $`D_{\max}`$.

**Evidence.** Certified for $`N=2`$, $`m=1`$ and ratio 3 (E1, E3 and R2 in [section 4](proof.md#4-certified-examples-with-ratio-3-for-both-types)). Theorem 3 proves it for weights (1,0) and (0,1).

## 2. Weights (1,1), ratio 3, all rates in Table 1

**Question.** Is there an example like E1 with all rates in the ranges of the source's Table 1?

**Evidence for "no": weak.** Two floating-point searches with $`N=2`$ found none. One apparent example came from a grid on the edges that was too coarse. A referee of the [earlier page](../two-window-treatment-split/README.md) also found none.

## 3. No time after the last window

**Question.** Let $`T=t_e`$ and let the ratios be equal. Can a minimizer be a critical point? Not studied. The proof of Theorem 3 needs time after the last window. The earlier page has a [related question](../two-window-treatment-split/CONJECTURES.md#2-no-time-after-the-last-window) without the condition on the ratios.

## 4. Size of the best amounts

**Conjecture.** In the limit problem of Theorem 3 the best amounts, measured by $`L_1(D_h)`$, seem to be asymptotic to $`v\,\ell r_2`$ as $`r_2\to\infty`$ with $`q`$ fixed, where $`v`$ solves $`v\,(1-(1-q)e^{-qv})=1`$.

**Evidence.** Floating point (for the last window, and by a later AI referee for all windows with $`N\le3`$) and a heuristic balance ([dose_size.py](audit-opus/dose_size.py), [one-variable-form.md](one-variable-form.md)). An earlier version said $`\ell r_2/q`$, which is wrong. Proved: at most $`4\ell r_2`$ for large $`r_2`$, for the $`q`$ chosen in the proof.

## 5. One given exchange rate

**Question.** For fixed $`\gamma`$, number of windows and start, only some shares $`w`$ matter in the criterion. What is the sharp condition then? Known for complete mixing. For fixed $`\gamma`$ but free $`N`$, start and weights, and equal $`\beta`$, the condition is still (C) if the steady-state share of the type with the larger $`\alpha`$ is at most $`1/(1+e^{-\lvert\alpha_1-\alpha_2\rvert D_{\max}/2})`$ ([remarks in section 1.2](proof.md#12-if-c-fails)).

## 6. A uniform range for slow growth

**Question.** Does strict inequality in the criterion make on/off optimal for all $`r_i\le c`$, with $`c`$ independent of $`N`$?

## 7. Unequal $`\beta`$ and a single pair $`(N,m)`$

**Question.** Let (C) fail and let $`\beta_1\ne\beta_2`$. Are there, for **every** pair $`N>m\ge1`$, exchange rates for which no minimizer is on/off?

**Known.** Yes for equal $`\beta`$ (Corollary 1), and yes if $`\lvert\alpha_1-\alpha_2\rvert>\Lambda`$ and the cap is small (Corollary 2). In general Theorem 1 gives it only for some pairs. The argument for equal $`\beta`$ uses that (C) then fails at half the cap. For unequal $`\beta`$ it can hold there and fail elsewhere ([floating point](one-variable-form.md#2-for-unequal-beta-half-the-cap-is-not-always-the-worst-amount)). Raised by the AI referee.

## 8. Finite windows and unequal $`\beta`$

**Question.** Is (C) enough for windows of finite length when $`\beta_1\ne\beta_2`$ and there is no growth?

**Evidence.** The referee's four floating-point searches with $`N=2`$, $`m=1`$ found no counterexample ([window_search.py](audit-opus/window_search.py)).
