SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`. The content of `EXTENSION.md` is now in sections 6 to 8 of [proof.md](../proof.md), and section numbers of `CONJECTURES.md` refer to the earlier draft.*

The first clause of Remark 2.8 (case (ii) of Theorem 2.7 never happens) is false, and both examples prove it. The one-day bounds, named as the weakest link, are correct. The main fix concerns the second clause: CONJECTURES.md section 3 conjectures that it always holds, and that is false (EXTENSION.md, Theorem A and the explicit example).

## 1. Source fidelity

Read: bioRxiv v1 (PDF, fetched), thesis chapter 5 (PDF, fetched), and the journal text through a saved third-party copy. Springer served only the abstract page without a login.

* **Model, windows, constraints.** Equations (1)-(6) match proof.md, including the factor 2 beta a^2 (t - tau + omega), windows of common length 2 omega, midpoints one day apart, and D_i = 2 a_i omega. The journal states 0 <= D_i. The preprint leaves it out; the journal text settles it.
* **Running assumptions.** N Dmax > Dtot ("we will exclusively consider"), and total/cap a natural number in Theorem 2.7. Both examples satisfy them: 90 > 60, 6 > 3, 2 > 1. No numerical range, symmetry or window length is assumed by the theorem. I found no stated window length in the preprint.
* **Objective.** e = p1 n1(T) + p2 n2(T), "for the end of treatment time, T". The experiments use "the end of the 31st day". Theorem 1 covers every T at or after the end of the last window, and time before the first window does nothing because the start is a steady state. So the source's T is covered however the 30 windows sit in the 31 days.
* **Theorem 2.7.** Same content in all three versions. The preprint introduces (ii) with "In general, if"; the journal and thesis say "Otherwise". Case (ii) is equality of the m-th and (m+1)-th ordered derivatives, with k = 1, l = N allowed explicitly.
* **Remark 2.8.** The journal quotation is word for word. The preprint does stop at "does not happen".
* **Table 1.** Growth 0.0347 to 0.3466 (the two columns are swapped in the source), alpha from e^-10 to 1, exchange 0 to 0.3. Example 1 lies inside. Its ratio 3, start, capacity, cap, total, N and weights are those of section 3.
* **Other readings.** If "case (ii)" were read as "a tie at an on/off optimum", the examples would still count, since their optima are not on/off. If the conjecture were read as restricted to the paper's sampled parameters, Example 1 still refutes it. Example 2 would not, and RESULT.md says so.

## 2. One-day bounds

Rederived by hand: the gap formula (A), its monotonicity in e^{rh} for S <= 1, the lower window factor e^{-gamma l - L_i}, and the upper window estimate. For the last, the odd-switch mass (1 - e^{-2 gamma l})/2 <= x and the even-switch mass (1 - e^{-gamma l})^2/2 <= x^2/2 are right, and growth contributes at most e^{r l}. Every rounding direction in `verify30.py` is the safe one. The use of order preservation is legitimate, since gamma - r n_i >= 0.24.

Test with my own validated integrator (interval Taylor series, order 12, remainder bounded on the invariant box, exact gap formula): window lengths 1/50, 1/51, 1/100, 1/1000 and 10^-6; 21 states, including near-corner and very small ones; amounts 3, 2 and 1.5. **305 comparisons, no violation.** The smallest relative margins were 0.28% (lower map) and 0.74% (upper map). Ten further cases were skipped because the post-window total exceeded 1, where the upper map is not claimed.

My own dynamic program (separate Pareto pruning, floating point) gives:

| N | paper's lower map, best on/off | near-true maps, best on/off, l = 0.02 / 10^-6 | equal schedule, l = 0.02 / 10^-6 |
|---|---|---|---|
| 2 | 0.50697 | 0.50995 / 0.51177 | 0.44453 / 0.44551 |
| 30 | 0.0023536 | 0.0026402 / 0.0027201 | 0.0014837 / 0.0015164 |

The certified numbers are on the safe side of these. The best on/off schedule in `integrate.py` (0.00264) agrees with my near-exhaustive value.

## 3. From "beats every on/off schedule" to "every optimum is in case (ii)"

Correct. A strict gap forces on/off (the source's 2.7(i), reproved in 1.5), and the comparison rules on/off out. This needs a minimizer to spend the full total. That follows from strictly negative derivatives (1.4), so totals below Dtot cannot be optimal in these examples. Ties at the cap cause no trouble: the argument uses only the m-th and (m+1)-th values, for any choice of ordering. "At least two fractional amounts" is right because the total is a multiple of 3. Moving from one day after the start of the last window to any later or earlier T after that window is right because S then follows an increasing scalar flow.

## 4. Example 2

All constants in 3.1-3.3 were recomputed by hand and hold: C < 3/4, the saving > 1/40, M1 < 6.3, M2 < 19, G'' > 0.16. The Lipschitz constant in section 4 is about 13.8, below the stated 16. My own 40-digit integration puts the zero of G' at 0.49987203210322, with slopes of G' at least 0.655. The common derivative there is -0.54914, so the gradient is nonzero. In Example 1 it is nonzero by 1.4.

## 5. Side claims

* **Nonconvexity:** correct (second derivative S(0)(alpha^2 - 2 beta) at r = 0). It also occurs at ratio 3 whenever alpha < 2/3.
* **Lemma 2.5:** the counterexample is correct. The formula was rederived, and the threshold is ln(1.02/0.98)/0.28 = 0.143. The source's proof fails because G_1(t; 0, y) <= 0 needs gamma_2 >= r_1 n_1/nmax, which its own bound (12) gives only when r_1 <= gamma_1 + gamma_2.
* **Condition for the second clause:** correct. It can be stated in the coefficients alone (EXTENSION.md, Proposition B).
* **"The general case is open here":** no longer so. See fix 2.

## 6. Wording

The page disclaims treatment advice. One phrase should change (fix 4). I found no overstatement of the refutation of the first clause.

## 7. Lean

Rerun in a copy: both theorems compile with only `propext`, `Classical.choice`, `Quot.sound`; there is no `sorry`; the regenerated table is identical; the five altered tables are rejected.

* `tie_of_better` assumes that all partial derivatives are negative at the minimizer. RESULT.md leaves this out (fix 3).
* `even_beats_onOff` takes the one-day facts and the rational constants as given. RESULT.md and faithfulness.md say this about the equation, and faithfulness.md says it about the constants.
* Nothing in Lean concerns N = 2 of Example 1, Example 2 or existence of a minimizer. This is stated.

`verify30.py`, `verify.py`, `mutate.py` (32 rejections) and `integrate.py` all reproduce their stated output.

## Required fixes

**Fix 1. RESULT.md, Example 1: give the time at which the numbers hold.** They are for T one day after the start of the last window. At other T the comparison holds but the numbers change. After the sentence that ends "...against at least 0.5056340).", add:

> These numbers are for the final time T one day after the start of the last window. The conclusion holds for every T at or after the end of the last window, which includes the source's choice, the end of day 31.

**Fix 2. The second clause.** CONJECTURES.md section 3 states a false conjecture.

(a) Replace CONJECTURES.md section 3 with:

> ## 3. The second clause of Remark 2.8 (withdrawn)
>
> An earlier version conjectured that a minimizer is never a critical point of the objective. This is false for some positive coefficients with weights (0, 1): see audit-opus/EXTENSION.md (not yet independently reviewed). It is true when r_1 and r_2 are at most gamma_1 + gamma_2 and n_i(0) <= gamma_j K/r_i. The search with `./explore stem` missed the counterexamples because it fixed alpha/beta = 3 for both types.

(b) In RESULT.md, replace the first bullet of "What is not claimed" with the following. If the extension is not adopted, use only its first two sentences.

> * These two examples do not refute the second clause of the remark, that an optimal schedule is not a critical point: in both the gradient is nonzero. Section 1.4 of the proof shows the clause is true whenever exchange dominates crowding in a stated sense. It is false in general: with weights (0, 1) there are positive coefficients for which every optimal schedule leaves part of the total unused and all derivatives vanish (audit-opus/EXTENSION.md, not yet independently reviewed).

**Fix 3. RESULT.md, Lean bullet.** Replace "the cutoff argument for any differentiable objective" with:

> the cutoff argument for any differentiable objective whose partial derivatives are negative at the minimizer

**Fix 4. RESULT.md, side results.** Replace "with weights (0, 1) there are coefficients for which no treatment is optimal and both derivatives are positive" with:

> with weights (0, 1) there are coefficients for which the zero schedule minimizes the model's objective and both derivatives are positive

**Fix 5 (small). proof.md, 1.2.** Replace "a polynomial in the state, time and all coefficients" with:

> a polynomial in the state, time, 1/K and the other coefficients

**Fix 6 (small, follows from fix 2). A working file.** Replace "The second clause is not refuted." with:

> The examples in proof.md do not refute the second clause. A referee's counterexample to it, not yet independently reviewed, is in audit-opus/EXTENSION.md.

Replace the paragraph "Natural harder follow-up" with:

> **Natural harder follow-up.** Decide the second clause of Remark 2.8 for weights (1, 1), and for equal ratios alpha_i/beta_i.

**Fix 7 (small). RESULT.md, prior work.** After the first bullet, add:

> We read the journal wording in a third-party copy, because the publisher's page requires a login. The model, Theorem 2.7 and Remark 2.8 agree there with the thesis.

**Recommended.** CONJECTURES.md section 1 does not fix the weights, so EXTENSION.md, Theorem A, proves it as written. Its natural form, with weights (1, 1), is still open. Add the weights to the statement and say this. All text that cites EXTENSION.md should keep the words "not yet independently reviewed" until someone else has checked it.

## Not checked

* The journal PDF from the publisher (login needed). I used the saved copy.
* GitHub, by instruction. Prior-work and citation claims were not re-searched.
* The random counts in CONJECTURES.md section 2.
* The full source of `explore30.c`.
* The novelty of the extension.

Referee programs in this folder: `referee_day_bounds.py` (item 2), `referee_pareto.py` (item 2), `referee_example2.py` (item 4), `critical_interval_check.py` and `critical_rk4.c` (EXTENSION.md).
