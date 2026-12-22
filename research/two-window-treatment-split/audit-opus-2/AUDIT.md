SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`. `EXTENSION.md` held the first referee's additions, which are now in sections 6 to 8 of [proof.md](../proof.md). Section 6 below, called unreviewed here, has been read since by another AI session and is now Theorem A+. Section numbers of `CONJECTURES.md` refer to the earlier draft.*

Subject: `EXTENSION.md` only. No statement in it is false as mathematics. The fixes are about scope: which weights, how unequal the ratios alpha/beta are, how the example sits against the source's own experiment, and the relation to Lemma 2.5. Section 6 has a stronger result found while refereeing (all weights, and an example with weights (1,1)). It is **unreviewed**.

## 1. Verdict per statement

| Statement | Verdict |
|---|---|
| Theorem A | Correct and complete, including strictly positive weights. Wording fixes 1 and 2 |
| Consequence for CONJECTURES.md, conjecture 1 | Correct |
| Explicit example, weights (0,1) | Correct, re-proved with my own interval program. Fixes 3 and 4 |
| "Why the earlier search missed it" | Correct as an argument in a limit, which is how it is labelled |
| Proposition B | Correct. Fix 5 (state the hypotheses it uses) |
| Proposition C | Correct. Fix 6 (one missing assumption) |
| Proposition D | Correct, no fix |
| "Open" | First item is out of date if section 6 is accepted. Fix 7 |

## 2. Theorem A

**Existence.** The feasible set A is compact and e is continuous, so a minimizer exists for every coefficient set used, including the limit set with zeros.

**Reduced formula.** With r_1 = gamma = alpha_1 = beta_2 = 0, n_1 = mu exp(-int f_1) does not depend on n_2, and ln(n_2(T)/nu) = r_2 T - (r_2 mu/K) Phi - a sum D_i - (r_2/K) int n_2. The last term lies between 0 and (r_2/K) nu T e^{r_2 T}. Correct.

**Step 1.** Phi has a strict maximum at D = 0, also when only the last window is used and T is its end, because the exponent is positive inside the window. The bound c(Phi(0) - Phi(D)) <= a Dtot is correct, and compactness gives D -> 0 for all minimizers at once.

**Step 2.** int_0^t f_1 inside window i is beta_1 D_i^2 (s/l)^2, so the derivative of Phi in D_i at D_i = 0 is 0 whatever the other amounts are. The increase is feasible because sum D_i < Dtot. Correct.

**Strictness and perturbation.** The boundary of A in R^N (some D_i = 0, some D_i = Dmax, or sum = Dtot) is compact and contains no minimizer, so the gap is strict. It survives small nu (uniform bound on R) and then a small change of all coefficients **and the weights** (joint continuity, compactness). The neighbourhood contains points with all coefficients positive and **both weights strictly positive**. So the positive-weight case is proved, but only for a first weight close to 0.

**Unused total.** All minimizers have sum D_i < Dtot, so no multiplier for the total enters and the full gradient is 0. Case (ii) then holds with k = 1 and l = N, which the source allows explicitly.

**Quantifiers.** "For every N, m, K, Dmax, l, T there are coefficients". It is not "for all coefficients" (Proposition B excludes many), and not "for every ratio alpha/beta": in the construction alpha_1/beta_1 is near 0 and alpha_2/beta_2 is very large.

## 3. Which reading of the remark is refuted

I compared with the journal text (a saved copy, pp. 5-12, 15-19) and the preprint. Springer served me only the abstract page.

* **Running assumptions of section 2:** 0 <= D_i <= Dmax, sum D_i <= Dtot, N Dmax > Dtot, equal window lengths, midpoints one day apart, e = p_1 n_1(T) + p_2 n_2(T), and Dtot/Dmax a natural number in Theorem 2.7. All hold, in Theorem A and in the example (6 > 3, ratio 1). The source states no sign condition on p there, and it uses p = (0,1) itself in section 3.2.
* **alpha/beta = 3 is not an assumption of section 2.** It is fixed "for all simulations" in section 3.
* **Refuted:** the remark read as a statement about the model of section 2, for all coefficients and weights.
* **Not refuted:** the remark restricted to alpha/beta = 3 for both types, or to equal ratios. Weights (1,1) are not covered by EXTENSION.md (but see section 6).
* **More of the source fails there.** Remark 2.6 says that Theorem 2.7 shows a* is on the boundary of A, and the proof of Theorem 2.7 says the first m (or l) derivatives are strictly negative. Both are false at these minimizers. The displayed conclusions of Theorem 2.7 remain true.
* **Lemma 2.5.** With weights exactly (0,1) the example is compatible with the lemma's conclusion (I confirm this in floating point). With both weights positive it cannot be. A zero gradient gives p_1 dn_1(T) + p_2 dn_2(T) = 0, and dn_1(T) is not 0 near the limit case, so dn_2(T) > 0. In the positive-weight part of Theorem A the source's Lemma 2.5 therefore fails at the minimizer. This must be disclosed.

## 4. The explicit example

`edge_enclosure.cpp` was written before I opened the author's programs. It uses logarithmic variables, a tight midpoint trajectory plus an enclosure of the derivative over each edge cell, order-10 Taylor steps with Picard-checked remainder boxes, outward rounding on every operation, and its own exponential. It runs in under a second. Output is in `enclosure_output.txt`. **Rigorous, subject to the program being correct:**

* e(0.5, 1.154) <= 0.0095860820;
* e > 0.0096790 on D_1 = 0, > 0.0098110 on D_2 = 0, > 0.0096792 on D_1 + D_2 = 3.

So every minimizer is interior and is a critical point. The author's bounds (0.0095877 and 0.0096679) are weaker and consistent. Their program reproduces its output in a scratch copy.

**Positive weights, same coefficients, also certified:** weights (0.0001, 1) (point (0.5, 1.154), 0.00966950 against 0.00973212) and (0.0002, 1) (point (0.538, 1.363), 0.00974836 against 0.00978491).

**Floating point only:** the location (0.4994536, 1.1538933), the value 0.00958608, the Hessian (eigenvalues about 2.50e-4 and 7.26e-4), and the signs in Lemma 2.5. All reproduced with a separate integrator (`sensitivity.py`). Uniqueness is not proved, as the author says. Nothing in the folder supports "0 to 29 digits".

## 5. Propositions B, C, D and the ratio argument

**B.** At n_i = c = gamma_j K/r_i the terms in n_j cancel, and n_i' = n_i (r_i - gamma_i - gamma_j - f_i) <= 0. Writing u = n_i - c gives u' = A(t) u + (nonpositive), so n_i <= c is preserved also in the equality case r_i = gamma_1 + gamma_2 with n_i(0) = c. Nonnegative (not strictly positive) off-diagonal entries are enough: the evolution operator has positive diagonal and the integrand n_i(alpha_i + 4 beta_i a s) is positive because alpha_i > 0. The steady-state reduction is right. 300 random trials, half of them at the steady state and all with one rate equal to gamma_1 + gamma_2, gave no violation.

**C.** Time reversal needs only the pair of windows to be symmetric. Time before the first window is harmless, because at r = 0 the start (s,s) is stationary, and after the last window the total is constant. The square identity is correct. A != B has positive mass because l < 1. There are three on/off points: (0,0), (D,0) and (0,D). Section 1.5 of proof.md needs r_i n_i/K < gamma, which small r_i provides. The conclusion can be sharpened: 1.4 applies, so the minimizer uses the full total and is *not* a critical point.

**D.** At r = 0 both types lose at the same rate, so e = C exp(-alpha sum D_i - beta sum D_i^2) for any gamma. The maximum of a strictly convex function over A is at extreme points, which are the on/off points because Dtot/Dmax is an integer. alpha > 0 forces exactly m caps. The compactness step is uniform over the finitely many minimizers. Correct. No conflict with C: beta is fixed before alpha_1 - alpha_2 becomes small.

**Ratio argument.** (alpha_1 + 2 beta_1 D)/(alpha_2 + 2 beta_2 D) is nonincreasing exactly when alpha_1/beta_1 >= alpha_2/beta_2, and e^{-L_1} is strictly decreasing. So the sign changes at most once, from + to -. Correct, including c' = 0.

## 6. Stronger result (new, UNREVIEWED)

**Theorem A+.** Let N >= 2, 1 <= m < N, Dmax > 0, Dtot = m Dmax, K > 0, l in (0,1), T strictly **after** the end t_e of the last window, and **any** nonnegative weights p, not both 0. Then there is a nonempty open set of positive coefficients (r, gamma, alpha, beta, n(0)), with n_1(0) + n_2(0) < K, for which every minimizer has 0 < D_i < Dmax for all i and sum D_i < Dtot. So all derivatives vanish there.

*Proof.* Rename the types so that p_2 >= p_1; then p_2 > 0. Take r_1 = gamma_1 = gamma_2 = alpha_1 = beta_2 = 0, any beta_1 > 0, n_1(0) = mu in (0,K), M_0 = K - mu, r_2 = 5K/(M_0 (T - t_e)), and alpha_2 = a >= 0. Choose n_2(0) so that without treatment n_2(t_e) = M_0/2 (solve the logistic equation n_2' = (r_2/K) n_2 (M_0 - n_2) backwards).

*Step 1: for a = 0, D = 0 is the only minimizer.* Let D != 0 and M = K - n_1(t_e). Then M > M_0. Since n_1 is never larger than mu, scalar comparison gives n_2(t_e) >= M_0/2. After t_e, n_1 is constant and y = K - n_1 - n_2 satisfies y(T) = g(M, n_2(t_e)), where g(M,b) = M w/(1+w) and w = (M/b - 1) exp(-r_2 M (T - t_e)/K). g decreases in b. For b = M_0/2 and M >= M_0, d ln w/dM = 1/(M-b) - 5/M_0 <= -3/M_0, so w <= e^{-5} and d ln g/dM <= 1/M_0 - 3/(M_0 (1 + e^{-5})) < 0. So y(T) is strictly smaller than for D = 0. As e = p_1 K + (p_2 - p_1) M - p_2 y(T), e is strictly larger.

*Step 2.* By compactness the minimizers tend to 0 as a -> 0, so for small a > 0 they satisfy D_i < Dmax and sum D_i < Dtot.

*Step 3: they have D_i > 0.* n_1 depends on D_i only through D_i^2, so at D_i = 0 its derivative is 0. The derivative v of n_2 then satisfies a scalar linear equation with source -(a/l) n_2 in window i, so v(T) < 0 and the derivative of e is p_2 v(T) < 0.

*Step 4.* The minimum over the boundary of A is strictly larger than over A. This persists for nearby coefficients, as in Theorem A. QED

Floating-point test of step 1 (`limit_check.py`): 233 random settings with 2 <= N <= 5, up to 4000 schedules each, no violation. Settings with r_2 t_e > 60 were skipped because the integrator there is unreliable; the proof does not need them.

**Explicit example with weights (1,1) and the source's steady-state start.**

    N = 2, Dmax = Dtot = 3, windows [0,0.02] and [1,1.02], T = 31, K = 1, weights (1,1)
    r = (0.04, 0.34), gamma = (0.0001, 0.01), alpha = (0.003, 0.5), beta = (0.3, 0.0005)
    n(0) = (100/101, 1/101), the steady state

Certified by the same program: e(1.05, 1.41) < 0.8228776, and e > 0.8350 on the whole boundary. So every minimizer is interior and critical, for the paper's main objective. Growth, exchange and alpha are in Table 1. The ratios alpha/beta are 0.01 and 1000, not 3. N = 2 with T = 31 is not the source's schedule of 30 windows. Floating point puts the minimizer at (1.03436, 1.43355) with e = 0.8228435. There dn_2(T)/dD_i = +0.23 and +0.33, so Lemma 2.5 fails at this minimizer.

Still open: equal ratios alpha/beta (in particular 3 and 3); T equal to the end of the last window when both weights are bounded away from 0; steady-state start for general N.

## 7. Required fixes (exact text)

**Fix 1. Theorem A, second sentence of the statement.** Replace "There is a nonempty open set of positive coefficients (r, gamma, alpha, beta, n(0)), with weights near (0,1), for which every minimizer satisfies" with:

> There is a nonempty open set of coefficients and weights (r, gamma, alpha, beta, n(0), p), all strictly positive, with n_1(0) + n_2(0) < K and p_1/p_2 small, for which every minimizer satisfies the following. The same holds with weights exactly (0,1). In the construction the ratios alpha_1/beta_1 and alpha_2/beta_2 are very different.

In the proof, replace "and beta_1, r_2, n_1(0) = mu < K positive" with "and beta_1, r_2, n_1(0) = mu < K and n_2(0) = nu < K - mu positive", and delete "and n_2(0) = nu" from the next sentence.

**Fix 2. Theorem A, sentence "Both clauses of the remark fail."** Replace with:

> Both clauses of the remark fail, read as statements about the model of section 2 for all coefficients and weights. The remark restricted to alpha/beta = 3 for both types, as in the source's simulations, is not refuted here. When both weights are positive, the source's Lemma 2.5 also fails at these minimizers: the weighted sum of the two derivatives is 0 and the first is negative, so the second is positive.

**Fix 3. Explicit example, first paragraph after the data.** Replace it with:

> The windows are [0, 0.02] and [1, 1.02]. The growth, exchange and alpha values lie in Table 1, and the cap and the start rule are the source's. The source also uses weights (0,1), but there it samples 0.1 <= alpha_1 <= 1 and 20 < alpha_1/alpha_2 < 100; here alpha_1 = 0.003 and alpha_1/alpha_2 = 0.06. The ratio alpha/beta is **not** the source's fixed value 3: it is about 0.027 and 167. Two windows with T = 2 is not the source's schedule of 30 windows.

**Fix 4. Explicit example, numbers.** Replace "The gradient is 0 to 29 digits, and the Hessian" with "The computed gradient there is below 1e-10, and the Hessian". Replace the bullet "**Limits.** ..." with:

> * **Limits.** Uniqueness of this minimizer is not proved. The conclusion also holds, certified by interval arithmetic, for weights (0.0001, 1) and (0.0002, 1) (audit-opus-2). In a coarse floating-point scan with weights (0.001, 1) the minimum was on the boundary.

**Fix 5. Proposition B, first sentence.** Replace with:

> Let r_i > 0, gamma_i > 0, alpha_i > 0, beta_i >= 0, r_1 and r_2 <= gamma_1 + gamma_2, n_i(0) > 0 with n_1(0) + n_2(0) <= K, and n_i(0) <= gamma_j K/r_i (j the other type). Let T be at or after the end of the last window.

**Fix 6. Proposition C.** Replace "n(0) = (s,s)" with "alpha_i > 0, n(0) = (s,s) with 0 < 2s <= K". At the end of the statement add: "Such a minimizer uses the full total and is not a critical point."

**Fix 7. "Open", first item.** If section 6 is accepted after its own review, replace with "The second clause for equal ratios alpha_i/beta_i, in particular for alpha/beta = 3 in both types." Until then keep the item and add "(an unreviewed answer for weights (1,1) is in audit-opus-2/AUDIT.md, section 6)".

**Fix 8. RESULT.md, first bullet of "What is not claimed".** This replaces the earlier referee's fix 2(b), which mentions only weights (0,1) and leaves out the ratios:

> * These two examples do not refute the second clause of the remark, that an optimal schedule is not a critical point: in both the gradient is nonzero. Section 1.4 of the proof shows the clause is true whenever exchange dominates crowding in a stated sense. It is false in general: with weights at or near (0, 1), and very different ratios alpha/beta for the two types, there are positive coefficients for which every optimal schedule leaves part of the total unused and all derivatives vanish (audit-opus/EXTENSION.md, checked by a second AI referee, not by a human expert). It remains open when both ratios are equal, as in the source's simulations.

## 8. Not checked

* Prior work: no search for Theorem A, A+ or the propositions. GitHub was not read, as instructed.
* The page images of the publisher's PDF. I used the saved text conversion of the journal article.
* `edge_enclosure.cpp` has not been verified by anyone else. It relies on IEEE double rounding and the compiler keeping it (`-ffp-contract=off`, no fast-math). Its point values agree to at least 9 digits with a separate DOP853 integration.
* Uniqueness of the minimizers, and all locations and Hessians, are floating point only.
* proof.md, RESULT.md and Lean were not re-refereed, except sections 1.1-1.5 and 3.1-3.2 of proof.md, which EXTENSION.md uses. I found no error there.

Programs: `edge_enclosure.cpp` (rigorous bounds; calls and results in `enclosure_output.txt`), `sensitivity.py`, `limit_check.py`, `explore_float.py` (floating point).
