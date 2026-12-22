# SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*
>
> *This is the second referee's report. `EXTENSION.md` is now [every-network.md](../every-network.md), `NOVELTY.md` was the literature search summarised in [PRIOR_WORK.md](../PRIOR_WORK.md), and `audit-opus/AUDIT.md` is the [first report](AUDIT.md). The programs named here are in the folder [second](second/). The short disproof and the repair, which this report says no second reader has checked, were derived again for [small-seeds.md](../small-seeds.md). Passages in square brackets shorten the original.*

# Second reading of EXTENSION.md

Theorems A, B, C and D are correct as stated in their own sections. I checked every step by hand. I checked the results with new code in quadruple precision. I found no mathematical error.

The claim about Theorem 3 of the 2020 paper is also correct. As printed, that theorem is false for unequal curing rates when the seed is allowed to shrink relative to the steady state. It is true when the seed fraction stays bounded below, and it is true for all seeds when the curing rates are equal. The fixes concern credit, the account of where the published proof fails, and loose headlines.

"The 2020 paper" is Prasse and Van Mieghem, J. Math. Biol. 81 (2020) 1299-1355. "The 2021 paper" is Prasse, Devriendt and Van Mieghem, Chaos 31, 063115. PDF page numbers refer to the Delft PDF of the 2020 paper and the Oxford PDF of the 2021 paper. `eps = R0 - 1`. `c0 = v_inf^T v(0)/|v_inf|^2` is the seed fraction. `E(t) = |v(t) - v_apx(t)|/|v_inf|`.

## Verdict per theorem

| Item | Verdict | How checked |
|---|---|---|
| Steps 0 and 1, equations (1) to (13) | Correct | By hand, all cross terms. `(lam_max(B-S) - w)/eps^2` agrees with `f^T G f` to four digits at `eps = 1e-4` on three networks |
| Theorem A | Correct | By hand. Own code, five networks, parallel and general seeds |
| Star example | Correct | By hand |
| Theorem B | Correct. Headline imprecise. One case left open and not flagged | By hand, plus numerics in the open case |
| Theorem C | Correct for every seed with `c0 -> 0`, not only parallel ones | By hand. Own code, three networks with unequal cures, two with equal cures as controls |
| Theorem D | Correct. Headline drops the conditions | By hand. Own code, two networks, five seed scales |
| Consequence for Theorem 3 | Correct. Account of the failing step is incomplete | By hand, by a second short argument below, and numerically |

### Numerics

The code is mine (`nim.c`, `ref.py`, `t1.py` to `t6.py`, logs beside them). It integrates the original equation for `v` with a Taylor method of order 24 in 113-bit arithmetic. Steady states and spectral data come from mpmath at 45 digits. No author code was used. To rerun, compile with `gcc -O3 -mcpu=native -o nim nim.c -lm` and run `python t1.py` and so on, in this folder. The code needs a machine where `long double` has 113 bits, such as 64-bit ARM Linux. For seeds below `1e-34` the first, linear phase is solved by the matrix exponential. I tested this shortcut against full integration. `t2.log` was made before a small change to where that phase stops. I reran its most extreme cases after the change and they agree.

Theorem A. The integral at `eps = 1e-1, 1e-2, 1e-3, 1e-4`, and the formula:

| Network | Seed | Integral | Formula (A) |
|---|---|---|---|
| Weighted path, cures (1, 1.7, 0.6) | general | 0.28592, 0.30694, 0.30941, 0.30968 | 0.30971 |
| same | 0.3 v_inf | 0.225547, 0.237972, 0.239245, 0.239373 | 0.239387 |
| Weighted triangle with a tail and one self-loop, cures (0.5, 1.3, 0.9, 2) | general | 0.44979, 0.49812, 0.50552, 0.50650 | 0.50663 |
| same | 0.3 v_inf | 0.166569, 0.177424, 0.178579, 0.178695 | 0.178708 |
| 5-cycle, five unequal cures | general | 0.28228, 0.31236, 0.31672, 0.31728 | 0.31736 |
| same | 0.3 v_inf | 0.071951, 0.080744, 0.081707, 0.081804 | 0.081815 |
| 5-cycle, equal cures (regular) | general | 0.24678, 0.26366, 0.26578, 0.26603 | 0.26607 |
| same | 0.3 v_inf | 0 (below 1e-20) | 0 |
| Weighted path, equal cures | general | 0.32549, 0.35435, 0.35855, 0.35911 | 0.35918 |
| same | 0.3 v_inf | 0.097306, 0.097618, 0.097629, 0.097630 | 0.097630 |

For parallel seeds, extrapolation from the last two values matches the formula to about 8 decimals. The limit is also reached when the cures approach their limit only at rate `sqrt(eps)`, so the direction of approach does not matter.

Theorem C. `sup E/eps` for `v(0) = c0 v_inf`:

| Network | eps | c0 = 0.3 | eps | eps^2 | eps^4 | eps^6 | Slope per unit of log(1/c0) | Predicted s K_f/4 |
|---|---|---|---|---|---|---|---|---|
| Path, unequal cures | 1e-4 | 0.0906 | 0.2642 | 0.5469 | 1.1253 | 1.7063 | 0.03154 | 0.03161 |
| Triangle with tail, unequal cures | 1e-4 | 0.0448 | 0.3077 | 0.6282 | 1.2718 | 1.9161 | 0.03497 | 0.03499 |
| 5-cycle, unequal cures | 1e-4 | 0.0234 | 0.0932 | 0.1843 | 0.3690 | 0.5543 | 0.01006 | 0.01007 |
| Path, equal cures | 1e-4 | 0.0345 | 0.0346 | 0.0346 | 0.0346 | 0.0346 | 0 | 0 |

The logarithmic factor is therefore real and its constant is `s K_f/4`. The integral `I` grows in the same way. On the path it is 0.24, 0.91, 1.94, 4.07, 6.20.

Extremely small seeds. For `c0 = exp(-L/eps)` the supremum follows `tanh(s K_f L/4)`. On the path at `eps = 1e-3`, `L = 10` it is 0.3056, against 0.3060. At `eps = 1e-2`, `L = 100` it is 0.9961, against 0.9964. For `c0 = exp(-1/eps^2)` at `eps = 0.05, 0.02, 0.01` it is 0.530, 0.912, 0.996 on the path and 0.583, 0.937, 0.998 on the triangle with a tail. The error does not shrink as `R0` approaches 1. It approaches its largest possible value.

Theorem D. For parallel seeds with `log(1/c0) = eps^(-1/2)` the integral of `E^2` is 0.0019, 0.0022, 0.0024 at `eps = 1e-2, 1e-3, 1e-4` on the path, and 0.0035, 0.0039, 0.0040 on the triangle with a tail. It does not tend to 0. So the condition `eps(1+log(1/c0))^2 -> 0` in part (ii) cannot be weakened to boundedness. The time average up to 1% relative closeness fell in proportion to `eps`, up to the expected logarithms, at all five seed scales.

## Theorem 3 of the 2020 paper

### (a) Do the printed hypotheses allow these seeds? Yes.

* Assumption 2 (PDF p. 6) asks for `0 <= v_i(0) <= v_inf,i` and `v_i(0) > 0` for at least one node. There is no lower bound.
* Theorem 3 (printed p. 1308, PDF p. 11) adds only `|xi(0)| = O((R0-1)^p)` for some `p > 1`. For `v(0) = c0 v_inf` we have `xi(0) = 0`, so this holds for every `p`, and `s = 2`.
* These seeds are not contrived. The text says the result covers a `v(0)` that is "small or parallel to the steady-state vector". Section 6.3 says again that `v(0)` must be parallel or "converge to zero". The paper's own sufficient condition, `|v(0)| = O((R0-1)^p)` with `p > 1`, forces `c0 = O((R0-1)^(p-1)) -> 0`. So the regime where the bound fails is the paper's own "small" regime.

### (b) May the constants depend on the initial state? This does not rescue the printed statement.

* The theorem says "there exists some constant sigma". Section 3 defines the order symbol by a constant valid along the limit. So sigma may depend on the family `(B, S, v(0))` followed as `R0` approaches 1, but not on `R0`.
* That is already enough for the counterexample. Fix one family with `c0 -> 0`. Then `sup E/(R0-1)` is unbounded along that one family.
* If sigma may change with `R0`, the statement says nothing.
* One restricted reading does stand. If the seed fraction `c0` is fixed, or bounded below, the theorem is true. Some of the text fits that reading. The paper calls `Upsilon(0)` a "constant", Corollary 1 fixes the ratio `r0`, and most simulations use `v(0) = 0.01 v_inf`. But the restriction is not stated. It conflicts with "small or parallel" and with the 2021 restatement.

### (c) Where does the proof fail?

In Appendix E, in the passage from Lemma 10 to Lemma 11.

1. Lemma 10 bounds the perturbation in the equation for `c(t)` by a constant `kappa = O((R0-1)^s)`. For small `c` this is not small compared with the main term `w c(1-c)`. The lower comparison function uses `Upsilon(-kappa) = artanh( 2w(c0-1/2)/sqrt(w(w-kappa)) )`. The argument is below -1 once `c0(1-c0) < kappa/(4w)`, that is for `c0` below a constant times `(R0-1)^(s-1)`. So the comparison function is not defined for such seeds. For example on my path network with `kappa = eps^2` this happens below about `0.23 eps`.
2. Lemma 11 claims one constant `sigma_1` for all `t` and small `kappa`. The proof says that the right side of (104) is finite for every `t` and tends to 0 as `t` grows. That gives a constant for fixed parameters. It does not give one along the limit. Here `e^(-2 Upsilon(0)) = (1-c0)/c0`, and the derivative of `Upsilon` at 0 has size about `1/(8 w c0)` for small `c0`. Both blow up as `c0 -> 0`.
3. There is a smaller flaw that does no harm. Even for fixed `c0` the constant in Lemma 11 grows like `1/w`. The correct bound is a constant times `kappa/w`, which is what (22) needs.
4. The failure is not only in the method of proof. The true initial growth rate is `lam_max(B-S)`. By the variational principle `lam_max(B-S) >= x1^T(B-S)x1 = w`, with equality only when all curing rates are equal. The gap is `(R0-1)^2 (f^T G f + o(1))`. A seed fraction `c0` needs a time of about `log(1/c0)/w` to grow. Over that time the gap shifts the log-odds by about `(R0-1) s K_f log(1/c0)`.

**A second, shorter disproof.** It uses none of Theorems A to D. Fix one network with unequal cures and `R0 > 1`. Let `c0 -> 0` with `v(0) = c0 v_inf`. Until it saturates, the exact solution grows like `c0 e^(lam t)` with `lam = lam_max(B-S) > w`. It reaches half of `v_inf` at time `log(1/c0)/lam + O(1)`. At that time the log-odds of the approximation are `-(1 - w/lam) log(1/c0) + O(1)`, which tends to minus infinity. So the approximation is still near 0, and `sup E` is at least about 1/2. In fact it tends to 1. Now choose, for each network in a sequence with `R0 -> 1`, a seed small enough that `sup E >= 1/4`. All hypotheses of Theorem 3 hold with `xi(0) = 0`, and (21) fails. Numerically, on the path at `R0 = 1.1` with `c0 = e^-10, e^-100, e^-1000`, `sup E` is 0.026, 0.269, 0.992. It is easy to check and leaves no room for dispute about constants.

### (d) What rescues it?

* **A lower bound on the seed.** If `c0 >= c_* > 0` along the limit, (21) and (22) hold, with sigma growing at most like `1 + log(1/c_*)`. A fixed ratio `v(0) = r0 v_inf` is a special case. The condition `v(0) <= v_inf` alone does not help.
* **Equal curing rates.** If all cures are equal along the whole sequence, then `lam_max = w` and the theorem holds for every seed. The homogeneous Corollary 3 is safe. Cures that become equal only in the limit are not enough.
* **A weaker bound for all seeds.** `sup E <= C( |xi(0)|/|v_inf| + (R0-1)(1 + log(1/c0)) )`. So for seeds that are only polynomially small the error still tends to 0, and only a logarithm is lost. For `1 < p < 2` and such seeds the bound (21) survives as printed.
* **A one-symbol repair.** Replace `w` in (20) by the largest eigenvalue of `B - S`. Then `sup E <= C( |xi(0)|/|v_inf| + (R0-1) )` for every admissible nonzero seed, on every network. This gives the printed rate with no condition on the seed fraction.

  *Proof.* Let `A = B - S`, `lam = lam_max(A)`, `y1` its positive unit eigenvector, `X = v/|v_inf|`, `om = v_inf/|v_inf|`, `a = |v_inf|`, `y = y1^T X`, `r = X - y y1`. As `X >= 0`, `|X| <= C y`. From `X' = AX - a X∘BX` we get `y'/y = O(a)`. The spectral gap then gives `|r| <= C e^(-gamma t) y(t) + C a y(t)^2`, with a smaller `gamma` if needed. So `y' = lam y - a theta y^2 (1 + O(a) + O(e^(-gamma t)))`, where `theta = y1^T(y1∘B y1)`. Put `u = 1/y`. This becomes the linear equation `u' = -lam u + a theta(1 + O(a) + O(e^(-gamma t)))`. Hence `u = e^(-lam t) u(0) + (a theta/lam)(1 - e^(-lam t)) + O(a)`. Since `y1 - om = O(eps)`, the steady state gives `a theta/lam = 1 + O(eps)`, and `u(0) = (1 + O(eps))/c0`. The repaired logistic `q` satisfies `1/q = e^(-lam t)/c0 + 1 - e^(-lam t)`. So `u = (1 + O(eps))/q` uniformly in `t` and in the seed, and `|y - q| = O(eps)`. Finally `|X - q om| <= |r| + |y - q| + O(eps)`, and the initial part of `r` is at most `|xi(0)|/|v_inf| + O(eps)`. ∎

  *Check.* With this slope `sup E/eps` stays at 0.102 on the path, 0.042 on the triangle with a tail and 0.022 on the 5-cycle, down to `c0 = eps^6`. On the first two it stays there down to `c0 = exp(-100/eps)` at `eps = 1e-2`. For a seed on one node only, with fractions down to about `e^-3000`, it stays below 0.10.

**Other statements affected.** Theorem 4 of the 2020 paper compares `v` with a homogeneous system whose growth rate is exactly `w`. It fails in the same way. For parallel seeds on the path at `eps = 1e-4`, `sup |v - v_hom|/(eps|v_inf|)` is 0.091, 0.265, 0.548, 1.707 for `c0 = 0.3, eps, eps^2, eps^6`. With equal cures it stays at 0.140. Corollary 2 rests on the same bound. Corollary 1 fixes `r0` and is not affected.

### (e) Did the authors restate or repair it? They restated it. I found no repair.

* **Prasse's thesis (2021)**, Theorem 3.7, (3.16)-(3.17), PDF p. 52. Same bound. It adds explicitly that `|v(0)| <= sigma~ (R0-1)^2` meets the condition with `p = 2`. Lemmas B.10 and B.11, PDF pp. 223-225, repeat the proof.
* **The 2021 paper**, Fig. 3 and text, PDF p. 8. It says that if `|v(0)| <= sigma~ (R0-1)^2` then `|v(t) - v_apx(t)| <= sigma (R0-1)^2` at every time. Such seeds have `c0 = O(R0-1)`, so this fails by a logarithm for unequal cures. With parallel seeds of norm `(R0-1)^2` the ratio is 0.149, 0.256, 0.370, 0.489, 0.610 on the path and 0.144, 0.312, 0.464, 0.613, 0.762 on the triangle with a tail, at `eps = 1e-1` to `1e-5`. For a seed of that norm on one node, the initial mismatch is larger and hides the logarithm until `eps` is about `1e-5`. The caption of Fig. 3 names Theorem 3 of the 2020 paper as its source.
* **Prasse, Achterberg and Van Mieghem (2022)**, Proposition 4 and footnote 2, refer back to the 2020 theorem.
* Crossref lists no update to either article (queried 22 December 2026). This does not exclude a private or unindexed correction.
* The same 2021 paper does withdraw Conjecture 1. See F1.

### Summary in fair wording

> **A gap in the range of Theorem 3.** Theorem 3 of Prasse and Van Mieghem (2020) bounds the relative error of the logistic approximation by a constant times $`R_0-1`$, uniformly in time, when the initial state is small or parallel to the steady state. The bound holds when the initial state is at least a fixed fraction of the steady state. It also holds for every initial state when all curing rates are equal. As printed, the theorem has no lower limit on the initial state. For unequal curing rates it then fails. If the initial state is $`c_0v_\infty`$ and $`c_0\to0`$ as $`R_0\downarrow1`$, the error is at least a constant times $`\min\{1,(R_0-1)\log(1/c_0)\}`$. For initial fractions that shrink like a power of $`R_0-1`$, the error still tends to zero and only a logarithmic factor is lost. For extremely small fractions, such as $`c_0=e^{-1/(R_0-1)^2}`$, the error does not tend to zero.
>
> The reason is simple. The approximation grows at the rate $`w`$. The exact solution first grows at the largest eigenvalue of $`B-S`$, which is larger by a term of order $`(R_0-1)^2`$ when curing rates differ. A very small outbreak takes long enough for this difference to add up. In the published proof, Lemma 11 takes a constant from a bound that depends on the initial fraction, and that bound is not uniform as the fraction tends to zero. Replacing $`w`$ by the largest eigenvalue of $`B-S`$ restores the stated rate for all admissible initial states.
>
> The paper's simulations with a fixed fraction, its Corollary 1 and its homogeneous case are not affected. We found no published correction. The authors have not reviewed this note. The proofs were written and checked by AI systems and by numerical tests. They have not been formally verified or peer reviewed.

"Fails for vanishing seeds when curing rates differ" is an accurate short form.

## Findings, most serious first

**F1. Credit. The authors declared Conjecture 1 wrong in 2021.** The published 2021 paper, p. 063115-9 (PDF p. 10), says: "Theorem 4 implies that Conjecture 1 in Ref. 42 is wrong." It adds that this holds at least for the complete graph and general initial states. The line is also in the accepted manuscript. It is not in arXiv v1, which is why the earlier audit missed it. The refutation is not new. NOVELTY.md has this right. These texts have it wrong:

* EXTENSION.md, line 3. Replace the last sentence, "Its novelty has not been searched.", with:

  > Prior work: the authors already stated that Conjecture 1 is wrong, for the complete graph and general initial states ([Prasse, Devriendt and Van Mieghem, Chaos 31 (2021), 063115](https://doi.org/10.1063/5.0048779), p. 063115-9, after Theorem 4). Exact agreement on regular networks with equal curing rates and constant seeds is known (2020 paper, discussion after Corollary 3, crediting Van Mieghem 2014; Chaos 2021, Corollary 2). The limit of the integral for equal infection rates with self-loops follows from their Theorem 4. The linear decay of the time average was seen numerically in Section 6 of the 2020 paper. A search on 22 December 2026 found no earlier general limit formula and no earlier report of the failure in Theorem C. Six citing records could not be checked.

* RESULT.md, last section. Replace "The December 22, 2026 recheck found no explicit resolution of the quoted integral conjecture." with:

  > The authors stated in 2021 that the conjecture is wrong, as a consequence of their Theorem 4 ([Chaos 31, 063115](https://doi.org/10.1063/5.0048779), p. 063115-9). The statement is in the journal version and not in the arXiv preprint. What we add is an example without self-infection, its exact limit, and the Lean proof.

* PRIOR_WORK.md, line 3. Replace "I found no explicit settlement of **the displayed 2020 integral conjecture**." with:

  > The authors declared the 2020 conjecture wrong in the published version of their 2021 Chaos paper, p. 063115-9.

  Line 8. Replace "The theorem does not explicitly discuss the conjectured integral." with "The journal version states that this theorem makes Conjecture 1 wrong. It does not compute the integral."
* audit-opus/AUDIT.md, F1, F2, F3 and F5. Do not apply them as written. In F2 the sentence "They do not mention the integral conjecture." is false. In F1 replace "A negative answer already follows in a few lines from" with "The authors stated this in 2021, as a consequence of". In F3 and F5 use the replacements above.

**F2. The failing step in Theorem 3 is described too briefly, and the scope is missing.** In EXTENSION.md, section Theorem C, replace the text from "The step that fails is Lemma 11" to the end of the paragraph with:

> The step that fails is in Appendix E. Lemma 10 bounds the perturbation of the logistic equation by a constant `kappa`. For `c(0)` below a constant times `(R0-1)^{s-1}` the lower comparison function is not defined, because the argument of the artanh is below -1. Lemma 11 then takes a constant from (104) at fixed parameters. That bound contains `e^{-2 Upsilon(0)} = (1-c(0))/c(0)` and is not uniform as `c(0) -> 0`. The cause is real and not only a matter of proof. The initial growth rate of the exact solution is the largest eigenvalue of `B-S`. It is at least `w`, with equality only for equal cures, and exceeds `w` by `(R0-1)^2 (f^T G f + o(1))`. Small seeds give this time to accumulate. Theorem 3 does hold if `c(0)` is bounded below, or if all cures are equal along the sequence. The seeds used here lie in the paper's own range: `|v(0)| = O((R0-1)^p)` with `p > 1` forces `c(0) -> 0`. The restatement in the 2021 Chaos paper (Fig. 3, `|v(0)| <= sigma (R0-1)^2`) fails by a logarithm in the same way.

**F3. Theorem B leaves a case open and does not say so.** The case is a homogeneous limiting network with `c(0) -> 0`. The text must not be called a complete criterion. After Theorem B (ii) insert:

> The case of a homogeneous limiting network with `c(0) -> 0` is not covered by (ii). There the answer depends on how the network approaches its limit. If the cures and the row sums are equal along the whole sequence and the seed is parallel, `I = 0`. If they are equal only in the limit, `I` can diverge for parallel seeds.

Evidence for the last sentence: the 5-cycle with cures `1 + d_i/sqrt(log(1/eps))`, `d = (0, 0.4, -0.2, 0.1, -0.3)`, and `v(0) = c0 v_inf` with `log(1/c0) = log(1/eps)^3`. The integral is 0.94, 2.17, 3.91 at `eps = 1e-2, 1e-3, 1e-4`. A proof is immediate from the second disproof above. For each `n` take `c0` so small that `sup E` is near 1. The approximation then lags for a time of order `log(1/c0)`, so `I` can be made as large as one likes.

**F4. Theorem B headline.** "The conjecture fails almost everywhere" is not a precise claim. Replace the first two sentences of that bullet with:

> The conjecture as printed fails on every network, since seeds that stay away from the direction of `v_inf` keep the integral positive. Outside one special case it fails even for seeds parallel to `v_inf`. The special case is a limiting network with equal cures *and* equal row sums. In all other cases the integral tends to 0 only for seeds that already converge to the steady state.

**F5. Theorem D headline.** It promises too much. Replace the bullet with:

> **Theorem D (true replacements).** On every network the error averaged over `[0,T]` tends to 0 when `T/(1+log(1/c(0))) -> inf`. It is `O(R0-1)` when `T` is the time to come within a fixed small relative distance of the steady state and the seed starts further away than that. The integral of the *squared* normalised error tends to 0 exactly when `|xi(0)|/|v_inf| -> 0`, provided `(R0-1)(1+log(1/c(0)))^2 -> 0`. For unequal cures this proviso cannot be weakened to boundedness.

The last sentence follows from Theorem C. On a window of length `2/w`, `E >= k eps log(1/c0)`, so the integral of `E^2` is at least a constant times `eps log(1/c0)^2`.

**F6. The remark on Section 6 misreads the stopping rule.** The paper stops at `|v_i(t) - v_inf,i| <= 0.01` (PDF p. 15). This is an absolute tolerance. I checked the page image, and the thesis has the same formula. When all `v_inf,i` are below 0.01 the printed rule gives stopping time 0. So "the averaging time grows like 1/(R0-1)" is not right in the limit for the rule as printed. Replace the last paragraph of the section Theorem D with:

> The statistic of Section 6 is a componentwise version of this average. The paper stops averaging at the absolute tolerance `|v_i - v_inf,i| <= 0.01`, while part (i) uses a relative tolerance. For the range where `v_inf` is well above 0.01 the two are comparable. With a relative tolerance the averaging time grows like `1/(R0-1)`, so a linear decrease of the average is what one expects when `I` tends to a *positive* constant.

F4 of audit-opus/AUDIT.md has the same slip. Replace its second sentence, "That time grows like $`1/(R_0-1)`$.", with "Measured to a fixed relative tolerance, that time grows like $`1/(R_0-1)`$."

**F7. Growth wording in Theorem C.** The ratio `sup E/(R0-1)` grows like `min(1/(R0-1), log(1/c0))`. Do not write "grows like log(1/c0)" without the range `(R0-1) log(1/c0) <= 1`. The display in EXTENSION.md is right. NOVELTY.md makes the same point.

**F8. Small additions, optional.** State in Theorem C that it holds for all admissible seeds with `c(0) -> 0`. Replace "With `c(0)` bounded away from 0 and 1" by "With `c(0)` bounded away from 0"; the upper restriction is not needed.

## The credits asked for in NOVELTY.md

They are right. I confirmed against the texts: Conjecture 1 declared wrong (Chaos, PDF p. 10); Corollary 2 and Fig. 3 (p. 8); Theorem 4 (p. 9); thesis Theorem 2.17 (PDF p. 37), Theorem 3.7 (p. 52), Corollary 3.11 (p. 55), Lemma B.11 (p. 224); 2020 paper PDF pp. 6, 11, 13, 48; Persoons and Van Mieghem 2026, (5)-(7) (PDF p. 4). I re-derived the page's deduction for the complete graph with self-loops, `xi' = -(delta + N beta y) xi`, and the limits `z/delta_*` and `z^2/(2 delta_*)`. They are correct and agree with Theorem A. The verdict CLEAR for the failure of Theorem 3 agrees with what I saw. It rests on the search described there, with six citing records unaccounted for.

## What was not checked

* The Lean files, the two-node result and proof.md beyond the parts EXTENSION.md uses.
* The literature search itself. I did not repeat it. I only read the sources named above and queried Crossref for updates.
* Van Mieghem (2014). The Delft host failed the TLS certificate check, so I did not open it. That credit rests on the 2020 paper's own citation.
* Networks with more than five nodes, and values of `R0 - 1` below 1e-5.
* The size of the constants `k`, `C` and `gamma`.
* Corollary 2 of the 2020 paper was assessed by its dependence on Theorem 3 only.
* The repair with `lam_max` is my own addition. No second reader has checked it, and I made no novelty search for it.
