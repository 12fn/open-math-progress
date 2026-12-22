# SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*
>
> *`EXTENSION.md` is now [convergence.md](../convergence.md), and `own.py` and `inverse_norms.py` are in [programs](programs/). "The folder" means the draft. Passages in square brackets shorten or replace the original. The 2020 paper in Symmetry, listed under "Not checked", was read later by the session that built this page.*

The three verdicts are correct, and I found no gap in the proof. The fixes below are to wording, attribution and one missing consequence. None changes a theorem.

## 1. Comparison with the papers

I fetched arXiv 2102.06987v3 and 2104.14771v1 and read seasonal pp. 3-8 as page images, not only as extracted text.

**Homogeneous.** (5), (6) on pp. 2-3, (8) on p. 3 and Conjecture 1 on p. 4 match the folder: rows n, n+1, columns x, y, all n >= 0, hypothesis h_0 > 0.

**Seasonal (8).** These items match: the table on p. 5 (rows 0-3), the recursions from n = 4, and the matrix on p. 6. That matrix has rows n+1, n+2, n+3 minus row n, and columns alpha, beta, gamma. Conjecture 1 is quoted correctly.

**Seasonal (9).** The table and recursions on p. 6, the matrix on p. 7 and Conjecture 2 all match. The balance weights 1, A, L, s_0 are the left side of (7), p. 4.

**Misprints in the source.**
- The two that the folder reports are real: the minus before phi(n-4) in (3), and 1/s_0 in the delta-bar recursion.
- The folder misses one that touches a column it uses. The alpha-bar recursion on p. 6 prints alpha_{n-3} without its bar. It must be alpha-bar_{n-3}, as (2) and the beta-bar line show. See Fix 4.

## 2. The sign in (8): the printed inequality is wrong

The folder uses exactly the printed row and column order.

- **Every law fails at n = 0.** D_0 = -(1+A+L+s_0)/s_0 <= -1, with A, L >= 0. So 1 <= D_0 fails for every admissible law, not only for the zero-claim example.
- **The authors' own Example 1 (p. 17) has the reversed sign.** For X ~ Poisson(1), Y ~ Poisson(2), I solved (8) with a zero right side, as in Remark 1. At their n = 150 this returns 0.442, 0.650, 0.790, which are the values in Table 1. The determinants are D_0 = -35.96, D_1 = +546.5, D_2 = -8184.5 and D_150 = -2.4e178. The coefficients are therefore right, and the even-index determinants are negative.
- **The paper's proved one-dimensional case agrees with the folder.** Under s.1 or s.2, alpha-hat_1 - alpha-hat_0 = alpha-hat_1 - 1 < 0 at n = 0. This is the d = 2 case of the folder's formula (3).
- **Likely origin.** Alencenovič's 2021 thesis (Prielaida 1, p. 12) states the printed sign pattern for the full four-by-four matrix with four free initial values. That determinant starts at +1, and the pattern is true there. The paper eliminates phi(3) and takes differences, which introduces the factor (-1)^3 at n = 0. It is consistent with the evidence, but still an inference, that the old signs were carried over.
- **Other readings.** Reversing the row order, or subtracting in the opposite direction, would restore the printed sign. Neither is what (8) prints. Under any reading, |D_n| is at least 1 and nondecreasing, so the matrix is nonsingular.
- **Journal version** (Comm. Statist. Theory Methods 52(17), 6161-6178). The publisher returned 403, and OpenAlex and Unpaywall list only the arXiv copy as open. Whether the journal corrects the sign is **unknown**. Every sign statement must be tied to arXiv v1. Ask the authors; do not tell them that their published paper is wrong.

## 3. The convex-hull proof

Each step was checked by hand.

- **Where zero lies.** For differences, the balance relation has nonnegative weights and positive last weight, so zero is in the hull of the first d rows. For full rows, zero is adjoined as a vertex.
- **Induction.** In (1), every row before v_{n+d} is in K_n. After expansion, a_n + b_0 + (sum of b_i) + b_* = 1 with all terms nonnegative. Hence a_n <= 1 - b_0. Since a_n > 0, 1 - b_0 > 0 and the division is legal. The normalised weight a_n/(1 - b_0) is in (0, 1]. This gives K_n inside K_{n+1}, so zero and all older rows persist.
- **No circularity.** The hull may be degenerate, and invertibility is never assumed.
- **Determinant step.** For differences b_* = 0, so (4) lifts to rows (1, v). For full rows, the zero vertex contributes a zero determinant. Moving the new row last costs d - 1 swaps. The ratio is (1 - b_0)/a_n, between 1 and 1/a_n.
- **Formula (3).** The cofactor sign (-1)^{d-1} is correct.
- **Killed kernel.** Pairs with i >= u+2 and i+k <= u+3 are exactly (u+2,0), (u+2,1), (u+3,0). This reproduces the corrections in (2) and in both barred recursions. The top weight is s_m, uncorrected for m = 0, 1 at every u >= 0.
- **Vanishing probabilities.** Only a_n > 0 is used. Point masses, gaps, even support and either orientation of minimum one are covered. Equality can occur (zero claims, period 4), so weak monotonicity is the right statement.
- **Sections 4 and 5.** The inverse bounds 1 and 2 and the determinant quotient are correct.

## 4. Hypotheses

- No mean condition is used for the determinants. It can be dropped, including for infinite means. Total mass below one is also allowed, if X-bar(t) is read as one minus the prefix sum.
- h_0 > 0, s_0 > 0, and s_0 = 0 < s_1 are needed for the divisions that define the sequences. They cannot be dropped as stated.
- E(X+Y) < 4 **is** needed for (7), and therefore for (8) and (9) to describe survival probabilities. See section 6.

## 5. Independent computation

`own.py` is written from the printed formulas and shares no code with the folder. It uses exact rationals, n = 0..32, and random laws of lengths 1 to 13 with many zero masses and weights from 1 to 1000. Some laws have total mass below one.

| Statement | Laws | Failures | Laws violating the mean condition |
|---|---|---|---|
| Homogeneous Conjecture 1, adjacent form | 150 | 0 | 67 |
| (8), corrected sign | 110 | 0 | 49 |
| (8), printed sign | 110 | 110 | 49 |
| (9), X has minimum 1 | 70 | 0 | 33 |
| (9), Y has minimum 1 | 70 | 0 | 32 |

`inverse_norms.py`, on 60 laws of each type for n <= 13, found largest inverse row-sum norms of 1 (homogeneous), 1.4995 (8) and 1 (9). These are within the claimed bounds.

The [draft's] `verify.sh` was rerun in a scratch copy, and every step passed.

## 6. What this gives the authors

Remarks 1, 2 and 4 of the seasonal paper propose solving (8) or (9) with the right side replaced by zero, and leave open whether the matrix can be singular. The exact consequence is:

> Let E(X+Y) < 4, with s_0 > 0 for (8) or s_0 = 0 < s_1 for (9). In exact arithmetic the truncated system has a unique solution at every n. Its error in every initial value is at most 2 max_i(phi(n+i) - phi(n)), which tends to zero.

The error bound needs the folder's inverse bound (proof.md, section 4), not invertibility alone. A matrix can be invertible at every index while the approximations fail to converge. The folder has both ingredients but never states convergence, which is its most useful result for these authors.

Limits that must be stated:
- Invertibility does not remove E(X+Y) < 4. That condition enters through (7).
- The method assumes that the masses and the mean are known exactly.
- Nothing is proved about floating-point error. Example 1 has a determinant near 1e178 at n = 150, so working precision matters.
- The case s_0 = s_1 = 0 is outside these two conjectures. The paper treats it separately in Theorems 4 and 5.

For the homogeneous paper, the same argument removes the assumption that the limits of the ratios (10) exist. It also removes the second-moment condition from the limit formulas in Corollary 4. See EXTENSION.md.

## 7. Lean

I rebuilt it with Lean 4.33.1. There is no `sorry`, `native_decide` or added axiom, and the axiom lists are the standard three.

The four theorems prove, for sequences built by recursion from the masses:
- the adjacent and parity inequalities for all three determinants;
- failure of the printed pattern for **every** law with s_0 > 0;
- the value -4 for zero claims.

The definitions of `A`, `L`, `survived`, `H`, `B` and `C` match the papers, in the printed order.

Not in Lean: random variables, survival probabilities, equations (7)-(9) as statements about phi, the mean, the upper factor 1/a_n, the general-d lemma, the inverse bounds, and any convergence claim. Nonsingularity is an immediate corollary but is not a named theorem. RESULT.md is accurate except that it omits the upper factor from its paper-only list (Fix 5).

## Required fixes

**Fix 1. RESULT.md, item 2.** The text refers to an internal [test] and leaves the journal caveat to the end. Replace the two sentences [on an internal numerical test] with:

> This concerns arXiv version 1. We could not access the journal version and do not know whether it prints the same sign. Alencenovič's thesis states the same sign pattern for the full four-by-four matrix, where it is correct. Taking differences after eliminating φ(3) reverses the initial orientation. The matrix is nonsingular at every index, as the authors expected.

**Fix 2. RESULT.md, "Why it works", last paragraph.** Replace "This controls errors in the right-hand side of an exact solve." with:

> Consequently, when E(X+Y)<4, replacing the right side of (8) or (9) by zero gives, in exact arithmetic, a unique solution at every n. Its error in each initial value is at most 2 max_i(φ(n+i)−φ(n)), which tends to zero as n grows. The condition E(X+Y)<4 is still needed, because the balance equation (7) uses it.

**Fix 3. RESULT.md, item 1.** Coffman (p. 3) reports that the 2020 paper conjectured the stronger bound D_{2n+1} <= -1/h_0. It follows at once, and omitting it invites the question. After "without a moment condition." add:

> Since $`D_1=-1/h_0`$, this also gives $`D_{2n+3}\le D_{2n+1}\le-1/h_0`$, the form that Coffman attributes to the 2020 paper.

**Fix 4. proof.md, section 2, "For clarity" paragraph.** Replace "Neither line is needed. We use the explicit coefficient tables and recursions defining the matrices, without changing any of their entries." with:

> Neither line is needed. The $`\bar\alpha_n`$ recurrence on p. 6 also prints $`\alpha_{n-3}`$ without its bar. We read it as $`\bar\alpha_{n-3}`$, as equation (2) requires. Otherwise we use the printed coefficient tables and recursions unchanged.

**Fix 5. RESULT.md, "Verification and trust".** Replace "The arbitrary-dimensional extension and inverse bounds are paper results only." with:

> The arbitrary-dimensional extension, the upper growth factor, the inverse bounds and the convergence statement are paper results only. The Lean files treat the recurrences and do not define survival probabilities.

**Fix 6. RESULT.md, "Prior work and gaps".** Remove the internal references:
- Replace [the sentence that mentions an internal audit] with "There is a substantive overlap. \[Ricnov's board report\]", keeping the link.
- Replace [the sentence on one missing citation and on code repositories] with "one of nine listed citations of the homogeneous paper was not recovered, and code repositories were not searched".

## Not checked

- The seasonal journal text and the 2020 Symmetry paper (both 403). The 2020 conjecture is known here only through Coffman's thesis.
- Priority. Web search was unavailable, GitHub was [not searched], and I did not re-examine the Left to Solve reports.
- arXiv's listing query returned 429. I searched the text of five later Grigutis preprints and the VMSTA 2022 note for determinant and conjecture statements, without reading them in full. None states a resolution or a corrected sign for these conjectures.
