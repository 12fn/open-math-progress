SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

The main theorem is correct as stated, and the Lean proof covers its core. The fixes are one gap in a side claim (section 8(e)), two misdescriptions of what the paper says, wrong equation numbers, and small wording points.

Reading used: V is any real polynomial of degree at most 2 in the eight variables; S = U − Φ − f·∇V is SOS, or only nonnegative; Φ = 1 + (2θ02+4θ04)/R as in the paper's (33). The other expression for the heat transport, (11), gives the same optimum, because the paper's (34) moves between them with a linear V. The result is about the best bound from quadratic V. It is not the true maximum, and RESULT.md says so.

## Required fixes

**F1. Equation numbers do not match the cited arXiv v2.** In the v2 PDF the model is (10) (Eq. (9) is the Fourier ansatz), the relations are (41) ((43) is the monomial vector), and the k ≤ k′ bound is (49) ((47) is a different formula). (39), (45), (D.1), (D.4)–(D.7) are right. v1 numbers differ too. The journal version was not seen. Replace, in RESULT.md, proof.md, lean/HK8.lean comments, lean/faithfulness.md and check_identities.py:
- "Eq. (9)" → "Eq. (10)"
- "(43)" → "(41)"
- "(47)" → "(49)"

and add once: "Equation numbers are those of arXiv v2."

**F2. proof.md section 2: "The paper assumes d1 = d2 = d3 = 0; here that is derived."** This is wrong. The paper says (40) is "the most general quadratic V" that is symmetric with cancelling cubic terms, so it states the same fact without details. Replace with:
> "The paper states that (40), which has no d-terms, is the most general form under these two conditions; the short derivation is included here."

**F3. proof.md section 8(e): gap for R ≤ L1.** The paper supports the bound 1 by global attraction of the origin. It displays no quadratic V. At R = L1 the value 1 is not attained by any quadratic V, only approached. Replace the first two sentences of (e) with:
> "For L1 < R ≤ R′ the optimum is 3 − 2L1/R: the paper gives a quadratic V, and the L1 equilibria attain the value. For R < L1 the optimum is 1, attained by the zero equilibrium. A quadratic V with U = 1 is c1 = 1/(2R), c2 = 1/(4R), c8 = 1/(8R(L1−R)), c3 = A L1 c8/σ, c5 = B L2 v² c8/σ, where for k ≤ k′ we take v = 1 and c9 = 9(α+β)/32 as in (d), and for k > k′ we take v = 1/(rρ) and c9 = 108c5/(B(5x+11)). Then Q4 ≥ 0 is immediate, Q2 ≥ 0 as in (d) or section 5, and Q1, Q3 ≥ 0 reduce to 8Rc8(L1 − R) ≥ 1 and 8Rc8(L2 v(2−v) − R) ≥ 1. The second follows from the first, since L2 v(2−v) = L1(2rρ−1)/r² > L1 when v = 1/(rρ). At R = L1 the infimum is still 1: keep c2, c3, c5, c9 as above, take c1 = 0 and c8 large; then Q1, Q2, Q3 ≥ 0 and Q4 ≥ 0 needs only U − 1 ≥ 1/(16R²c8), which tends to 0. But it is not attained: U = 1 forces c1 = 1/(2R), and at ψ11 = 1, θ11 = A²/k, all other variables 0, S then equals −A²/(4R) < 0."

And in section 0 replace "Let **U₂\*** be the smallest U obtainable" with "Let **U₂\*** be the infimum of the U obtainable".

**F4. RESULT.md, first paragraph: "They found the best such bound in three of four parameter regimes."** For k ≤ k′, R > R′ the paper only has numerical evidence of optimality, as RESULT.md itself says later. Replace with:
> "They proved the best such bound in two of four parameter regimes, and in a third proved a bound that their numerics suggested is the best."

**F5. RESULT.md, Limits: "The paper shows that V of higher degree gives smaller bounds."** Replace "shows" with "reports numerically".

**F6. proof.md section 8(d): "Lower bound, valid for every k > 0."** Replace with "Lower bound, valid for every k > 0 and R > (L1+L2)/2."

**F7. proof.md section 6: the paper's (D.5) allows c8 = 0.** Add:
> "The paper's (D.5) also allows c8 = 0, where (D.6) is undefined. That case is infeasible: Q1 ≥ 0 would force c1 = −4σc3/A ≤ 0, while Q4 ≥ 0 would force c1 = 1/(2R)."

Suggested, not required:
- 8(c): note that the limit 5 is already in the paper (section 7.4); only the 1/R term is new.
- RESULT.md, first paragraph, last sentence: "gives the optimum explicitly, in terms of one root of a quartic".
- Before publishing remove the working files.

## What was checked

1. **Paper.** v2 fetched from arXiv and its page 6 read as an image. All eight ODEs, Φ, L1, L2, k′, R′ (39), the relations, the blocks (45), (D.1), (D.4)–(D.7) and the quotation match. The form of R′ in proof.md is the paper's formula rewritten; correct. The paper does not contain a proof that the reduction is exact, a solution of (D.5)–(D.7), or a proof that (49) is optimal. It says it was "unable to derive an analytical expression". The follow-up paper arXiv 2203.02067 has nothing on it.
2. **Section 2.** Symmetry group and invariants rederived: 2 linear and 12 quadratic, as listed. Cubic cancellation gives the stated relations. The degree class matches the paper's. Solving the cubic condition over all 36 quadratic coefficients, without symmetry, leaves the same 4-parameter family (`programs/cubic_kernel.py`), so averaging only removes linear terms.
3. **Section 3.** Every coefficient vanishes; u ≥ 1, v < 1 and all square roots are real (5x−4 > 0 in this regime). One point is enough: S of the averaged V at a point is the mean of S over four points.
4. **Section 4.** Sign cases rechecked, including q1 = 0, q2 = 0 and q4 ≤ 0. The argument holds. E > 0 is correct.
5. **Section 5.** a−1 > 0 and P > 0 are the only positivity facts needed. Q may be negative and is never divided by. v > 0. Q2 has rank one with kernel (−27, 1), and c9 agrees with (D.4). The five-square identity was tested at 50 or more digits at three parameter points.
6. **Section 7.** Correct. There is no pole in (0,1), and the limits at 0 and 1 are right.
7. **Section 8.** (a), (b), (c) correct; (D.1) is transcribed correctly and the inequality is strict. (d) correct for all k ≤ k′, including 5x−4 ≤ 0: exact rational PSD test at 40 random points with k from 0.01 to 1. (e) see F3; the V given there passes an exact PSD test at 36 points. (f) correct: κ is irrational, S4 confirmed with separately rebuilt coefficients and sympy factorisation mod 17 and 19, and the field-degree argument is valid. It excludes only formulas built from field operations and square roots; cube-root formulas exist, as stated.
8. **Independent optimisation** (`programs/full_sdp.py`, own barrier solver, all 44 coefficients of V, no symmetry or block form). 14 points in the regime, k from 1.01 to 6, σ from 0.05 to 50, R/R′ from 1.01 to 300. Primal, dual, closed form, parametric form and direct minimisation of (D.6) agree to 1e-9. Also 6 points for k ≤ k′ against (49), and 7 points for R ≤ R′; all agree. At k=2, R=147: 3.097778294, and (D.1) gives 3.232598.
9. **Author's scripts** rerun in a scratch copy: all pass (201 certificates, 375 corruptions rejected).

## What Lean proves

`lean/check.sh` rerun in a scratch copy: compiles on Lean 4.33.1 in 13 s; all three theorems use only propext, Classical.choice, Quot.sound; no sorry, native_decide or added axioms.

- `main`: starts from the paper's full ODEs, Φ, an arbitrary quadratic V and `fderiv`, not from reduced blocks. For k > k′ (as the defining inequality), R > R′, σ > 0: the quartic has a root in (0,1), and at any such root `value` is the least element of the SOS bounds, of the nonnegativity bounds, and of the (D.6) values with c5 ≥ 0, c8 > 0.
- `regime_iff`: the inequality is 30x³+144x²+90x−267 > 0.
- `third_regime`: for every k > 0, R > (L1+L2)/2, no quadratic V beats (49). Lower bound only.

Not in Lean: uniqueness of the root, the parametric form, 8(a)–(c), attainment of (49), 8(e), 8(f), and the step from U to time averages. RESULT.md and faithfulness.md say this correctly, except that 8(e) is not mentioned.

## Title and summary

The title says "best quadratic … bound", which is accurate. The summary is honest after F4.

## Not checked

The journal version's numbering and text; Souza and Doering (2015) and Olson's dissertation directly; the prior-work search beyond the paper itself and arXiv 2203.02067.
