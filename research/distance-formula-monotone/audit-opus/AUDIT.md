SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

The mathematics holds. The story around it is incomplete: the paper's Fig. 1, Table I and §4 tolerances were almost certainly computed with a **third** coefficient set, printed in the authors' withdrawn first preprint, and the folder missed it. The "minimal repair" also needs its class stated, because a one-coefficient change works and is essentially the authors' own 2010 formula.

Referee: Claude Opus. Own programs only (`check_opus.py`, sympy and mpmath). The author's `make check` was rerun in a scratch copy and passes (verifier, nine mutations, Lean rebuild, seven standard axiom reports).

## 1. What the paper says (arXiv:1111.6396v1, the only version)

- **Error, Eq. (2.12), p. 3:** "ΔE = |dL^appr − dL^num| / dL^num × 100 (per cent)". It is absolute.
- **Monotonicity, p. 3:** "Since our method is based on the Taylor expansion and the Padé approximant with respect to x = a^3(1 − Ωm)/Ωm, it is evident that the error in our method decreases monotonically with increasing redshift z (or increasing Ωm), i.e., with decreasing x."
  - No range is given, and no formula is singled out. The reason offered (Padé) points to the exact fractions. "Our formula" in Table I is Eq. (1.1), whose Φ is the printed Eq. (1.2). Both readings are fair, and RESULT treats both.
  - The printed reversal lies inside the paper's own plotted range (Ωm = 0.3, 0.03 ≤ z ≤ 100). It survives a signed reading: the signed error is −0.02925% at z = 3 and −0.02129% at z = 10.
- **Lens tolerance, p. 5:** "where Φ(x) is defined in Eq. (1.2). The relative error of our formula Eq. (4.2) for Ωm = 0.3 is less than 0.02 per cent in the range 0 ≤ z1 < 1 for z2 = 1, and less than 0.01 per cent in the range 0 ≤ z1 < 3 for z2 = 3."
  - This is a bound over the whole range, not a typical value. It names the printed formula and Ωm = 0.3. RESULT's comparison is like for like.
  - The printed formula exceeds both limits at every lens redshift on a 400-point grid. The exact fractions exceed them only for about the lowest 5% (z2 = 1) and 2% (z2 = 3) of lens redshifts.
  - Two-decimal rounding does not rescue either version (0.074 and 0.051; 0.033 and 0.017).
- **Versions:** v2 and later return 404. The journal PDF returned 403, so I did not see it. Wei, Yan and Zhou, Eq. (9), quote the same decimals and cite the journal article, which is second-hand evidence that the digits agree.

## 2. Missed source: arXiv:1012.2670v1 (13 Dec 2010, withdrawn, still downloadable)

Its Eq. (2) prints (2 + 2.641x + 0.8830x² + 0.05313x³)/(1 + 1.392x + 0.5121x² + 0.03944x³). Halving gives 1.3205. Version 2 (29 Jan 2011) and 1111.6396 print 1.320. Call the 2010 set A.

I decoded the 69 plotted vertices of "This paper" from `fig1.eps` in the arXiv source. The other curve in the same figure reproduces the true Wickramasinghe–Ukwatta error to about 0.0001–0.0002, so the authors' integration is good to that level.

| Coefficients | Largest gap from the Fig. 1 curve (percentage points) | Table I entries reproduced, of 15 at Ωm < 1 |
|---|---:|---:|
| **A, 2010 preprint** | **0.00018** (about 2 plot units) | **14** |
| Exact fractions | 0.0123 | 9 |
| Printed Eq. (1.2) | 0.0342 | 2 |

- The one entry A misses is Ωm = 0.2, z = 1000 (0.053 against a printed 0.06).
- A's largest lens errors are 0.02145% (z2 = 1) and 0.00877% (z2 = 3). These match §4 to the digits quoted. Strictly, 0.02 is exceeded only for z1 below about 0.005.
- So §4 was about right for what the authors computed. Rounding 1.3205 to 1.320 broke it in print.
- A is not globally monotone either. At Ωm = 0.4 its absolute error passes through zero and rises again to about 0.007% at z = 1. Table I shows that only as "< 0.01%".

This is inference from a very close numerical match, not a statement by the authors.

## 3. Proof, step by step

- **§2, both endpoints moving.** Correct. With t = k^(1/6)√a the weight does not depend on Ωm. U_A = w(A)(U − r(A))/W and U_B = w(B)(r(B) − U)/W. Raising Ωm lowers both endpoints; lowering A first and then B keeps A < B throughout. Nothing uses z1 = 0, so z1 > 0 is covered.
- **§3.** I rederived the exact fractions as the [3/3] Padé approximant and recomputed H. The four integers match, and lower coefficients vanish. Sign patterns, turning point and envelope are correct. The short counterexample stays in 1 ≤ x ≤ 1.1, where R increases and is below 1.
- **§4.** The J(B) argument is right. All extrema match mine on a fine grid.
- **§5.** The series recurrence and tail bound are correct.
- **§6, all orders.** Correct: Radau exactness to degree 2n, positive weights, pole signs, and a root count that uses the full degree n.
- **§7.** Correct. I checked the δ′ identity symbolically, and Sturm counts give one positive root of G1 for P, M and D, beyond x = 1.

A one-line reason for the failure: near x = 0, R − 1 ≈ (1/2 − 7(q1 − p1))x. Exact Padé approximants of every order have q1 − p1 = 1/14 = 0.0714286. The printed difference is 0.072, so the slope is −0.004.

## 4. What "minimal" means

- True only in this class: start from Eq. (1.2) and replace coefficients by *correctly rounded* values of the exact ones with more significant digits, counting extra digits. One upgraded coefficient never works, and two extra digits are needed. Among pairs given one extra digit, only {1.320 → 1.3204, 1.392 → 1.3919} works (my numerical check).
- **False as a general statement.** Changing only 1.320 to 1.3205 meets both limits (0.01749%, 0.00791%). With the other five printed values fixed, p1 from about 1.32048 to 1.32053 works, and so does changing only q1 to between about 1.39140 and 1.39149.
- "No uniform number of digits works" holds only for the normalized coefficients. Four significant digits work before halving. RESULT says so; any summary must too.

## 5. Practical scale

- The largest printed lens error, 0.074%, is 0.0016 mag. Supernova distances scatter by about 0.1 mag each.
- The printed error at z = 1, Ωm = 0.3 (0.022%) shifts an inferred Ωm by about 0.0004.
- No published cosmology result is likely to change. The interest is in the correctness of stated tolerances and in code validation.

## 6. Lean

Proved, for dimensionless scaled variables: strict decrease of the error for the exact cubic in z, z1 and Ωm; its local bounds; the coincidence limit; and two printed reversals at Ωm = 10/21 (z from 0.03 to 0.031, and Ωm to 0.477). At Ωm = 1 the error is zero **by definition**.

Not in Lean: the reduction from Eqs. (2.1)/(4.1), that the fractions are Padé coefficients, everything at Ωm = 0.3, both §4 tolerances, the repairs, minimality, §6 and §7. The prose mostly says this. "The lens comparison" could be misread as the tolerance result.

## Required fixes

**F1. RESULT.md, "Verification and limits", last paragraph.** Replace "They do not bound floating-point cancellation, infer which coefficients generated the original figures, compare against competing methods or address the empty beam." with:

> They do not bound floating-point cancellation, compare against competing methods or address the empty beam.

**F2. RESULT.md, new section before "Verification and limits":**

> ## Where the mismatch probably came from
>
> The authors' withdrawn first preprint, [arXiv:1012.2670v1](https://arxiv.org/pdf/1012.2670v1), Eq. (2), prints the numerator as 2 + 2.641x + 0.8830x² + 0.05313x³ with the same denominator. Halving 2.641 gives 1.3205, but the later version prints 1.320. The 2010 coefficients reproduce the plotted curve in Fig. 1 of 1111.6396 to 0.0002 percentage points and 14 of the 15 Table I entries with Ωm < 1. Their largest lens errors are 0.0215% and 0.0088%, in line with the stated 0.02% and 0.01%. So the published tolerances appear to describe that earlier rounding, not Eq. (1.2) as printed. This is inferred from the numerical match. The authors have not confirmed it.

**F3. RESULT.md, "For an implementer targeting exactly these tests, a minimal significant-digit upgrade to Eq. (1.2) changes only the two linear coefficients, giving".** Replace with:

> The simplest repair changes one printed coefficient, 1.320 to 1.3205. That is half of the 2.641 in the authors' 2010 preprint. If instead each changed coefficient must be the exact value correctly rounded to more significant digits, one change is never enough and two extra digits are needed. The following choice achieves that minimum:

**F4. RESULT.md, "Rounding the original $`b_i,c_i`$ … and also passes."** Replace with:

> Rounding the original $`b_i,c_i`$ to four significant digits **before** dividing the $`b_i`$ by two gives exactly the one-coefficient repair 1.3205.

**F5. RESULT.md, opening quotation.** Replace the first sentence with:

> [Adachi and Kasai, §2 next to Fig. 1](https://arxiv.org/pdf/1111.6396#page=3) state: “Since our method is based on the Taylor expansion and the Padé approximant with respect to x = a³(1 − Ωm)/Ωm, it is evident that the error in our method decreases monotonically with increasing redshift z (or increasing Ωm), i.e., with decreasing x.” They give no range and do not say whether this means the exact fractions or the decimals of Eq. (1.2), so both are tested here. The §4 tolerances explicitly refer to Eq. (1.2).

**F6. RESULT.md, add after the lens table:**

> These errors are small in practice. The largest, 0.074%, is 0.0016 magnitudes, far below the scatter of about 0.1 magnitudes in a single supernova distance. The point is that the stated accuracy is not met, not that published cosmology changes.

**F7. RESULT.md, Lean sentence.** Replace "the lens comparison" with "strict decrease of the exact formula's error with lens redshift", and append to the final sentence of that paragraph: "The lens tolerances and the repairs are also outside Lean."

**F8. PRIOR.md, first bullet.** Replace "The [earlier 1012.2670](https://arxiv.org/abs/1012.2670) was withdrawn." with:

> The [earlier 1012.2670](https://arxiv.org/abs/1012.2670) was withdrawn, but its v1 remains available and prints 2.641 before halving, so the 1.3205 repair is essentially the authors' own earlier formula.

Delete PRIOR.md's last sentence, "I did not infer what coefficients the original authors used internally."

## Not checked

- The journal PDF (403) and any publisher erratum.
- Novelty beyond the two papers and the two preprints above.
- Codes that copy Eq. (1.2). I did not survey them.
- Floating-point behaviour. My extrema are high-precision numerics; the certified versions are the author's rational verifier, which I read and reran.
