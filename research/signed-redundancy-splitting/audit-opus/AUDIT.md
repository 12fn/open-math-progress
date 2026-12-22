SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

The counterexample, the unique fit, Theorems 1, 3 and 4, and Proposition 2 are correct. The fixes concern scope and credit: the misinformation half is already refuted by the paper's own Table 7, and the positive half depends on which of the paper's two reference distributions is used.

## What the paper says (arXiv v3 and journal copy fetched)

- The quotation is exact: arXiv p. 41, Glasgow journal copy p. 33. The preceding sentences define the split: redundant pointwise information "separately from redundant pointwise misinformation (rows 1 and 3 of Table 3)", with one lattice "for the pointwise information (positive terms)" and one "for the pointwise misinformation (negative terms)". Retaining the common-change terms by sign is therefore the right reading.
- Table 3 requires all four signs (both sources, joint, co-information) to agree. Definition 4.1, eq. (30), uses the same test. Table 7's 0.4 + 0.37 bits confirms weighting by the full triple probability.
- In eq. (30) the fitted law enters both the weight and the local co-information. Eq. (31) (Definition 4.2) fixes both source-target marginals and the source-source marginal. The author's Iccs.m does the same.
- No normalisation by retained mass, and no clipping at zero, is part of the definition (footnote 11 withdraws an earlier thresholding).

## Other readings

| Reading | Outcome |
|---|---|
| Fit of Definition 4.2, or local values from the original law | Same numbers, since the fit equals the law. Positive fails. |
| Dropping the joint-sign or co-information-sign test | Same retained cells here. Same result. |
| Negative lattice in magnitudes | Fails on {A}{B} to {B}: 0.03372 > 0.00718. |
| Negative lattice in signed values, increasing | The edge to {B} does NOT fail (-0.03372 < -0.00718). The edge to {A} does: -0.17963 < -0.03372. |
| Averages conditional on retained cells | Still fails for both signs: 0.08489 > 0.01450 and 0.13487 > 0.01435. |
| Fit of Definition 4.3, eq. (32) (source-target marginals only) | This law gives no violation (0.00143 < 0.00725; negative overlap 0). The positive two-source comparison is in fact always true there. The misinformation half still fails. See [the extension](../alternative-fit.md). |
| Overlap replaced by the minimum of the positive parts, or specificity/ambiguity | A different measure, not this conjecture. Minimum of parts is trivially monotone. |

## The paper's own example

Table 7 gives misinformation magnitudes 0 at {1}{2}, (log2 3)/10 = 0.158 at {2}, and 0 at {12}. The paper itself prints the -0.16 term and calls it unique misinformation. This sequence goes up and then down, so the misinformation half fails in BOTH order directions, hence under either sign convention, with no new example. Table 7's positive values (0.768, 0.768, 1, 1) are monotone. The new content is the positive half, plus a misinformation failure on a lower edge.

## Proof check

- Fit: parity products are 24 and 24. The feasible set is a segment P + t*parity; a separate one-dimensional optimisation gives t = 0 and iterative fitting returns P to 3e-17. The divergence argument, including competitors with zeros, is correct.
- All eight table rows and both excess powers recomputed.
- Proposition 2: correct. In about 4,000 random binary laws, 200 had a violation (113 both signs) and none contradicted it.
- Theorem 3: correct. At most one of the two source tests can be tied because dc = dx + dy - dj > 0. The tilted law is its own fit, P + q_t - q has its marginals, and the marginal odds factor lies strictly between 1 and exp(dt). Lower semicontinuity rules out cancellation.
- Theorem 4: both cases correct, including the averaging steps that force a cell with the marginal strictly on the required side. The path for the stated three-bit family (epsilon = 0.3) gives overlaps near 0.0316 and 0.0340 while both denominators fall to 1.8e-5 at t = 1e-4. Random tests with S binary and A, B ternary (60/60), and B binary with |S| = 3 or 4 (100/100), agree.
- Eq. (42) is violated at 010 and 101, as claimed. The paper does conjecture it for this fit.

## Lean

Both files compile in a scratch copy with the three standard axioms. They prove the strict unique optimum of this law, both strict comparisons (magnitudes) against source B, the local failure of (42), and persistence for every maximiser at nearby laws. They do not define a lattice, treat {A} or {AB}, or cover Table 7, Proposition 2, Theorem 3 or Theorem 4. RESULT.md and faithfulness.md say so, except that neither names the omitted {A} and {AB} nodes. No overclaim.

## Required fixes

1. RESULT.md, replace "**Verdict — disproved for both signs, on the same edge.**" with:
   "**Verdict — false for both signs.** The misinformation half is already refuted by the paper's own Table 7, where the magnitudes along {1}{2}, {2}, {12} are 0, 0.158, 0. The new result is failure of the positive half. One law also makes both magnitudes fail on the same lower edge."

2. RESULT.md, Prior work, replace "Ince's Table 7 already implies a failure on the upper misinformation edge under this reading. Its positive lower comparison is an equality." with:
   "Ince's Table 7 already refutes the misinformation half in either order direction, because the magnitude rises from 0 to 0.158 bits and returns to 0. Ince prints that term but does not draw this conclusion. Table 7's positive values are monotone, with equality on the lower edge, so it does not settle the positive half."

3. RESULT.md, after the paragraph beginning "Both exceed one.", add:
   "The misinformation comparison uses magnitudes. If that lattice is instead ordered by its signed negative values, the edge to B is not violated, but the edge to A is: its value -0.17963 is below the common value -0.03372."

4. RESULT.md, Trust and scope, add:
   "The positive result uses the paper's main reference distribution, Definition 4.2 and equation (31), which it uses for all its examples. The paper also offers an alternative, Definition 4.3 and equation (32), that omits the source-source constraint. This law is not a counterexample for that alternative."

5. proof.md, end of Theorem 1, replace "The positive inequality alone refutes the quoted conjunction independently of any convention for the other lattice." with:
   "With the fit (31), the positive inequality alone refutes the quoted conjunction independently of any convention for the other lattice. We make no claim here for the alternative fit (32)."

## Not checked

The [citation search](../PRIOR_WORK.md) was not repeated. I read the relevant passages of Rauh et al. (p. 6 states discontinuity without a proof of its own), Finn and Lizier, and Liardi et al. (87)-(90); they are cited correctly, and none settles the split. Search beyond these is the author's.
