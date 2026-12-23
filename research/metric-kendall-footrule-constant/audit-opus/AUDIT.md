SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

Referee: independent audit, 22 December 2026 (local time). The mathematics holds. All fixes are to wording: stale constants, and statements that could be read as claiming more than is proved.

## Reading under which the claims hold

* K is the total cost of inverted pairs. R is the sum over items of |outgoing - incoming| inversion cost. This is F'* of equations (8), (9) in Kumar and Vassilvitskii, **before** their symmetrisation.
* If the item data are carried along when the permutation is inverted, F* = R. Then K* <= 2.53 F*, which improves the right side of Theorem 17 (constant 3).
* If the item data stay fixed, F = (R(s)+R(s^-1))/2. Then the constant for K/F is twice the one-direction constant, so it lies between 3 and 5.06, and no reverse bound exists. The 2.53 does **not** improve Theorem 17 under this reading.
* Definitions (8)-(12) and Theorem 17, "(1/3)F* <= K* <= 3F*", match the open copy (PDF page 6).

## Checked

**1. General bound, 253/100.** Checked by hand line by line; no gap.
* Weights are nonnegative and normalised, and each internal edge is counted once per side.
* Only the two short-side inequalities on chains are used, with the third vertex above on the L side and below on the U side.
* The first averaging, (5), (6), (7), (8), the two new counts, (6') with its Cauchy-Schwarz and bathtub steps, the case a = b = 0, and the final step from load <= 253/50 to K <= (253/100)R all hold.
* [steps.py](programs/steps.py): exact test of these steps on 1,200 random posets, about 66,000 crossing edges; no failure, largest load 4.915.

**2. Six-variable inequality.** The domain is right, including the edges b = 0, 1/X = 0, Y or W empty, and q, r > 8.
* The author's checker decides only in exact rationals, requires a complete tree and covers all of [0,1]^4 x [0,8]^2. The floating-point program only proposes splits.
* I reran it in a scratch copy: eight slabs PASSED, 330,765,916 boxes, equal to the claim.
* [interval_check.cpp](../checks/interval_check.cpp) is my own proof in four variables with outward-rounded interval arithmetic: COVERED at 253/50 with 1,237,221 boxes. It shares no code with theirs.

**3. Lean.** All files of the default check.sh compiled from the author's unmodified sources (only the memory cap and the CPU list were changed). Axioms: propext, Classical.choice, Quot.sound. No sorry, no native_decide.
* `metricThirteenFifths`: for a finite linearly ordered X, a permutation s, and d nonnegative, symmetric and satisfying the triangle inequality, Kendall <= (13/5) Footrule. Footrule is the unsymmetrised prefix difference, equation (9). Zero distances are allowed.
* `Model.thirteenFifths` is the version for strict partial orders with the two short-side inequalities.
* `weightedUltraBound` is 3/2 for pseudoultrametrics with nonnegative item weights.
* Not in Lean: 253/100; item weights for 13/5; the line, resistance, class, ratio-two and star results.

**4. Special classes, all checked by hand.** Ultrametrics (both proofs), inverse sign criterion, line metrics with masses, resistance metrics with tau_i >= 0, zero/unit classes, ratio at most two, balanced ordinal sums, and the reductions through W1, monotone paths and heights. All hold.

**5. Star inequality.** The matching, facts 1-3, both gap cases and the sharp example (3n-2)/(2n) hold. [starpot.py](programs/starpot.py) confirmed the inequality (S) at every gap for all orders with n <= 7 and 3,000 larger ones, with my own matching code.

**6. Lower bound.** 3/2 is **approached, not attained**, by the exhibited families: K/R = ((3m+1)q+2m)/(2(m+1)q+4m), or (3m+1)/(2(m+1)) for a cut pseudometric. So 3/2 is the least constant in those classes. Whether equality can occur is not addressed by the note.

**7. Small cases.** [smalllp.py](programs/smalllp.py) finds by linear programming the worst K/R over **all** metrics for each permutation (floating point): 1 for n = 3, 4, 5 and 7/6 for n = 6 and 7. Relaxing to the two short-side inequalities gave the same values. 1,500 random posets with up to 13 elements gave at most 1.228. [classes.py](programs/classes.py) and [seeded.py](programs/seeded.py) ran exact tests of the special classes, started both at random and at the sharp families: nothing exceeded 3/2, and the largest ratio found by search was 1.389.

## Which classes are routine

* **Ratio at most two: routine.** It follows from the weighted Diaconis-Graham inequality plus one cut at the items of positive divergence. It does not use the triangle inequality.
* **Zero/unit classes and single cuts: contained in the ultrametric theorem**, since these are pseudoultrametrics. Only the finer bound K <= R + R0/2 is extra.
* **Line metrics:** the path-network case of the resistance proposition.
* **Ultrametric, line and star results do not follow by summing Diaconis-Graham over layers.** K adds over layers but R is only subadditive, so summing bounds K by a larger quantity than R. That argument works only when the signed contributions at each item agree in sign.

## Required fixes

**F1. proof.md, end of "Coupling the two sides of the cut".** Replace "A stronger version is verified in Lean at the end of this note." with:

> Stronger bounds are proved below: 253/100 in "A better count" (written proof with an exact computation) and 13/5 in Lean (`InversionBound.metricThirteenFifths` in Weighted2.lean).

**F2. proof.md, "Reverse comparison and weights".** Replace "Writing C₀=2+√2/2 for the estimate proved in the last section, we obtain" with:

> Writing C₀=253/100 for the estimate proved in "A better count", we obtain

In the same section replace "Thus it lies between 3 and 2C₀." with:

> Thus it lies between 3 and 2C₀=5.06, so under this convention the estimate does not improve the constant 3 of Theorem 17.

**F3. proof.md, "Consequences for metric subclasses and aggregation".** Replace "with constant C₀=2+√2/2 from the last section" with:

> with constant C₀=253/100 from "A better count"

**F4. proof.md, "A bounded ratio of comparable distances", last paragraph.** C₀ is reused there for a cost. Replace "Its outgoing cost C₀ is R₀/2" with "Its outgoing cost Γ is R₀/2", and the three later "C₀" in that paragraph with "Γ".

**F5. RESULT.md, "General result".** Replace "This includes arbitrary nonnegative item weights by replication." with:

> Arbitrary nonnegative item weights follow by a written replication argument; the Lean theorem for 13/5 has no weights. Here R is the one-direction footrule F′* of equation (9). The bound improves the constant 3 in Theorem 17 when the item data are transported with the inverse permutation, and not when they are held fixed.

**F6. RESULT.md, "Sharp ultrametric theorem".** After "is exactly 3/2, including nonnegative item masses." add:

> The value is approached, not attained, by the exhibited family.

**F7. RESULT.md, "New sharp class".** After "The proof uses no code." add:

> These costs are pseudoultrametrics, so the 3/2 bound is also a case of the ultrametric theorem below. The finer bound K ≤ R+R₀/2 is what this argument adds.

**F8. RESULT.md, "Sharp upper bound in special classes".** Add at the end:

> The ratio-two case is a routine consequence of the weighted Diaconis–Graham inequality.

**F9. base/RESULT.md and base/proof.md (outside this review).** The quotation "On the other hand we conjecture that K* ≤ F*" does not match the open copy, which reads "We conjecture that K∗ ≤ F∗, but proving that remains an open problem." Use that wording, or confirm the other against the proceedings version.

## Not checked

* Novelty. PRIOR_WORK.md is itself partial. Make no novelty claim before a full search.
* The proceedings version of the paper; only the open copy was read.
* The older Lean files for 8/3 (Weighted.lean, Scalar.lean, Cert), the 529/200 computation, and the author's heuristic searches in CONJECTURES.md and in a working file.
* The project's earlier work in base/, except the definitions, the lower-bound family and the statements used here.
* The linear programs and `grid.py` (a working file, test of the W1, path and height reductions) are floating-point sanity checks, not proofs.

A slightly better constant, 252/100, is in [constant-252.md](../constant-252.md), not refereed again.
