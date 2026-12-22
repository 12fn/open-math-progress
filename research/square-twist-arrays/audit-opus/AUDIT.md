SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

The main theorem is right: for the array drawn in Hull's Fig. 2, every locally valid assignment folds, and the count is 2^(2mn+m+n). The threshold 3, the two-twist failure, the 32 of 128 count, the triangle/hexagon theorem and the mixed theorem all survived. One line of the summary is false as written (constant handedness, Fix 1). The others are wording fixes.

## 1. Source (arXiv:1601.02727v1, pp. 3-4, p. 4 rendered at 250 dpi)

- Conjecture, exact text, directly after Theorem 3.5 on p. 4: "We conjecture that all of these MV-assignments of S(m, n) are globally flat-foldable as well, but Theorem 3.5 should be viewed as an upper bound for global flat-foldability."
- Fig. 2 matches §1 of proof.md. Pixel measurements: radius 66, horizontal pitch 263, vertical pitch 264, margin 132, so pitch 4 and margin 2 in radius units. The upper-left east tip sends rays east and up. Neighbours are mirror images, the links are trapezoids with straight paired creases, and both lines of each outer pleat reach the border.
- Hull's "local" is flat-foldable at every interior vertex. My search gives 4 of 16 words at one vertex and 16 of 4096 raw MV words for one twist. Hull counts (4mn-2(m+n))/2+2(m+n) = 2mn+m+n components, boundary pleats included. This agrees with the folder.
- Spacing: Hull says only "a grid", "making the pleats of the twists line up and taking mirror-images of the square twist as needed", and gives the 45 and 135 degree angles. No length is given. The natural reading is the drawing, and there the conjecture is **true**. The reading "every spacing" is an extension by this folder and is false below 3. It is not an error by Hull (Fix 2).
- Reading with equal-handed twists: not Hull's Fig. 2. The folder treats it separately.

## 2. Own programs (all in this directory, exact rationals)

`core.py` traces faces from raw crease segments, reflects along the face graph, checks closure, and cuts the image into vertical slabs. This is a different decomposition from the author's. Each region gets a total order. Each edge segment gets the taco-taco, taco-tortilla and through tests. The SAT solver uses the same geometry and none of the construction. Negative control: flipping any one of the 160 comparisons in a 2x2 solution at pitch 3 is rejected.

- **Construction of §§3-4** (`t2.py`): 39 sheets from 1x1 to 4x4, at pitch 4, exactly 3, in between, mixed unequal pitches, margins down to 9/8, and k = 1, 10/9, 3/2, 2, 3 (thresholds k+2). All words for up to 12 pleats, 100 to 300 random words above that. No violation. Small margins were tested by restriction from a larger sheet, as the proof does.
- **SAT without the construction**: 128/128 at 1x2, 4096/4096 at 2x2 (pitches 4, 3, 13/4, and 3 by 4), 60/60 random words on each larger sheet.
- **Below threshold** (`t3.py`): 32 of 128 at eight pitches from 201/100 to 299/100, all 128 words decided, and exactly the rule of Proposition 5. The region and edge structure is the same at seven of these pitches, which agrees with the one-sample argument. At pitch 3 the count is 128. The count depends on the top and bottom margins (48 with top margin 5/4 at pitch 5/2), so "margins 2" must stay in the statement.
- **Coincident creases**: at pitch 3 there are up to 54 same-side pairs in a 4x4 sheet, all nested or separate.
- **One twist never fails for k>=1**: confirmed. For k = 9/10 with margins 3, only 4 of 16 fold.
- **§6** (`t5.py`, `t6.py`): the order rule of §6.3 holds for (4,4), (3,6), (6,3), at the limit angle and below it, side ratios from 1/3 to 30, seven layers attained. (`t4.py` prints "CONSTRUCTION FAILS" for n=3. That is my test applying the rule on a cut patch with missing hexagons, which the paper does not do. `t5.py` restricts from a larger patch, as §6.3 says, and passes; SAT passes in both.) Just above 30 degrees (30.85) with sides 1 and 4, 18 of 32 words fold on a two-triangle patch. For k = 99/100 and side 3, 4 of 16 fold. Both sharpness claims hold.
- **Mixtures** (`t4.py`, `t12.py`): 94 grids up to 5x5 and 4x6 with random handedness, including displacement exactly k+2. The rule of mixed.md passed on every word tried, up to nine layers.
- The author's `check.py` and `findstrip.py`, rerun in a scratch copy, reproduce `checks.txt` and `strip.txt` exactly.

## 3. Proof by hand

- §2: folding maps, sector orders and the pleat rule are correct. §3: the face list is correct, and the criterion covers through layers by one comparison per convex overlap.
- §4: the five interface cases are complete. Contact (gap 1) gives nested or separate consecutive pairs.
- §5: the six-order argument is correct for every gap 0<L<1 and every admissible margin. The exponential bounds are correct and far from best ([the disjoint-pair bound](../short-pitches.md)).
- §6.2: the step "the triangle lies in X by convexity" uses that both sides of X at the corner have the **same** length. The theorem therefore covers two free lengths, one for each kind of regular polygon. It does not cover unequal gaps or long outer arms. Theorem 3 is stated correctly. The summary is not.
- §7: the necessity argument and the concurrency argument are correct.

There are no Lean files and none are claimed.

## 4. Required fixes

**Fix 1 (false as written).** Two same-handed diamonds (k=1) at (0,0) and (3/2,-1), so parallelogram length 1/2, with outer rectangles of side 3: only 16 of 128 local words fold (`t10.py`). Reason: the rectangle B between the two upward pleats is narrower than 1, so each of those pleats passes through the other's crease with B, exactly as in §5. With arms as short as 1/2 all 128 fold. So the claim needs equal lengths and a boundary cut from the periodic pattern. Even at length 1, unequal gaps fail (2x2 twists, one column gap 1, other rectangle sides 3: 3584 of 4096).

RESULT.md, replace the row "Square twists all of one handedness" by:
> | Square twists all of one handedness, all pleats of one common length ℓ | For θ≤45° every ℓ>0 works for the periodic pattern and for every patch cut from it. The usual stepped m by n patch has the same count. Unequal gaps, or outer arms longer than the periodic pattern provides, are not covered and can fail | [§6](../proof.md) |

proof.md §6.1, replace "with **no** lower bound on ℓ beyond positivity." by:
> with **no** lower bound on ℓ beyond positivity, provided all the rectangles are squares of the same side ℓ and the sheet is part of this periodic pattern. This fails for unequal gaps or long outer arms. For example two same-handed diamonds with ℓ=1/2 and outer rectangles of side 3 have locally valid words that do not fold, by the three-layer argument of §5.

proof.md §6.3, replace "The same extension argument applies to ordinary truncations retaining the twists" by:
> The same extension argument applies to ordinary truncations of this periodic pattern retaining the twists

CONJECTURES.md, replace "There is no additional lower bound on parallelogram length at θ≤45° for square twists." by:
> For the periodic pattern with one common parallelogram length there is no additional lower bound on that length at θ≤45° for square twists. Unequal gaps and longer outer arms are not covered and can fail.

**Fix 2 (fairness to Hull).** RESULT.md, replace "The unconstrained-spacing version of the conjecture is therefore false." by:
> Hull's text gives no spacing and the figure has pitch 4, where the conjecture is true. The failures below pitch 3 concern arrays more tightly spaced than any Hull draws. They limit how far the statement extends and are not an error in Hull's paper.

**Fix 3 (quotation).** RESULT.md, insert after the title:
> Hull (p. 4, after Theorem 3.5) writes: "We conjecture that all of these MV-assignments of S(m, n) are globally flat-foldable as well, but Theorem 3.5 should be viewed as an upper bound for global flat-foldability."

**Fix 4 (scope).** RESULT.md, triangular/hexagonal row, replace "at arbitrary positive side lengths" by:
> for any two positive side lengths, one common to all triangles and one common to all hexagons

**Recommended.** Replace the exponential-loss row by the disjoint-pair bound in [the extension](../short-pitches.md), once that is reviewed.

## 5. Not checked

- No new literature search. I confirmed that Greenberg et al. (2011) state the 16 single-twist assignments and that Hull, Michelen and Yap §3.1 treats only local assignments of twist tessellations.
- Tests above 12 pleats are random samples. The statement for all m and n rests on the proof.
- mixed.md was read and tested. Its planar tiling step was tested on finite grids only.
- The conjectural refinement for k>1 was spot-checked at k=3/2 and 2 only.
