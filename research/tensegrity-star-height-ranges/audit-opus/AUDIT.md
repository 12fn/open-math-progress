# SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*
>
> *`EXTENSION.md` is now sections 1 and 2 of [additions.md](../additions.md). A second AI session has checked them since. Section 3 there was added later and is not covered by this report. Passages in square brackets shorten the original.*

Referee: Claude (Opus), 22 December 2026. AI review, not a human review.

I could not break either claim. The formulas, the bounds of three and two ranges, and the finite motions at and below H_* all survived my derivation and my own code. The fixes are about scope and wording. None changes a formula. M1 to M3 should be made before this is shown to anyone.

## Findings

### Critical and high

None.

### Medium

**M1. RESULT.md does not say what prestress stability leaves out.** The text says "the star is stable" and "stable set". Prestress stability gives a stable equilibrium only when the prestress is small enough relative to member stiffness. That is weaker than the paper's super stability (stable at any prestress level). A reader could take the height tables as a design rule. The first range for n=64 is a nearly flat star less than 0.0072 radii high, so it is not a practical shape.
Insert after "...every admissible nonrigid infinitesimal motion." in the model paragraph:

> [One paragraph on what "stable" means and what is left out. It is now under "What stable means here" in the [README](../README.md).]

Replace "At either end of the admissible domain the star is stable on an open interval." with

> [One sentence, now after Theorem A in the README.]

**M2. The case g=0 with a centre member needs a warning.** The flexes in proof.md sections 5 and 6 change the distance between the centres. They are not motions of a star whose centres are joined by an unstressed bar. The claim cannot simply be carried over. By my unreviewed calculation in EXTENSION.md, the bar star (4,1) at H_* is rigid with a centre bar, while (6,1) still flexes. RESULT.md is literally correct because its heading says "Without a centre member", but "even making every member a bar" invites the wrong reading.
Replace "Thus even making every member a bar allows a finite flex." with

> [Two sentences, now after Theorem B in the README.]

Replace "They do not classify finite motions in the centre-linked gaps." with

> [One sentence, now under "Limits" in the README.]

**M3. RESULT.md does not report what the paper says, so its relation to the paper is unclear.** The preprint's section 5 says numerical calculations show that its super-stability condition and its conjecture (prestress stable if the height/radius ratio is large enough) also hold with a centre member. It gives no proof and does not claim a single threshold with a centre member. Several ranges do not contradict it. The paper has one offset h for both centres, so unequal offsets are an addition here.
Insert after the model paragraph:

> [One paragraph, now under "What the paper says" in the README.]

### Low

**L1. Internal terms.** [A list of working names that mean nothing to an outside reader, with replacements and a new opening sentence.]

**L2. "Unequal outward-signed offsets" can be read as "unequal outward offsets".** Replace that sentence with

> If the two signed offsets differ, no equilibrium stress of the required signs exists, so no height is prestress stable.

**L3. Coprimality is only implicit in the second half.** Replace "**Local rigidity holds exactly for $`H>H_*`$.**" with

> **For $`\gcd(n,v)=1`$, the star is locally rigid exactly for $`H>H_*`$.** This holds for the cable-strut star and hence also for the bar version. If $`\gcd(n,v)>1`$ it has a finite motion at every height.

**L4. Definition.** In section 1 of proof.md an unstressed cable or strut still restricts the admissible velocities. In the Connelly-Whiteley definition an unstressed cable or strut gives no stiffness. The two differ only at g=0 with a unilateral centre member, and there both give H>H_*. Add to proof.md section 1 after "The ordinary-star sufficiency in the base proof still applies":

> The same argument ignores the centre member entirely, so the answer is the same under the convention that an unstressed cable or strut contributes no stiffness.

**L5. Redundant step in proof.md section 1.** A stress supported only on the centre member is zero, because one member cannot balance at its own end. The dimension count is correct but unnecessary. Replace the four sentences from "A stress supported only at the centre member" to "zero centre energy." with

> A stress supported only at the centre member cannot balance at a centre, so it is zero and cannot give a positive form.

**L6. Source links and figure number.** The PDF link in PRIOR_WORK.md returned 404 for me, and ScienceDirect returned 403. The centre-member figure is Fig. 10 in the open preprint, not Fig. 11. In proof.md replace "(Fig. 11, Eq. 36)" with "(the centre-member figure, Fig. 10 in the [author preprint](https://www3.eng.cam.ac.uk/~sdg/preprint/Star.pdf), and Eq. 36)". Give the preprint link in PRIOR_WORK.md too.

**L7. Solver output.** heights.py prints "Stable on". Print "Prestress stable on" and "No prestress stable heights."

## Checked by hand

- **Equilibrium.** Equal spoke densities, q-p=g/H at both rings, hence equal offsets. 4apq=1+2G, unique twist, H+2g>0. Centre density -ng/(H+2g): compression for g>0, tension for g<0. The stress is unique up to scale.
- **Test used.** Every stressed member has zero first variation on admissible velocities, so the test on the kernel of the length matrix is the right one. It matches the paper's Eq. (36) with rigid motions removed.
- **Reduction.** Gauge, length equations, constant modes, 2x2 blocks, affinity in t and attainment of b.
- **Three ranges.** p6, p5, p0 are positive, so Descartes gives at most four roots. Each excluded component uses at least two, including an isolated height.
- **Two inward ranges.** Both cases a>=1/4 and a<=1/4, including the bound on the K-3 fraction and the limiting signs of the derivative.
- **Occurrence.** The two rational inequalities at K=3/2 and 3, n>=51v, the four-strut classification and g_0.
- **Section 4.** Trace form, signature count, and the formulas for positive-width gaps and isolated heights.
- **Closure.** The new cosine formula, the angle branch, and one equation being necessary and sufficient for closing the single circuit.
- **Below H_*.** Two simple roots with nonzero centre speed, so the implicit function theorem applies.
- **At H_*.** Moments for both parities (n>=5 for odd n; n=3 has H_*=0). The quadratic and cubic terms vanish. The step from q+J0>0 to eta q+J0>0 is valid. The lower bound on the triangle is valid. The vertical speeds are nonconstant with fixed centres to first order, so the motion is not rigid.
- **All critical null directions.** The dimension count (one for even n, two for odd n) and the phase argument.
- **Above H_*.** The compactness argument works for cables and struts, and therefore for bars.

## Computed with my own code

Scripts and outputs are in this folder.

- **full_framework.py.** Twist found by root search, stress and flexes by SVD, no use of the author's formulas. 1500 random centre-linked stars with n<=20: 0 disagreements with the sextic (1135 stable, 365 not). 1376 tests just on either side of every range endpoint: 0 disagreements. The isolated n=4 height has zero least eigenvalue to 1e-15 and positive values on both sides, for both offset signs. The g=0 star switches at H_* with and without the centre bar, in six cases with H_*>0. For five unequal-offset stars a linear program over a grid of twists found no stress of the required signs, symmetric or not. An equal-offset control did find one.
- **root_search.py.** 4 million continuous parameter triples for each offset sign, and all coprime polygons with n<=120 at 400 offsets. Never more than four roots outward or two inward.
- **identities.py.** Exact confirmation of the sextic, its expansion, the inward derivative, the fourth-order certificate and its nine coefficients.
- **flex_full.py.** Finite motions for 12 stars at H/H_* = 1, 0.999, 0.5 and 0.05, two amplitudes each. All member lengths, remeasured from coordinates, hold to about 1e-59 or better, while other distances change by 1e-5 to 3e-2. A Newton solve on the raw Cartesian equations from a perturbed start also converges to a nonrigid shape, for four stars at H_* and two at 0.6 H_*. The fourth-order coefficient matches direct evaluation for all 225 pairs with 4<=n<=40 and positive H_*, and its maximum is positive each time.
- **solver_and_bar.py.** heights.py agrees with my 50-digit roots on 150 random inputs. All six printed brackets are right. The 11 thresholds in the paper's Table 1 lie 0.0002 to 0.01 above H_*, which fits a grid rounded upwards.
- **gap_test_and_bar_motion.py.** The section 4 formulas are right on 44 polynomials with prescribed roots and multiplicities.

The author's verify.sh passes. I ran it only after forming my own view of proof.md.

## Not checked

- The journal version of the paper. I read the open preprint of 10 September 2008 only.
- Novelty. I did no literature search.
- The solver's correctness proof line by line, and high-degree cyclotomic inputs beyond n=24.
- Finite motions of centre-linked stars with g not zero.
- Member collisions, elastic behaviour and any real structure.
