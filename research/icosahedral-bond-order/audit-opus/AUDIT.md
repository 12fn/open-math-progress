SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*
>
> *Fixes 1 and 2 were combined with a separate check of prior work, which had read the 2022 paper 10.1063/5.0079985, so the wording on the page goes further than the text below. The content of `EXTENSION.md` is now at the end of [CONJECTURES.md](../CONJECTURES.md). The author's programs are in [checks](../checks).*

Referee: Claude (Opus), 23 December 2026 UTC. The mathematics holds: I found no error in any theorem or lemma. The required fixes concern how sources are described (1 to 3) and one missing sentence in the use of a cited theorem (4).

## Required fixes

**Fix 1. The sources cited for Shinohara's theorem are a thesis and a preprint, not a journal paper.** The draft calls it a published theorem from an "earlier paper". Reference [14] of arXiv:1309.2047 is Shinohara's PhD thesis (Kyushu University). arXiv:1309.2047 is itself listed as a preprint by Szöllősi and Östergård (arXiv:1804.06040, their [37]). It proves the stronger Theorem 1.2 (uniqueness among all 12-point three-distance sets in R^3) with computer calculations. The content is quoted correctly: points on S^2, exactly three distances.

- RESULT.md, table row "3, k = 13", replace the first sentence by:
  > Written proof that relies on a theorem of Shinohara: the icosahedron is the only 12-point set on the sphere with exactly three distances (arXiv:1309.2047, Theorem 1.1(ii), quoted there from Shinohara's PhD thesis; it also follows from Theorem 1.2 of that preprint, whose proof uses computer calculations). The computer classification of Szöllősi and Östergård (arXiv:1804.06040, Theorem 3.4 and the discussion after it) is consistent with it.
- proof.md, Section 0, replace "relies on a published theorem of Shinohara" by
  > relies on a theorem of Shinohara (from a PhD thesis and an arXiv preprint)
- proof.md, Section 8, replace "This uses a published theorem of Shinohara:" by "This uses a theorem of Shinohara:" and replace "proved in the author's earlier paper cited there as [14])" by
  > quoted there from the author's PhD thesis, reference [14]; it also follows from Theorem 1.2 of the same preprint, whose proof uses computer calculations)

**Fix 2. "Earlier work" describes a different quantity.** arXiv:2207.12171 and arXiv:2403.13719 tabulate the extracopularity *coefficient* log2((k²−k)/(2m)), with icosahedral value log2 22 = 4.459. They do not tabulate the *parameter* E of equation (15), value 4.696. RESULT.md, "Earlier work", replace the first two sentences (from "The same group" to "not proofs.") by:
> The same group reported earlier that the icosahedron has the largest extracopularity coefficient log2((k²−k)/(2m)) among commonly encountered geometries: arXiv:2207.12171 (Eur. Phys. J. B 2023, 10.1140/epjb/s10051-023-00528-9), referring to their original work, and arXiv:2403.13719 (10.1039/d4mh00332b, 22 tabulated geometries). That is the simpler quantity of Proposition 12, not the parameter E. For E itself, Tables I and II of arXiv:2602.10779 list 20 geometries with the icosahedron largest. These are observations, not proofs.

I did not open 10.1063/5.0079985, so the replacement drops it. Restore it only after reading it.

**Fix 3. Location of the conjecture.** The quoted sentence is on page 15 (Section IV.B.1, "Zero temperature"). Proposition 12 is on page 12. RESULT.md, replace "After Proposition 12, which concerns a simpler lower-bound coefficient, they write:" by
> Proposition 12 (page 12) proves the analogous statement for a simpler lower-bound coefficient. On page 15 (Section IV.B.1) they write:

**Fix 4. Theorem 4, antipodal points in Rudnev and Selig.** Their lines have Plücker vector (p+q : p−q), so the pairs (p,q) and (−p,−q) give the *same* line. Their proof of Theorem 2 does not mention this. It only costs a constant. proof.md, Section 7, after "who credit the observation to T. Tao." add:
> If X contains antipodal points, the pairs (p, q) and (−p, −q) give the same line there. Every line then arises from at most two pairs, so the bound changes by at most a constant factor.

## Optional

- RESULT.md, "Honest gaps", add: "Equal length is needed. If bonds of different lengths may point in the same direction, 12 parallel bonds make only the angle 0 and E = log2 66 > 4.6958."
- CONJECTURES.md, A: "Counting gives n_1 ≤ 39" can be improved to 38 (see EXTENSION.md).

## 1. The statement (compared with the PDF)

- Equation (15), page 7: n is the number of unordered pairs and n_i the number of pairs at the i-th distinct angle, with angle = arccos(b·b'/(|b||b'|)) (Example 8). This is the draft's object. Classes are exact in (15); the smoothed version is (22), which the draft excludes openly.
- A bond set is a set of vectors, so equal-length bonds in one direction are the same bond, and angle 0 cannot occur. Opposite bonds make 180° and count as one ordinary class (the paper's 30, 30, 6 includes it).
- Definition 9 (page 10) requires k > 2 and equal length. "Those same conditions" points to the preceding sentence of the paper: "for spherical bond sets in D = 3 with k ≤ 12". The draft's quotations are exact.
- Other readings. (a) With a minimum angle (true contact geometries) the class is smaller and still contains the icosahedron, so the result holds. (b) k = 12 exactly: holds. (c) Without equal length: false (12 parallel bonds). (d) The smoothed estimate (22): not covered. The paper claims a maximum and says nothing about uniqueness, so uniqueness is additional.

## 2. Lemmas 1 to 4

All steps checked by hand.
- Lemma 2: all table entries recomputed. The argument for 31 edges is right: the edge sum of δ is 2 mod 3 and at most 2, so the degrees are 5 (ten times) and 6 (twice), and a degree-6 point would need neighbour degrees summing to at most 28 but at least 30. My enumeration of all degree sequences for (12, 31) also leaves none.
- Lemma 3: the four cost inequalities hold (algebra, and d < 60 by program). −s is never in X because s is a single, and −s ≠ t. The change in the count is d(s) − d(t) − [s ⊥ t]. Four singles always include a non-orthogonal pair, so only the step from 2 or 3 singles to 0 or 1 can lose, and only 1. The counts for odd k are right.
- Trying to beat the caps: my own search (closure pools of circle intersections, swap search, 8 seeds of 330 s) reached for k = 5 to 12:
  right angles 8, 12, 14, 17, 20, 24, 26, 29 (caps 8, 12, 14, 17, 21, 25, 27, 29); oblique 30 at k = 12. No cap was exceeded.
  A first version of the program reported larger values. They came from near-duplicate points (a rounding fault of mine) and vanished when it was fixed.
- Lemma 4: majorisation and the equality case are correct.

## 3. Lemmas 5 and 6

- Lemma 5 uses only 0 < δ < 180°, so δ ≥ 90° causes no trouble. Arcs with a shared endpoint lie on different great circles or in opposite directions and cannot meet again within length δ < 180°. In the crossing case all triangle inequalities are equalities below 180°, so geodesics are unique and the contradiction stands.
- 3k − 6 holds for disconnected simple planar graphs. With equality every face is a triangle and the graph is connected, as used. Gaps: A > 60°, a gap of 360° − A is impossible, so A = 72° and cos δ = 1/√5.
- Lemma 6: X and −X are disjoint for M < 180°. Each pair gives two different edges of a simple bipartite plane graph on 2k vertices, so at most 2k − 2 pairs. M = 180° is treated separately.
- Theorem 1 follows. The numbers 4.392, 4.644, 4.6684 and equality only for (30, 30, 6) are confirmed.

## 4. Lemmas 7 to 9 and Theorem 2

- Lemma 7: my own program (smallest eigenvalue on the sum-zero space, then a Schur complement, over all 156 graphs) gives the same six sets with 5, 6, 9, 10, 9, 12 pairs and the same inner products. No one-parameter family occurs. This run was in floating point; the author's two exact programs were rerun and agree.
- Lemma 8: all three cases checked by hand. The consequence (no 7 points with at most two angles) follows, since −1 is not in {a, b}.
- Lemma 9: valid for any choice of the two most frequent classes, so ties do no harm.
- Final table: all bounds and claimed values recomputed and correct, and C ≥ T−C ≥ ν−T ≥ 0 holds in each of the six rows (14,5,2; 17,8,3; 21,11,4; 25,15,5; 27,22,6; 30,29,7). The 12-point non-icosahedral bound is 4.66272.
- k = 5 and k = 6 uniqueness: correct. The |H| argument is correct. My own subset enumeration gives the multiplicities and 2, 2, 2, 2, 1, 1 classes.
- My search found exactly the claimed maxima for k = 5 to 12 and nothing above them.

## 5. Theorem 5

- Step 1: 165 > 156 and 24 > 21; the count 20 + 14 + 1 = 35 is right.
- Step 2: (A), (B), (C) and all four cases checked by hand, including −x in or not in X and the last case with j ≤ 1.
- Step 3: if one point covers R_3, the other 12 points have at most (hence exactly) three angles. If not, R_3 has at least two edges, so the sum is at most 76. Correct.
- Step 4: values 352.9, 355.9, 359.5 and 365.426 < 366.273. Correct. (p is not in I, so p·v = −1 cannot occur.)
- k = 16: recomputed with my own coordinates over all 4845 subsets: (42, 36, 18, 18, 6), E = 4.81851.

## 6. Theorems 3 and 4

- Theorem 3: correct. Cross-orbit pairs number k²(t−1)/(2t) ≥ k²/4 > k/2 for k > 2.
- Theorem 4: Rudnev and Selig prove their Theorem 2 for points on S^2 with condition p·p' = q·q' and use the O(N³ log N) bound on intersecting lines, as the draft says. See Fix 4. The lower bound and the explicit bound are correct.

## 7. Lean

I read the definitions and the final theorems. I did not recompile (the coordinator did).
- `angles`, `mult` (two-element subsets), `E`, `icosahedron` and the hypothesis (one common positive length, at most 12 vectors, no minimum angle) match the paper.
- `IsRegularIcosahedron` is Mathlib's `Similar` to the explicit labelling, which is the right notion.
- The theorems give the inequality, attainment and uniqueness, that is Theorem 1 only. RESULT.md and `faithfulness.md` say so and do not overclaim. There is no `sorry`, `axiom` or `native_decide` in the files.

## 8. Not checked

- Whether a journal version of arXiv:1309.2047 exists. If one does, cite it in Fix 1.
- Shinohara's thesis and the computer calculations in arXiv:1309.2047 and arXiv:1804.06040.
- The proofs of Guth–Katz and of Rudnev–Selig's Lemma 3.1.
- Einhorn–Schoenberg (1966) and 10.1063/5.0079985 were not opened.
- Novelty: no search done. The unchecked places listed in RESULT.md remain unchecked.
- The intermediate Lean lemmas were not read line by line.
- My searches for k = 13 to 15 are lower bounds only.

The author's seven checkers were rerun in a scratch copy and all pass.
