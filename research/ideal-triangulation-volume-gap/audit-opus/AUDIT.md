# Referee report: volume deficit 0.078 and the KnotInfo ideal-triangulation table

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

22 December 2026. Referee: a Claude agent, different vendor from the author. This is an AI review, not external peer review. No author file was edited.

## Verdict: SOUND WITH FIXES

I found no mathematical error. The required fixes are wording, packaging and one missing assertion in the checker. None changes a number.

| Claim | Finding |
|---|---|
| c·v3 − V is 0 or at least 0.078 | Correct. Proof read line by line, finite search repeated with an independent program. |
| Best constant below 0.088166988191 | Correct. Also the smallest positive deficit I found in the 212,641-entry SnapPy census. |
| 2,772 certified brackets, 386 exact (286 + 100), 14 improved | Correct. Every count reproduces. |

The search closes at a higher value than the authors claim. See "Optional: 0.07975" below. It would settle four more knots.

## 1. The 0.078 theorem

### Reading the proof

- **Straightening.** The complete-holonomy degree argument has no gap that I can find, including coincident endpoints and coplanar images.
- **Reduction.** A deficit below 0.078 is below v3, so every straight tetrahedron is positive. There are m edges and total angle 2πm, so each edge sum is exactly 2π.
- **Charging.** The inequality survives repeated incidences and the union of all short edges. Two or more short edges cost at least 5δ = 0.0879. So does one edge of degree at most 4, and so does one 5-edge with five distinct tetrahedra. What remains is one 5-edge, one 7-edge, and degree 6 elsewhere.
- **Dual inequality.** K(w), its Hessian and the charge for the outside incidences of the 7-edge are right. The case list over {0,1,2}³ is complete.
- **Exhaustion.** `stars`, `assignments`, `boundary`, `complete`, `attach` and `finish` discard a branch only on a necessary condition. Repeated tetrahedra, self-glued faces, non-embedded stars and tetrahedra shared by the two exceptional edges are covered.
- **Rigour.** Every accepting comparison is on Arb balls. Floating point only proposes multipliers.

### Independent enumeration

`starsearch.py` uses its own data structure, lazy gluing, isomorph rejection and its own dual optimiser.

| Quantity | Value |
|---|---:|
| Starting stars | 141 (26 up to isomorphism) |
| Marked cases | 794 |
| Closed 7-edges reached | 14 |
| Final-stage states | 1,936 |
| Largest partial complex | 13 tetrahedra |
| Unproved leaves | 0 |
| Weakest accepted bound | 0.0782452 |

The 141 agrees with the authors. The other counts differ by design, because I remove isomorphic copies and they do not. All my multipliers pass a separate `mpmath.iv` check in `ivcert.py`. So do the authors' 130 + 94 supports, whose weakest value is 0.0780883.

### Coverage test of the authors' generators

I generated closed oriented gluings with edge degrees 5, 7, 6, …, 6 without reference to the 5-edge, exhaustively through 8 tetrahedra. I added triangulations from the census, the authors' family and the example, up to 30 tetrahedra. That gave 140 gluings. I followed every labelling through the authors' `local.py`. No branch was missed.

### Census test

All 212,641 orientable cusped manifolds through ten tetrahedra, in double precision: 77 equality cases, no negative deficit, none in (0, 0.078). The smallest positive value is 0.08816698819 at o10_150682, with the same signature as the authors' example. Next are t12832 (0.09194) and v3550 (0.09213).

## 2. Certificates and table

- **172 rows checked with my own code**: all 100 gap rows, all 14 improved rows, 60 random rows, and 10_83/10_86. These sets overlap. For each I built the exterior from the KnotInfo PD, matched it to the published signature with a SnapPy isometry, checked validity and size in Regina, and made my own Krawczyk volume enclosure. Volume, gap, bounds and exact flag all agree.
- **All 2,772 rows**: each signature is isometric to its PD exterior and has the stated size. Volumes agree with KnotInfo's column to 1e-10.
- **10_83/10_86**: handled correctly. Volumes are 14.258… and 14.341…, and both minima are 15.
- **Counts**: 2580 + 45 + 61 + 86 = 2772. 286 + 25 + 31 + 44 = 386. Open widths are 2163, 222 and 1.
- **Meaning of the lower bound**: it covers all ideal triangulations, not only geometric ones. No census is used.
- **The bracket**: "at least 10, at most N" is an interpretation, and the page says so. KnotInfo's description page supports the 10: a missing census name means the complement cannot be built from fewer than 10 tetrahedra.

### Reproduction and corruption

`rerun.sh` passes from the unpacked zip in 38 s, and again in a fresh venv built from `requirements.txt`. Its 56 mutations are rejected.

My own corruptions of the certificates were all rejected: 139 crossing changes made consistently in source and certificate, 12 relabelled certificates, 300 label swaps, 120 duplicated moves, 12 lowered upper endpoints and 12 foreign signatures.

In `gapcheck.py`:

- All 12 negated supports and an extra unused support were rejected.
- Deleting a support was accepted in 4 of 12 trials, and scaling one by 1.6 in 3 of 12. I read these as still-valid proofs, since every bound is evaluated rigorously and the search simply continues. I did not trace each one.
- **Weakness.** Deleting one of the 141 starting stars from the enumeration code still printed "verified" in 40 of 47 trials, because symmetric copies share supports. The published counts are printed but never asserted. See fix 1.

## 3. What Lean proves

The build passes in 5.5 s. There is no `sorry`, `native_decide` or added axiom.

- **`Gap.lean`** proves the charging inequality, the multiplicity bounds and the 5δ/2 counting step. Straightening, tangent bounds, angle sums, degree total and rigidity are **assumed** through `Model` and `Positive`.
- **`Bounds.lean`** proves 2,772 integer implications. The enclosures of v3 and V, the upper bound and the 0.078 dichotomy are **hypotheses**.
- **Not in Lean**: the 0.078 theorem, the finite search, any knot, any triangulation, any volume.

`lean/faithfulness.md` and RESULT.md both say this honestly. Do not describe the result as "Lean-verified".

## 4. Novelty

- **Known.** c ≥ V/v3 (Thurston). The equality case (tetrahedral manifolds, Fominykh et al.). Exact values for a two-bridge family (Ishikawa–Nemoto, giving 9_31, 10_45 and 12a_499), with related volume bounds by Morgan–Spreer.
- **Apparently new.** A uniform positive additive gap, its value 0.078, the certified table and the 14 smaller triangulations. My two web searches found no earlier gap statement. That is thin evidence.
- **Not new mathematics.** 286 of the 386 values use Thurston's bound and existing or improved upper bounds. RESULT.md says so.
- **Small sizes.** 81 of the 386 exact values are 11 or 12. Public census data may already contain them. See fix 5.
- **Open rows are not all open.** For 67 undecided rows the published upper bound is 11 and the certified lower bound is 9 or 10. None of them matches the volume of a one-cusped census manifold with H1 = Z through ten tetrahedra. If the ten-tetrahedron census is complete, all 67 minima are 11. See fix 5.

## 5. Required fixes

*[The replacement texts are shortened here. All were applied.]*

**Fix 1. Assert the traversal counts** 141, 224 and 18,306 in `check.py` and in the main block of `gapcheck.py`, which would otherwise print "verified" on a truncated search. *[Code omitted.]*

**Fix 2. RESULT.md, Verdict paragraph.** State the split plainly: 286 from Thurston's volume bound, 100 from the volume gap theorem. *[Replacement text omitted.]*

**Fix 3. RESULT.md, paragraph after the method table.** Say what the thresholds δ and 5δ/2 settle, without reference to earlier drafts. *[Replacement text omitted.]*

**Fix 4. RESULT.md, trust section.** Say that the proof was produced by an AI system and checked by a second one, with no external peer review. Describe the Lean part as the conditional counting proof for 5δ/2. *[Replacement text omitted.]*

**Fix 5. RESULT.md, attribution.** Disclose that 81 of the 386 exact values are 11 or 12, where public census data may already give the answer, and that the ten-tetrahedron census would settle 67 undecided rows at 11 if none of these knots occurs in it. *[Replacement text omitted.]*

**Fix 6. proof.md, section 1.** Delete a sentence about an earlier draft.

**Fix 7. PRIOR.md.** State that KnotInfo's upper bounds already suffice, with Thurston's bound, for 285 of the 286 classical cases. *[Replacement text omitted.]*

**Fix 8. SEARCH.md.** Wording. *[Details omitted. That file is not published here.]*

**Fix 9. CONJECTURES.md.** Describe the census scan as motivation only. *[Replacement text omitted.]*

**Fix 10. lean/faithfulness.md.** Name the 5δ/2 gap instead of referring to an earlier proof. *[Replacement text omitted.]*

**Fix 11. Package contents.** *[A list of working files to leave out. None of them is published here.]*

## 6. Optional: 0.07975

My search also finishes at target 0.0797: 159,136 final states, up to 46 tetrahedra, no unproved leaf. The weakest accepted bound is 0.0797539, and all its multipliers pass the interval check at 0.07975 (set `T` in `ivcert.py`). So the gap theorem appears to hold with **0.07975** in place of 0.078.

Seven open rows have a deficit between 0.078 and 0.07975. The higher constant would raise each lower bound by one:

- **Newly exact:** 12a_629 = 22, 12a_858 = 18, 12n_379 = 14, 12n_410 = 17. The total would be 390.
- **Narrowed to one:** 11a_170 is 20–21, 12a_220 is 18–19, 12a_571 is 22–23.

At this value the enumeration comes from my program only, and its search is not in the authors' verifier. *[The referee advised against claiming 0.07975 or 390 until the authors' checker reproduces it. This page does not claim them.]* Isomorph rejection is what makes it finish. The authors report that their own trial at 0.0799 did not close, and I have not tried above 0.0797.

## 7. Not checked

- The proofs in the cited papers: Francaviglia, Burton, Futer–Guéritaud, Gordon–Luecke, Mostow–Prasad.
- Completeness of the nine- and ten-tetrahedron censuses. The census test is double precision.
- The 11- and 12-tetrahedron datasets against the table.
- Peripheral longitude through each individual move.
- Interval volumes with my own code for rows outside the 172. The authors' checker covers all rows.
- The two conjectures, beyond running `example.py`.
- Most of PRIOR.md's site list. *[A separate check of earlier work was made afterwards. Its findings are in `PRIOR_WORK.md`.]*
- My enumeration and the authors' share the same paper reduction. An error there would affect both, and only my reading of the proof guards against it.

## Files

`starsearch.py`, `ivcert.py`, `enum-cert-*.json` (enumeration and interval check). `closed.py`, `conv.py`, `trace.py`, `*.pkl`, `census57.json` (coverage test). `census.py`, `low.py` (census tests). `rows.py`, `allrows.py` (certificates). `corrupt.py`, `rerun.log` (corruption and rerun).
