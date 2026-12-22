# Verdict: SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*
>
> *That draft treated four knots and the weaker gap 5δ/2. Its results are part of the present page. The programs and logs it names are not published here.*

The mathematics holds. I found no error in the four exact values (11n_167 = 15, 12n_24 = 14, 12a_225 = 19, 11a_264 = 17), in the gap theorem, or in its constant. Every fix below concerns the write-up. One matters a lot: **the page presents four knots, but the same theorem settles at least 51 more KnotInfo rows, and the ordinary volume bound already settles 285 others. The page says neither.**

## Per-claim table

| Claim | Status | How I checked |
|---|---|---|
| Signed straightening of an arbitrary ideal triangulation has total volume V | Correct | Read line by line, and compared with Francaviglia Def. 4.3 and Thms 4.9, 4.10. Those results already allow degenerate tetrahedra |
| Total deficit < 5δ/2 forces all tetrahedra positive | Correct | 5δ/2 = 0.04397 < v₃, so no single deficit reaches v₃ |
| Edge angle sums are positive multiples of 2π; all degrees ≥ 6 | Correct | See the walk-through below |
| All degrees 6 implies V = m·v₃ | Correct | Uses a *second* structure from regular tetrahedra, then Mostow–Prasad. It does not claim the original angles are regular |
| Constant (5/2)[v₃ − Λ(2π/5) − 2Λ(3π/10)] = 0.043967287528097… | Correct | Own interval code (mpmath.iv, Bernoulli series with tail bound), no Arb |
| General gap theorem | Proof correct, no counterexample | 212,641 orientable cusped census manifolds |
| Volumes and gaps of the four | Correct | Own Krawczyk test on the complex gluing equations, a different method from the authors' angle equations |
| N-tetrahedron triangulations are the named exteriors | Correct | SnapPy isometry, plus every intermediate stage |
| PD codes, KnotInfo quotes, Burton quote | Accurate | KnotInfo package 2026.12.16; Burton PDF §2.1 and Thm 3.5 |
| check.py, mutate.py, source_check.py, Lean | All pass on a scratch copy | 36/36 mutants rejected; three standard axioms only |
| Trust statement | Fair in substance, wording needs work | F4 |
| Prior credit | Incomplete | F3 |
| Scope: what else the argument settles | **Not disclosed** | F1, F2 |

## 1. Lower bound, line by line

* **Competitors.** Burton's Theorem 3.5 removes internal vertices from a minimal triangulation. Edges reversed onto themselves are excluded because the space is a manifold; the choice of a corner for each face needs this, and it holds.
* **Fewer than four distinct ideal vertices.** This can happen (an edge homotopic into a cusp). Such a tetrahedron has volume 0, hence deficit v₃, which the small-deficit hypothesis rules out. Flat and negative tetrahedra cost at least v₃ as well.
* **Fundamental class.** The direct argument (barycentric subdivision with one ideal corner per piece, proper homotopy inside horoballs, then the prism/cocycle change of labels) is correct. The monotone density r³/(1−r²|x|²)² is right.
* **Edge circuits.** Occurrences are counted in the cover, so self-glued faces and repeated tetrahedra cause no problem. Each turn is positive, so the sum is 2πk with k ≥ 1.
* **Degrees 1 and 2.** Covered by "degree ≤ 5 is impossible"; no separate case is needed.
* **Several incidences of one tetrahedron at one edge.** This is the delicate step for the factor 5/2. With k_i incidences: X_i ≤ k_iP_i and X_i ≤ 2P_i. For k_i = 1, sX_i + δ − s ≤ D_i ≤ 2D_i. For k_i ≥ 2, 2sP_i + 2(δ−s) ≤ 2D_i, using s ≥ δ. The case k_i = 0 is trivial. Summing at degree d ≤ 5 gives 2ΣD ≥ 30s + (δ−6s)d ≥ 5δ. Correct for every multiplicity up to 6.
* **F(a₀−x) ≥ F(a₀+x).** Correct, since F″ = ½cot(a/2) decreases. The tangent bound uses convexity of F and is evaluated at the right point.
* **Euler count.** Edges = tetrahedra for any number of torus cusps, so the average degree is six.
* **Completeness.** Equal symmetric horospherical triangles match across every face, so edge holonomy has no translation and the cusps are flat tori. Mostow–Prasad applies.
* **Ordinary bound.** 5δ/2 < v₃ gives c ≥ n first. Correct.

## 2. Numerical test of the gap theorem

`census.py` covered all 212,641 manifolds in SnapPy's orientable cusped census: 61,911 through 9 tetrahedra (Burton) and 150,730 with 10 (Li).

* Violations: **0**. Negative deficits: 0.
* Equality cases: 77. This matches the count of orientable tetrahedral manifolds through 10 tetrahedra in Table 1 of Fominykh et al.
* Smallest positive deficit: **0.088167** (o10_150682), about twice the proved bound. Next: 0.091941 (t12832). Volumes here are double precision.

`allrows.py` also ran all 2,772 KnotInfo rows of the form `[[10, N], hyperbolic, not in census]`. SnapPy never found a triangulation below the theorem's lower bound.

## 3. Volumes (rigorous enclosures, truncated)

| Knot | V | (N−1)v₃ − V | ceil(V/v₃) |
|---|---|---|---:|
| 11n_167 | 14.208721520757892866 | 0.000460968977257884 | 14 |
| 12n_24 | 13.193516340551030227 | 0.000724542774466898 | 13 |
| 12a_225 | 18.267391429437967932 | 0.001557485935797318 | 18 |
| 11a_264 | 16.235341603154670428 | 0.003724099399787572 | 16 |

None of the four follows from ceil(V/v₃) plus the published data. The excluded sizes (14, 13, 18, 16) exceed the 12-tetrahedron dataset, and I found no 13-tetrahedron one.

## 4. Upper bounds

* All four signatures decode to N positive tetrahedra and are isometric both to SnapPy's named knot and to the PD exterior. The name-to-PD isometry extends to the link.
* The authors' diagram table, loaded into Regina, is valid and orientable with one ideal vertex, two internal vertices and H₁ = Z.
* All 125 intermediate one-vertex stages (38 + 52 + 11 + 24) are isometric to the right knot.
* 480 random structural mutants, including crossing changes that bypass the PD equality guard, were all rejected.
* 240 random pairs of collapses and 947 random pillow moves that the checker accepted all gave the right manifold.
* 400 randomised simplifications per knot never went below N.

## 5. Reruns and Lean scope

Lean 4.33.1 builds in 2 s and prints only propext, Classical.choice and Quot.sound. There is no sorry, native_decide or added axiom.

**Covered:** the multiplicity inequality (`charge`), the bounds X ≤ kP and X ≤ 2P (`incidences`), the counting step from small deficit to zero deficit (`positiveGap`), and the four integer conclusions from the volume intervals (`instances`).

**Assumed as fields of `Model` and `Positive`:** straightening, positivity data, the tangent and slope inequalities, edge angle sums, degree total 6m, and rigidity.

**Assumed as hypotheses of `instances`:** the numerical intervals and the upper bounds.

**Not in Lean:** knots, triangulations, volumes, or the general dichotomy as a statement about manifolds. The author's description is honest.

`run.sh` failed at first with "lean: command not found", because elan was not on PATH (F6). The mutation test's "diagram" control only trips an equality test against `pd.json`; my fuzz run covers the real case.

## 6. What else the argument settles

Computed from the 2,772 interval rows, with floating-point volumes and a positive SnapPy witness isometric to the PD exterior for each. These are **numerical, not certified**. Full list with signatures: `settled-rows.tsv`. That file omits 10_83 and 10_86, whose labels are swapped between KnotInfo and SnapPy; I checked both separately at 15.

* **285 rows** need no new theorem: V > (N−1)v₃, so N is already the minimum. Of these, 176 have N ≥ 14. The lower endpoint 10 in KnotInfo is just the census bound, so a wide interval there does not mean an open problem.
* **25 rows** satisfy the simple threshold δ: the four, plus 21 others.
* **30 more rows** need the factor 5/2. One of them, 12n_23, also improves the table: a 15-tetrahedron triangulation exists (`pLvvLAzMQQQcgfgiknojmlmoonniacojnheciuuecfo`), against the listed upper endpoint 16. So its minimum is 15.
* Total for the gap theorem: 55 rows. 44 of them have minimum 14 or more, beyond the 12-tetrahedron dataset.
* The four are not the four smallest gaps: 10_156 (0.00097), 11n_18 (0.00215) and 12a_536 (0.00354) all come before 11a_264 (0.00372). 12a_536, with minimum 15, is beyond census range too.
* SnapPy also beats the listed upper endpoint for 12a_211 (18), 12a_734 (20), 12a_933 (21) and 12a_1080 (20), one below the table in each case. These sizes come from `allrows.log`; the separate search in `witness.log` reached only 22 and 21 for the last two. Those four minima stay open.

Burton's sentence is quoted exactly and §2.1 is the right section. The four KnotInfo strings are exact. KnotInfo's description page explains only the 4-tuples for census knots, not the bracket notation, so the page should state its reading (F1).

## 7. Required fixes, exact text

*[The replacement texts are shortened here. All were applied, or concern text that no longer exists.]*

**F1.** Say how the KnotInfo range is read, and that a wide range does not by itself mark an open problem. *[Replacement text omitted.]*

**F2.** Say that the four knots are examples, and that the classical bound and the theorem settle many other rows. Better still, certify the other 51 with the same pipeline and publish the table. *[Replacement text omitted. The table is now `knots.tsv`.]*

**F3.** Credit Thurston for the volume bound, Fominykh, Garoufalidis, Goerner, Tarkaev and Vesnin for the equality case, and Ishikawa–Nemoto and Morgan–Spreer for two-bridge links. *[Replacement text omitted.]*

**F4.** Internal wording. *[List omitted.]*

**F5.** CONJECTURES.md: mention that the smallest positive difference in the census through ten tetrahedra is about 0.08817, roughly twice the bound proved in that draft. *[Replacement text omitted.]*

**F6.** Say that the Lean instructions need `lean` (elan) on PATH.

**F7.** Packaging. *[List of working files omitted. None of them is published here.]*

**F8 (optional).** State on the page that the work was produced by an AI system and checked by a second one.

No gendered pronouns for real people appear in the md files.

## What I did not check

* The enumeration behind the 10-, 11- and 12-tetrahedron censuses.
* The 51 other rows and the 285 volume-bound rows beyond floating point. No certificates were made.
* Francaviglia's and Burton's proofs themselves; I checked only that their statements say what is used.
* The matching of peripheral longitude through each move, beyond SnapPy's meridian test.
* The workbook download, to avoid raw.githubusercontent.com. The packaged table matched.
* The Vesnin–Matveev–Fominykh survey (doi 10.1070/RM9829), whose PDF I could not fetch. It is the likeliest place for an earlier refinement of the volume bound, so someone should look before any priority claim on the gap theorem.
* The bulk of the PRIOR.md site list. My own search was a few queries.

Scripts and logs are in this folder: `interval`, `iso`, `diag`, `fuzz`, `census`, `allrows`, `witness`, `rerun.log`, `lean.log`.
