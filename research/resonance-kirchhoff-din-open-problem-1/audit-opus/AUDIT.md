# Hostile referee audit: Pauling-weighted Kirchhoff index of starphenes

Auditor: Opus (independent re-computation). Date: 2026-12-21.

## Verdict: **SOUND WITH GAPS**

Every numerical and formal claim I could test holds exactly, with independently written code that
shares nothing with the sweep's producers (`indep.py` builds the graphs from lattice geometry, counts
perfect matchings by Kasteleyn |det| cross-checked against brute force, and computes RKf_p exactly via a
rational grounded inverse in python-flint). The gaps concern scope and significance, not correctness. The
maximum theorem and the six-state formula are paper proofs that I checked only numerically. The Lean faithfulness
bridge is on paper. "Closed formula" really means "transfer-matrix continuant".

## 1. Din §7 Open Problem 1 (top priority): **REFUTED, verified**

Statement (as checked in the PDF by the coordinator, p. 585): for every h ≥ 3, A_h minimizes RKf_p over B_h.

**Definition of B_h.** The sweep folder never quotes Din's definition of B_h. proof.md just writes
`\mathcal B_h`, and maximum.md works with "catacondensed benzenoids with h hexagons". I had no network
access, so I could not read the paper's definition. **This does not matter:** the counterexamples are
*unbranched hexagonal chains* (benzo[c]phenanthrene = [4]helicene, and chrysene). They are Kekuléan,
catacondensed, planar lattice benzenoids, so they lie in B_h under every standard reading: hexagonal
chains, catacondensed benzenoids, or all Kekuléan benzenoids with h hexagons.

I enumerated all catacondensed benzenoids on the lattice (connected, no vertex in three hexagons, cell graph a
tree, deduplicated under the 12 lattice symmetries). The counts 1, 1, 2, 5, 12, 36, 118, 411, 1489 for h = 1..9 match
the known sequence. Exact RKf_p values (`extremal_h5.txt`, `extremal_h9.txt`):

| h | system | M | RKf_p (exact) | ≈ |
|---|---|---:|---|---:|
| 3 | **anthracene A_3 (min)** | 4 | 2243/5 | 448.60 |
| 3 | phenanthrene | 5 | 12057/26 | 463.73 |
| 4 | **benzo[c]phenanthrene ([4]helicene), the true minimizer** | 8 | 39115379/43035 | 908.92 |
| 4 | chrysene (zigzag) | 8 | 39225971/43035 | 911.49 |
| 4 | tetracene A_4 | 5 | 7547/8 | 943.38 |
| 4 | benz[a]anthracene | 7 | 1523839/1485 | 1026.15 |
| 4 | triphenylene (= starphene(1,1,1), the max) | 9 | 15921/14 | 1137.21 |
| 5 | **[5]helicene (min)** | 13 | 57912953/36000 | 1608.69 |
| 5 | pentacene A_5 | 6 | 286421/168 | 1704.89 (rank 6 of 12) |

- At h = 3, OP1 **holds** (anthracene < phenanthrene).
- At h = 4 it **fails**. The sweep's two values (39115379/43035 and 39225971/43035 against 7547/8) are reproduced exactly. The
  true minimizer is [4]helicene. Tetracene is 3rd of 5.
- At h = 5 it fails. The minimizer is [5]helicene, and pentacene is 6th of 12.
- Rank of A_h, counting from the minimum: h=6: 21/36, h=7: 60/118, h=8: 224/411, h=9: 867/1489. From h = 6 the minimizer is branched.
  The linear acene sits mid-pack, so OP1 is false for every 4 ≤ h ≤ 9, not just marginally.
- The Lean certificates (`Four.*`, `Four.comparison`) also re-ran clean (see §4).

## 2. Starphene formulas (1)–(3) and (7): **verified exactly**

Run `starcheck.py` (log in `starcheck.log`):

- **(A) Formula (3)** (the sweep's `formula.star`, used as the object under test) equals my independent exact K on
  **all 216 ordered triples in {0..5}³** (zeros included, so benzene, naphthalene and acenes are covered) plus 8 large ones:
  (10,10,10), (20,15,9), (0,0,30), (25,25,25), (40,3,0), (33,30,0), (12,0,7), (60,5,2). The largest has n = 306. That is 224
  triples, all exact rational equality. M = (a+1)(b+1)(c+1)+1 is also confirmed. Since the formula agrees on ordered triples,
  it is symmetric under arm permutation.
- **(B) Model and bond orders.** For 12 triples the abstract ladder model of proof.md §1 is graph-isomorphic (VF2) to the
  lattice starphene, and the conductances (1) (rungs P_i/M, joins 1/M, rails (l−k)u and 1−(l−k)u) equal the true
  Pauling bond orders **edge by edge**.
- **(C) Per-pair formula (7).** I re-implemented it from the text of proof.md §3 (not from their code). It equals the true effective
  resistance for **every vertex pair** (both orientations) on 12 triples up to n = 42, 4,661 pairs in total. Half the ordered sum equals K.
- K(1,1,1) = 15921/14 and K(2,2,2) = 2224382712719/278995905 are confirmed independently.

## 3. Maximum theorem (maximum.md): **numerically consistent, proof not refereed**

- Across all catacondensed benzenoids, the unique maximizer for every h = 4..9 is the balanced starphene: (1,1,1), (2,1,1),
  (2,2,1), (2,2,2), (3,2,2), (3,3,2). So the "eventual" theorem appears true from h = 4 on, at least through h = 9.
- Among starphenes, balanced is the unique max for 4 ≤ h ≤ 40 (`maxcheck.py`).
- Leading constant: K(a,a,a)/h⁵ = 0.1721, 0.1432, 0.1349, 0.1327, 0.1320 at h = 31, 91, 301, 901, 3001, which tends to 32/243 = 0.13169.
  (K − 32h⁵/243)/h⁴ goes 1.25 → 0.93, which is consistent with O(h⁴).
- I did **not** line-by-line referee the 16 KB paper proof (ratio bounds, the "unique for large h" stability step). It has no
  effective threshold and no formalization.

## 4. Six-state general formula and Lean

- **general.py** (`gencheck.py`, `gencheck.log`) equals the independent K on **all 175 lattice catacondensed benzenoids with h ≤ 7**
  in both root orders. It also equals brute-force matching enumeration on **49 abstract cell trees**, random ones plus
  helicene-type gluings up to h = 7 that are not lattice-embeddable. The paper proof in general.md was not refereed.
- **Lean.** I ran it on a copy inside audit-opus/ (Lean 4.33.1, FC Mathlib) with exit 0 (`lean_run.log`). `Star.starphene : RKf a b c = formula a b c`
  depends only on propext, Classical.choice and Quot.sound. The certificate checks use `decide +kernel`, and the corrupted-witness negative test is
  rejected. There is no sorry, admit, native_decide or custom axiom anywhere.
- **Lean faithfulness gaps.** These are disclosed, and my numerics make them moot for truth:
  1. Perfect matchings are a bespoke `Marks/Legal/Perfect` incidence encoding, not Mathlib's `SimpleGraph` perfect matchings.
  2. Odd-column rail weights are defined as 1 − prob(...), which is justified by incidence on paper.
  3. `resistance` is the variational sSup, and its equivalence with Din's pseudoinverse definition is on paper.
  4. Formula (3), the compressed one, is not formalized. Lean proves the pair-sum (7) version.

## Verified vs unverified

**Verified (independently, exact):**
- The h=4 counterexample to Din OP1, the true minimizers for h=3,4,5, and the rank of A_h through h=9.
- Formula (3) on 224 triples with n up to 306, including zero arms.
- Bond orders (1) edge by edge, the ladder model's isomorphism to the lattice graph, and the per-pair formula (7) on 4,661 pairs.
- general.py on 224 inputs, including abstract and helicene-type trees.
- The balanced-starphene maximum for h = 4..9, uniqueness among starphenes for h ≤ 40, and the 32/243 constant numerically.
- The Lean build, axioms and negative test.

**Unverified:**
- The paper proofs of (3)'s compression, the six-state formula and the maximum theorem. I checked these numerically only, and the maximum
  theorem has no effective threshold.
- The Lean-to-Din faithfulness bridge, which is on paper.
- Din's definition of B_h, which is not in the folder. This is irrelevant because the counterexample is a chain.
- Din's Table 1 and Theorem 13 values (no paper access).
- The novelty or prior-art search (no network).

## Significance (honest)

- **Starphene formula:** a correct, competent, incremental answer to one branched family in Din §8(2). Caveat: "closed
  formula" is a finite continuant (O(a+b+c) rational operations with growing bit length), not a closed rational expression
  in a, b, c. A referee could fairly say it is a transfer-matrix evaluation rather than a closed form comparable to an explicit
  Theorem 13. The Fowler et al. and Chou–Li–Witek priors already give the counts and edge frequencies, so the new
  content is the resistance sum.
- **OP1 disproof:** the most citable item, but it is a 5-graph check at h=4 that the source author missed. It is easy to verify and
  embarrassing for the conjecture, but mathematically small. The stronger statement here (A_h is mid-ranked and the minimizer is helicene-like
  for h=4,5 and branched for h≥6) is more useful than the bare counterexample. It is worth a short note or comment and an email to Din.
- **Maximum theorem:** potentially the most substantive piece. It is eventual and asymptotic, and it is backed numerically through h=9, but it
  needs a real referee pass before anyone calls it a theorem.

## Files

- `indep.py`: lattice builder, Kasteleyn counts, exact Kirchhoff.
- `extremal.py`: catacondensed enumeration.
- `starcheck.py`, `gencheck.py`, `maxcheck.py`: the checks.
- `*.log`, `extremal_h5.txt`, `extremal_h9.txt`: outputs.

The venv and the Lean build copy were deleted. Nothing outside audit-opus/ was written.
