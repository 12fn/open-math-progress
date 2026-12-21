# Adversarial audit (Opus): VC dimension of bounded tetrahedra in R^3 = 16

**Verdict: SOUND** (minor presentation issues only, none affecting the theorem).

Claim audited: there are 16 integer points in R^3 strictly shattered by
nondegenerate tetrahedra (positives in the open interior, negatives outside the
closed tetrahedron), and no 17 points are shattered by tetrahedra. So VC = 16.

## 1. Independent exact verification of all 2^16 labelings

`audit-opus/verify_all.py` was written from the problem statement only, without
reusing code from `check.py` or `direct.py`. For each labeling L in 0..65535:

* it finds the certificate row(s) whose fixed +/- agree with L and requires
  **exactly one**, an independent coverage/disjointness check;
* it checks that the row's four triples partition exactly the dot positions;
* for each triple (a,b,c) it solves, in `fractions.Fraction`, for the plane
  n.x = 1 with n.p_i = 1 + eps*e_i (e_i = +1 for a negative, -1 for a positive),
  using my own Gaussian elimination;
* it intersects each three planes to get the 4 vertices (Fractions) and requires
  det[[v_i,1]] != 0 (nondegenerate);
* it computes **barycentric coordinates of all 16 points and of the origin**
  with respect to those 4 vertices (Fraction Cramer). Positives must have all
  four coordinates > 0, negatives must have some coordinate < 0, and the origin
  must be interior.

Results (run under `systemd-run --user --scope -q -p MemoryMax=6G taskset -c 0-3`):

| run | result |
|---|---|
| eps = 1/10^6, all 65,536 labelings | **0 failures** (`full_eps1e6.log`) |
| eps = 1/10^3, first 2,000 | 32 failures: a fixed-'+' point (index 2) drifts out, barycentric coord about -3e-5. This is expected. The proof only claims that *sufficiently small* tilts work, and their `direct.py` uses eps = 1e-9. It does show the margins are thin. |
| mutated coordinate (point 3 -> (-5,1,-3)) | rejected (12,288 failures) |
| mutated fixed label (row 1, first '-' -> '+') | rejected (overlapping rows / failures) |

So every labeling is realized by an explicit rational, nondegenerate,
bounded tetrahedron, with strict interior positives and strictly exterior
negatives. This was checked by direct barycentric computation, which
needs no boundedness lemma.

## 2. Definitions and the upper bound

* **Concept class.** It consists of convex hulls of 4 affinely independent points
  (bounded, full-dimensional). That matches Kalmanovich–Kontorovich's P_{3,4} as
  quoted. The Lean statement (`lean/Result.lean`, `Statement`) is faithful:
  `AffineIndependent ℝ v`, `Y ⊆ interior (convexHull (range v))` and
  `X ∩ convexHull (range v) = Y`, so negatives lie outside the **closed** hull.
  General (possibly degenerate) simplices or the closed-positive convention
  would not change the answer. The lower bound is the strongest form (strict
  both ways), and the upper-bound argument below works for any 4-facet convex
  set with closed or open containment.
* **Upper bound 16.** The citation to Dobkin–Gunopulos (TR-563-95 / COLT'95 p.333,
  "at most 16 and at least 14") could **not** be re-verified by me because
  network access was not allowed. This does not matter, because `proof.md`
  §"Upper bound" is a self-contained and correct argument, which I checked:
  (i) every point of a shattered set must be a hull vertex; (ii) the graph of a
  3-polytope is planar, so by the 4-colour theorem 17 vertices give an independent
  set of at least ceil(17/4) = 5; (iii) an open halfspace containing at least 2 vertices
  of a polytope contains both endpoints of an edge (connectivity of upper level sets,
  with a correct interpolation proof); (iv) label those 5 negative and the rest
  positive. Each facet's open exterior contains only negative vertices, hence at
  most one of them by independence, and 4 facets cannot exclude 5 negatives.
  The argument is valid for tetrahedra in this class, degenerate cases included.
  It depends on the 4CT, which is standard.

## 3. Their checkers (run under the cap)

* `check.py`: PASS. `direct.py`: PASS (65,536 labelings, rational vertices checked).
* `mutate.py`: all six mutations rejected by both checkers, and the clean input accepted.
* Lean (`lean/check.sh`, run in a copy at `audit-opus/leancopy/` so as not to write
  .olean files into their tree): the generated `Certificate.lean` matches byte for
  byte; all modules build; `Tetra.sixteen` and `Tetra.fifteen` depend only on
  `[propext, Classical.choice, Quot.sound]`; the flipped-label mutation is
  rejected by `decide`. A grep found no `sorry`, `native_decide`, `axiom`,
  `implemented_by` or `extern`.
  Note: `lean/leanc` calls bare `lean`, which is not on the default PATH here.
  I had to prepend `~/.elan/bin`.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | README.md / proof.md, "certificate is the entire witness" | Low | The certificate has 16 *templates*, not 65,536 tetrahedra. Witnesses are derived by a perturbation whose size matters. eps = 1e-3 fails and 1e-6 and 1e-9 work. The proof's "sufficiently small t" handles this rigorously, and Lean covers it. Explicit tetrahedra exist only implicitly. |
| 2 | README.md, upper-bound citation | Low | The DG quote was not independently re-checked (no network). The in-repo proof makes the result independent of it. |
| 3 | lean/leanc | Cosmetic | The script assumes `lean` is on PATH. check.sh also writes .olean files into `lean/`. |
| 4 | Priority / novelty | Info (not a math issue) | Takács–Pataki 2007 reach 15 for 4-cut MINMAX, a different class. The prior-work audit is honest about coverage limits, and the paper it relies on (arXiv 2612.18511) is from 11 Dec 2026, so it is very fresh. A re-audit before publication is still advisable per the novelty-gate policy. |

No mathematical errors found. Lower bound: independently verified exactly.
Upper bound: correct self-contained proof (modulo the 4CT).
