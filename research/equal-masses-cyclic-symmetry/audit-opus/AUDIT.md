SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here; `RESULT.md` is now `README.md`.*

The one required fix is a wording change in the summary table of RESULT.md.
No error was found in any proof or certificate.

# Verdict by theorem

| Claim | Verdict |
|---|---|
| Theorem 1 (every k, explicit threshold), proof.md 1-7 | **SOUND** |
| Multiplicity and the three-ring bound, proof.md 8 | **SOUND** |
| Theorem 2 (inverse powers), powers.md | **SOUND** |
| Theorem 3 (55 certificates), certificates.md and check.py | **SOUND** |
| Theorem 4 (equal vortices), vortices.md | **SOUND** |
| Theorem 5 (at least five rings), few-rings.md | **SOUND** as stated there, **SOUND WITH FIXES** as summarised in RESULT.md |

The referee is an AI system (Claude Opus). This is not a human peer review.

# Fixes

**Required 1. RESULT.md, Theorem 5 row.** The proof allows a central body
of the same mass as the others, not an arbitrary one. A central mass growing
with k is not covered. Replace

> At least five noncentral rings are necessary for all sufficiently large Newtonian orders, including with a central mass. The threshold in this lower bound is unspecified.

by

> At least five noncentral rings are necessary for all sufficiently large Newtonian orders, with no central body or with one central body of the same unit mass. The threshold in this lower bound is unspecified.

The two-ring row may keep "even with a central mass": that proof does not
use the size of the central mass.

**Recommended 2. RESULT.md, Theorem 3 row.** Certificates without a central
body cover only orders 2 through 10. Replace "including Newtonian orders 2
through 40 with at most seven rings" by

> including Newtonian orders 2 through 40 with at most seven rings (no central body for orders 2 through 10, one unit central body for orders 11 through 40)

**Recommended 3. RESULT.md, last paragraph.** Replace "This work has had a
self-audit, with no independent referee or formal verification." by

> This work has had a self-audit and one independent AI referee report ([audit-opus/AUDIT.md](AUDIT.md)). There has been no human peer review and no formal verification of the new results.

Also replace "subject to independent review" at the top by "checked by an
independent AI referee, not yet by a human".

**Recommended 4. Statement of the prior question.** If it is quoted in
public, say what was already settled:

> Montaldi wrote that it was unknown, to the best of their knowledge, "whether there exist central configurations of equal mass with cyclic symmetry that do not in fact have dihedral symmetry". The earlier 14-body example with exact group C_2 answers the bare existence question. The new theorem gives planar examples for every order k >= 2.

# Does it answer the published question?

Yes, in the plane. I fetched both sources and compared the text.

- Montaldi, section 3.1, page 8, is quoted correctly. The section is about
  dimension 2. "Equal mass" means all masses equal, as here. The passage
  contrasts "precisely cyclic symmetry and no more", which matches a full
  Euclidean symmetry group exactly C_k.
- Ferrario, Remark 3: "In the tables there are no central configurations
  with a pure rotation symmetry. Is it true in general?" An example with
  exact group C_k, k >= 2, answers this negatively.
- A reader who counts permutations of equal bodies gets the same group,
  because equal masses make every isometry of the point set admissible.
- If a central body were disallowed, Theorem 1 still applies. If "cyclic"
  were read to include k = 1 (no symmetry at all), this is a different
  question and is not claimed.
- Nothing is claimed about small numbers of bodies for every k, or about
  dimension 3.

# What I checked and how

## By hand

**Theorem 1**
- *Reduction.* The fixed space of the rotation-permutation, the slice and
  the angular chart are correct. The slice is transversal to rotation since
  sum(1+x_j) > 0. All bodies get the same multiplier because (3) has one
  lambda. The center of mass is zero by orbits.
- *Saddle lemma.* The negative maximum is interior, the envelope is smooth,
  and both boundaries are excluded. The angles may be degenerate.
- *Polygon.* I rederived (6), the identity for D_2, the monotonicity of D_l
  for odd and even N, and the gap 1/10. The polygon is not a minimum and
  the proof does not treat it as one. Modes l = +-1 never enter as k >= 2.
- *Uniformity.* I recomputed every constant in section 5. All hold, most
  with large margin. The bounds depend on k only through P <= N^{1/16}.
  Thus k comparable with m is outside the theorem, as its hypothesis says.
  Small k needs no special case.
- *Exact group.* The clusters can be recovered from the unlabelled set.
  The word 123 has no shorter period, and 321 is not a shift of it.
- *Section 8.* The words are primitive and pairwise distinct, also under
  reversal. The Chebyshev and divided-difference argument holds for any
  central mass.

**Theorem 2.** The Hessian constants, the case 0 < s < 1, the large-N limit
for s >= 1 and all exponents were rechecked. It is asymptotic, with constants
depending on s, k and the word. The text says so.

**Theorem 4.** The mode l = 2 degenerates for the logarithm, so k = 2 does
need its certificate. For k >= 3 the contraction, the uniform C^2 bounds and
the order of choices (B, then delta, then N) are correct.

**Theorem 5.** All ways to split at most four rings into groups are covered.
Collisions, rings tending to the centre and unbounded radius ratios are
excluded or treated. The step that uses the unit central mass is the reason
for fix 1.

## By computer, with my own programs

- **Certificates.** For all 55 systems I ran a 60-digit Newton iteration on
  a differently gauged system, with the torque equation kept. Results:
  - the Newton-Kantorovich product is below 1e-42 in every case;
  - the full n-body residual is at most 8e-59 (a sample of bodies for n >= 80);
  - the roots lie within 1.5e-44 of the listed centers;
  - no collisions (minimum distance at least 0.335);
  - exactly k rotations, and the best reflection misses by at least 0.14;
  - the two 13-body C_2 examples have different radii, so are inequivalent.
- **Author checker.** In a scratch copy, check.py reproduces checks.txt byte
  for byte. bounds.py passes. refine.py reproduces witnesses.txt.
- **The asymptotic construction.** I solved the full equations starting from
  the predicted shape, with the core free to deform.

| k | N | word | potential | bodies | residual/lambda | best reflection misses by |
|---|---|---|---|---|---|---|
| 2 | 60 | 123 | s=1 | 72 | 1e-14 | 0.38 |
| 2 | 600 | 123 | s=1 | 612 | 1.5e-12 | 0.34 |
| 2 | 2400 | 123 | s=1 | 2412 | 8e-12 | 0.32 |
| 3 | 600 | 123 | s=1 | 618 | 8e-13 | 0.20 |
| 2 | 600 | 123 | s=2 | 612 | 4e-12 | 0.28 |
| 3 | 600 | 123 | s=1/2 | 618 | 2e-13 | 0.22 |
| 3 | 600 | 123 | logarithm | 618 | 4e-14 | 0.25 |
| 3 | 600 | 1213 | s=1 | 621 | 3e-12 | 4e-14 (mirror) |

  The last row is a control. The word 1213 equals its reversal up to a
  shift, and the solution found does have a mirror. In every row the group
  sizes in cyclic order, the chain offsets, the core displacement of order
  1/N and the saddle signature agree with the proof. Exactly k rotations
  occur. These runs are floating point evidence, not proof.
- **Spectral gap.** The least |eigenvalue| relative to Q was 0.15 to 0.21
  for k = 2 and 0.49 to 0.81 for k = 3, 5, at N = 60, 240, 960 (s = 1). This
  is above the claimed 1/10. For s from 0.05 to 8 it stayed away from zero.
- **Few rings.** Random Newton searches with 3000 starts per case found
  chiral four-ring solutions at k = 5 and 6 and none at
  k = 7, 8, 10, 15, 25, 50, with or without a unit central body. Three rings
  at k = 5, 9, 25 gave none. This agrees with Theorem 5 but proves nothing.

# What I did not check

- My certificate run bounds second derivatives and rounding in high-precision
  floating point, with more than 20 orders of margin, not in intervals.
  The rigorous version is the author's checker, which I read and reran.
- The compactness constants in Theorem 5 are not explicit, so I could only
  check them by hand. No numerical threshold can be tested.
- A run at k = 3, N = 3000 had not finished and was stopped.
- search.cpp, which only finds starting points, was not audited.
- The earlier Lean proof for the [14-body example](https://github.com/12fn/open-math-progress/blob/main/research/equal-mass-central-configuration-half-turn/README.md) was not audited.
  There is no Lean proof of the new results, and RESULT.md says so.
- I did not repeat the priority search in [PRIOR_WORK.md](../PRIOR_WORK.md).

An unreviewed improvement of the threshold is in [the threshold note](../threshold.md).
