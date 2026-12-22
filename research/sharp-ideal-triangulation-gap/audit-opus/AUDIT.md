SOUND WITH FIXES

> *This report was written on an earlier draft. Its required corrections have been applied since. Some files it names were working files and are not published here. `RESULT.md` is now `README.md`, and `PRIOR.md` is now `PRIOR_WORK.md`.*
>
> *Notes in square brackets were added for publication. The command `./verify` is now `verify.sh`, `Shortfall.lean` is in `lean/`, and the triangulation of the example is `example.json`. Three of the referee's programs (`corrupt.py`, `geometry.py` and `ext_orient.py`) were changed only in the paths of the files they read, and were run again afterwards with the same results. The further results in EXTENSION.md have since been checked by a second AI referee, see [extension.md](../extension.md). That referee also found a variable without a starting value in `enumerate.cpp`. It does not affect any result, and it is fixed in the copy in [extension/](../extension/enumerate.cpp).*

The theorem and the 21 new exact complexities survived every attack I made. I found no mathematical error. The fixes are wording, credit and one nonorientable sentence that undersells what the method gives. This is a review by an AI model, not external peer review.

## Required fixes (RESULT.md unless stated)

**1. Status line and name of the example.** [The report gives replacement text here. The theorem is to start "**Theorem (computer-assisted).** For a connected orientable", and the example is to be named as `o10_150682` in the ten-tetrahedron census ([arXiv:2512.02142](https://arxiv.org/abs/2512.02142)), as distributed with SnapPy. Applied in README.md.]

**2. Credit for finding the example.** Add after "What made the difference":

> The candidate $`M_*`$ was first noticed in a floating-point scan of the 212,641 orientable cusped census manifolds with at most ten tetrahedra. The census is due to its authors and to the SnapPy and Regina projects. The scan is not used in the proof.

**3. Heading "New exact minima in the base sample".** Replace by

> ## New exact complexities among the 2,772 KnotInfo knots treated earlier

**4. The paragraph after the table.** Replace the four sentences from "This raises the total" to "were rechecked here." by

> This raises the total from 386 to 407 of 2,772, taking the other rows from the [earlier table](../previous.tsv). The gluing certificates for the 32 changed rows are in [changes.json](../changes.json). Their diagrams, moves and volumes were all rechecked here.

**5. Reproduction section.** [The report gives replacement text here. It names the packages and data that the cross-check needs, and refers to the certificate as `tree.txt`. Applied in README.md.]

**6. Nonorientable sentence.** "For nonorientable manifolds ... Its sharpness is unresolved" is true, but 0.044958 is not close to sharp. If EXTENSION.md is adopted, replace both sentences by

> Allowing nonorientable manifolds as well, the smallest positive value is $`17v_3-V=0.08684504847\ldots`$, attained by exactly one manifold, which is nonorientable and has 17 tetrahedra.

Otherwise write

> For nonorientable manifolds the double-cover argument gives a positive gap of at least 0.044958. This is not claimed to be sharp.

**7. proof.md, internal words.** [The report gives replacement text here for sections 7, 8 and 9. It names the sources of the table, the certificates and the knot diagrams, calls the earlier work "the earlier proof" and "the earlier result" throughout, with links, and asks for the folder read by `crosscheck.py` to be a command-line argument. Applied in proof.md and crosscheck.py.]

**8. knots.py, docstring.** Replace "Transfer the new theorem to the companion table, checking each changed PD." by "Apply the new theorem to the earlier KnotInfo table, checking each changed PD."

## What I checked

**Proof, line by line. No gap found.**
- *Every triangulation is covered.* The straightening is signed. The signed volumes sum to V and each is at most v3. A flat, negative or collapsed tetrahedron therefore costs at least v3 alone, and D < v3 excludes it. No geometric triangulation is assumed. Counts are by incidence, so self-glued faces, repeated edges and edges of degree 1 and 2 are included. The charge sees them as S = 5 and S = 4. No bound on the number of tetrahedra or cusps is used.
- *Charge.* I rechecked 0.044958 S and the incidence counts, including $`\le 7S`$ long incidences. S = 1 leaves exactly one 5 and one 7. A better charge of mine, 0.0534 S, was verified over all 216 patterns in ball arithmetic.
- *Angle identities and support bound.* Correct. The stationary point is the Euclidean triangle with sides $`e^{w_j}`$.
- *Descent for the 1, 3, 5 pattern.* Well founded. The measure is the number of tetrahedra of a hypothetical finite completion not yet in the table, and it falls by one each step. Finiteness is essential. Connectedness and orientability are not used. It fires once in my search. With the rule off, exactly one branch runs to a 30-tetrahedron guard.

**The search.** `check.py` does not trust the tree. It generates all branches itself. `tree.txt` supplies only multipliers and the facet to branch on. Every pruned state needs an integer-interval inequality, a degree contradiction or the descent rule.

My own C++ search (`enumerate.cpp`) shares no code, fixes degree labels at birth, merges isomorphic states everywhere and uses other branching orders. It covers the **full** claimed range 0.088167, not a truncation.

| | theirs | mine, order 1 | mine, order 2 |
|---|---|---|---|
| five-stars / codes | 141 / 15 | 141 / 15 | 141 / 15 |
| states | 97,707 | 12,034 | 10,843 |
| largest table | 21 | 21 | 24 |
| survivors | the example | the example | the example |

It searches in double precision. All its distinct pruning inequalities (3,192 and 3,098) were then proved in Arb ball arithmetic (`leafcheck.py`). My marking count is 2,627 against their 2,639. I attribute the 12 to an earlier rejection rule but did not match them one by one.

**The census test that could have killed it.** All 212,641 orientable cusped census manifolds with at most ten tetrahedra (`census.py`): none has negative deficit and 77 have deficit zero. Everything with 0 < d < 0.1:

| d | manifold | tetrahedra |
|---|---|---|
| 0.088166988191 | o10_150682 | 10 |
| 0.091941294969 | t12832 | 8 |
| 0.092125525039 | v3550 | 7 |
| 0.094968037145 | t12831 | 8 |
| 0.098597503787 | s954 | 6 |
| 0.099438180518 | o10_150681 | 10 |

**The witness**, rebuilt from my own survivor. One torus cusp, orientable, connected, degrees 5, 6 (eight times), 7, H1 = Z. A Krawczyk test in ball arithmetic proves edge equations, completeness and positive shapes. V = 10.0612490759056668659291979863, d* = 0.0881669881908693842828275565, V/v3 = 9.9131, so its complexity is exactly 10. SnapPy identifies it as o10_150682.

**The knots.** All 32 changed rows, not just ten (`geometry.py`). The PD codes equal KnotInfo's, the exterior is isometric to the certificate triangulation, and the volume is enclosed. Lower bounds by hand:

| knot | V | n | n v3 - V | complexity |
|---|---|---|---|---|
| 9_41 | 12.098936025991 | 12 | 0.080363 | 13 |
| 12n_237 | 13.110981300708 | 13 | 0.083260 | 14 |
| 12n_498 | 15.142297204129 | 15 | 0.081827 | 16 |
| 12a_629 | 21.234032527177 | 21 | 0.079741 | 22 |

Each deficit lies strictly between 0 and d*, so n tetrahedra are impossible, and a triangulation with n + 1 exists. The numbers are the minimal numbers of ideal tetrahedra of the complements. `previous.tsv` equals the published `knots.tsv`.

**Their programs, on a scratch copy.** `./verify`, `audit.py`, `crosscheck.py` and `Shortfall.lean` all pass with the stated counts.

**What Lean proves.** Only the counting step. For finite edge and tetrahedron types it *assumes* the degree sum, the incidence sums, the turn identities, R >= 1.047, the local support inequality per tetrahedron and total loss at most 0.088167. It concludes that all degrees are 6, or exactly one is 5, one is 7 and the rest are 6. The geometry, the 216 inequalities, the search, the witness and the knots are outside Lean. Axioms: propext, Classical.choice, Quot.sound. RESULT.md says this correctly.

**My corruptions.** 15 of 16 to the Python side were rejected: sign flip, short vector, non-integers, swapped records, a missing face map, descent rule off, higher cutoff, example not recognised, dropped move, swapped or altered PD, wrong signature, a false "exact" row, a removed row, a changed example. The accepted one moved a trial angle in a slot that the program recomputes from the others, so it changes nothing. Three Lean corruptions (larger budget, degree 8, no turn identity) all fail.

## Optional remarks

- The multipliers matter for termination. With a poor branching order my search does not finish, so say that `tree.txt` contains the branching choices because the search depends on them.
- The cutoff 0.088167 is only 1.2e-8 above d*. The same method reaches 0.0893 (see EXTENSION.md).
- "The reduction works beyond $`5\delta`$" is unreadable without the earlier paper. Say "beyond the constant 0.078 proved earlier".

## Not checked

- Novelty beyond PRIOR.md. The citation search there was incomplete, as it says.
- The earlier proof's octahedral knot construction in general. For the 32 changed rows SnapPy's isometry test replaces it.
- The 2,740 unchanged table rows, except by running the authors' replay.
- SnapPy, Regina, Arb and Lean themselves. The census minimality of tetrahedron numbers is taken from the census and is not used in the proof.
