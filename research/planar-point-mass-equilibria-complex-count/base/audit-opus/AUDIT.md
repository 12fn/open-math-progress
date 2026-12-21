# Referee audit (Opus): celestial mixed volume, Conjecture 1 of arXiv:2106.11416

**Verdict: SOUND** (minor gaps listed below, none affecting the main identity).

Claim: for every n ≥ 1 the BKK mixed volume of the formal supports of system (11) equals
(9n²+n+2)·2^{n−1}.

## What I did

1. Read README.md, proof.md, lean/faithfulness.md and lean/Statement.lean line by line, and
   re-derived the closing arithmetic of both proofs.
2. Wrote an independent checker (`mv_check.py`, numpy/scipy). It does not share code with
   `checks/`. Supports are built straight from the monomials of (11) in difference coordinates
   (a_i = x−x_i, b_i = y−y_i, w_i = 1/r_i, pivot i = 0). It uses two independent methods:
   * **Random generic lifting + brute-force mixed-cell enumeration.** It takes every tuple of one
     edge per row, solves for the slope, checks strict lower-face conditions and sums |det|. Two
     random seeds were run per n.
   * **The polarization formula** Σ_T (−1)^{d−|T|} vol(Σ_{j∈T} P_j), with Qhull volumes of the
     explicit Minkowski sums. This is the same normalization as Lean's `mv`, with no division by d!.

   | n | formula | mixed cells (seed 0 / seed 1) | polarization |
   |---|---:|---:|---:|
   | 1 | 12 | 12 / 12 | 12 |
   | 2 | 80 | 80 / 80 | 80 |
   | 3 | 344 | 344 / 344 | — (9-D hulls too slow) |
   | 4 | 1200 | 1200 / 1200 | — |

   The two methods agree, so the normalization is BKK (MV(P,…,P) = d!·vol P) and it matches the
   conjecture's sequence 12, 80, 344, 1200, …
3. Built the Lean development from a copy in `audit-opus/build/`, using their `verify.sh` under
   `systemd-run MemoryMax=6G` and `taskset 0-3`. The clean build took 50 s and printed
   `'Cel.conjecture_one' depends on axioms: [propext, Classical.choice, Quot.sound]`. Grep found no
   `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by`, `extern`, `set_option` or `#eval`.
   The build log and objects were deleted afterwards.

## Faithfulness of the statement

* `theorem conjecture_one (n : ℕ) [NeZero n] : mv (paper (Fin n)) = (9*n^2+n+2)*2^(n-1)`. This is
  the **general-n** identity, not a finite range. The only hypothesis is n ≠ 0.
* `paper` lists exactly the supports used in my own code, the formal supports with constants:
  * force rows {0, a_p, a_j w_j³ (all j)} and the b analogue;
  * difference rows {0, a_p, a_i} and {0, b_p, b_i};
  * distance rows {0, a_i²w_i², b_i²w_i²}.

  `mv` is the polarization in product Lebesgue measure (`volume.real`) over Minkowski sums of convex
  hulls. That is the standard BKK mixed volume. The pivot relabelling is a coordinate permutation,
  so it preserves volume.
* The statement does not depend on any lifting data. `paper_eq` proves that the internal lifted
  system projects onto `paper`.

## Issues

| # | Location | Severity | Issue |
|---|---|---|---|
| 1 | README.md / proof.md "Statement" (the reading of system (11)) | Low (interpretive) | I had no network access to the PDF, so I could not compare the printed system (11) with the quoted monomial table character by character. I reconstructed the supports independently from the physics (centrifugal force = Σ mᵢ·(difference)·wᵢ³, distances wᵢ²(aᵢ²+bᵢ²)=1, linear difference rows), and they agree with the table. Mixed volumes of these supports reproduce 12, 80, 344, 1200, the values the paper reports for n ≤ 50. A different reading of (11) would be unlikely to match that sequence. Someone with the PDF open should still compare (11) with the table on proof.md lines 11–17. |
| 2 | proof.md Part I, "Counting rule" paragraph | Low | The proof of the lifting rule (the polytope volume polynomial and the coherent-subdivision argument) is compressed to one dense paragraph. It is standard (Huber–Sturmfels), and Lean formalizes it independently (`Lower`, `Dissect`, `Rule`), so the paper write-up does not carry the weight. |
| 3 | proof.md Part II (Bézout/Bernshtein) | Low | Part II is a sketch. The genericity claims ("generically no three lines concur", invertibility of the 2×2 local matrices, the lift counts at infinity 2n·2^{n−1}) are asserted, not checked in detail. The arithmetic does close: 2^n(3n+1)² − 2^n(n + 9·C(n,2) + 9n) = 2^{n−1}(9n²+n+2). Lean does not cover Part II, so call it corroboration, not a second rigorous proof. |
| 4 | proof.md "The real-count consequence" | Low–Medium | N(n) ≤ MV (dropping the paper's +1) depends on rotation-invariance, on combining coincident centers, on a finiteness argument (with Zhou cited for ≥ 2 centers; the one-center case is argued briefly), and on Bernshtein's bound for isolated torus roots of specialized coefficients. These steps look right but are paper-only and terse. The real-count bound is not part of Conjecture 1. Present it as a corollary that needs its own referee pass before anyone states it as an improvement. |
| 5 | README.md "Resource exception" | Info | The authors disclose that a `leanchecker --help` process escaped the 4-core scope. No result depends on it. |
| 6 | Lean build hygiene | Info | `lean/verify.sh` writes `.olean` files into `lean/` in the source tree. I ran it on a copy. That is harmless, but anyone re-verifying in place gets build artifacts in the repo. |

## Bottom line

The identity is proved for all n in Lean. The statement is faithful: formal supports, BKK
normalization, no finite-range restriction, standard axioms only. Two independent numerical
methods confirm the formula for n = 1–4. Part II and the real-count corollary are weaker paper
sketches and should be labelled that way.
