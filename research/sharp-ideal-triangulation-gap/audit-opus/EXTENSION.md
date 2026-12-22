# Two results beyond the paper

> *Added for publication: this is the first version, by the first AI referee, kept as it was read. A second AI referee checked it, confirmed the results and asked for corrections to the proof ([report](../audit-second/AUDIT.md)). **The corrected version is [extension.md](../extension.md).** "The paper" means the main result of this folder ([README.md](../README.md), [proof.md](../proof.md)). The import line of `ext_orient.py` was adapted to the published file names.*

Written by the referee (an AI model). Computer-assisted, no external review. No novelty search was made for these statements.

Let c(M) be the least number of ideal tetrahedra of a connected cusped finite-volume hyperbolic 3-manifold M, and d(M) = c(M) v3 - V(M).

**Theorem A (orientable, next value).** If M is orientable and d(M) <= 0.0893, then d(M) is 0, d* = 0.0881669881908..., or

    d2 = 16 v3 - V = 0.0892245219296136406415...,   V = 16.1498411806248443596977...

The value d2 is attained by exactly three manifolds up to isometry, each with two cusps and exactly one triangulation of 16 tetrahedra.

**Theorem B (orientation not assumed).** If d(M) <= 0.0869, then d(M) is 0 or

    d(N) = 17 v3 - V(N) = 0.0868450484739493013032...,   V(N) = 17.1671622604901623240571...

where N is one nonorientable manifold with three Klein bottle cusps and H1 = Z + 2 Z_2. So the sharp positive gap over all cusped hyperbolic 3-manifolds is 0.08684504847..., smaller than the orientable one, and N alone attains it.

Signatures (Regina):

    A  qLvLPLMALMQkcfhekjjkjlnonopoplluuaaaaqarrsrqfn    H1 = 2Z
       qLvLALMPLPQkcghfjjkjkmmpoonpphuphhehadlgibbrxa    H1 = 2Z + Z_3
       qLvLvQzAzQQkaefhhiljopnopnopnjxwgkaliaattetixi    H1 = 2Z
    B  rLvLPQLLvPQQcaefefhiklnpmqnopqqjxedekafufbskoqoki

**Corollary.** c(10_32) = 13 and c(12n_783) = 19. Their deficits from n = 12 and n = 18 are 0.0883624049839 and 0.0891403600624. Both lie strictly between d* and d2, so n tetrahedra are impossible, and the earlier table has triangulations with n + 1. With the 21 rows of the paper this gives 409 exact values of 2,772.

## Proof

1. *Reduction.* If a triangulation T has m tetrahedra and D(T) = m v3 - V <= 0.0893, section 2 of proof.md applies. For nonorientable M, lift to the orientation double cover. The lifted deficit is 2D <= 0.1738 < v3, so all lifted straight tetrahedra are positive. Their angles are invariant under the deck transformation, descend to T, and sum to 2 pi at each edge. Euler characteristic zero of the cusp links gives m edges. The support inequality is local, so the charge applies to T itself: D(T) >= 0.044958 S. Hence S >= 2 gives D(T) >= 0.0899, and S <= 1. Only one edge of degree 5 and one of degree 7 remain.
2. *Rules for partial tables.* The exterior allowance and the descent rule in section 4 of proof.md count ports on facets. Neither uses parity of the face maps. For general face maps one extra exclusion is needed: an edge circuit must not return with its ends exchanged.
3. *Search.* Exhaustive enumeration gives one closed table in the class of B at 0.0869. At 0.0893 with orientation-reversing face maps it gives four: the example of the paper and the three above.
4. *Geometry.* For each survivor a Krawczyk test in ball arithmetic proves a complete structure with all shapes positive (for N, on its double cover). This gives the volumes. Since D < v3, V/v3 > m - 1, so these triangulations are minimal.
5. *Three different manifolds.* The multisets of (H1, number of cusps) over their double covers differ pairwise.
6. *Exactly equal volumes.* All three 16-tetrahedron manifolds use the same seven shapes with multiplicities 4, 4, 2, 2, 2, 1, 1 (one manifold with orientation reversed). Written in seven unknown shapes, their 60 logarithmic edge and cusp equations have rational rank 7, constants included. A Krawczyk test gives a common zero of seven independent ones, so it solves all 60 (`samevolume.py`). The equality is exact, not just to 25 digits.

## How it was checked

| class, cutoff | engine | five-stars / codes | states | survivors |
|---|---|---|---|---|
| orientable, 0.0893 | mine, two branching orders | 141 / 15 | 44,036 and 35,604 | 4 |
| orientable, 0.0893 | the paper's exact engine at the new cutoff | 141 / 15 | 513,803 | the same 4 |
| all face maps, 0.0869 | mine, two branching orders | 261 / 24 | 16,038 and 15,074 | 1 |
| all face maps, 0.0869 | the paper's exact engine, all 24 face maps, new star generator | 261 / 24 after removing reversed edges | 174,446 | the same 1 |

My engine searches in double precision. All its distinct pruning inequalities were then proved in Arb. The paper's engine uses integer intervals throughout. The two share the rules of section 4 but no code.

Files: `enumerate.cpp`, `enumerate.log`, `leafcheck.py`, `leafcheck.log`, `cert-*.txt.xz`, `ext_orient.py`, `ext_nonor.py`, `ext-second-engine.log`, `extgeom.py`, `extgeom.log`, `distinguish.py`, `distinguish.log`, `samevolume.py`, `samevolume.log`, `extknots.py`, `extknots.log`. Build with `g++ -O2 -std=c++17 enumerate.cpp -o enumerate`. The two `ext_*.py` files run inside a copy of the paper's folder with `surv.json` and `surv17.json` beside them, arguments `89300` and `86900`.

## Limits

The cutoffs are where my searches stopped being finite, not natural constants. At 0.0894 the orientable tree reached a 40-tetrahedron guard on thousands of branches. In the general class, branches start to run away near 0.08698. I do not know whether deficits accumulate there. A sharp gap *restricted to nonorientable manifolds* is the same number, since N is nonorientable.
