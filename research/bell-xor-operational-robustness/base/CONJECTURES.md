# Patterns and evidence

No conjecture is needed for either classification in [TARGET.md](TARGET.md). The following are proved in this directory for the stated scope.

* **Numerical screen resolved.** The 14 robust candidates all pass. Row 383 alone is exact but fails second-order robustness. Evidence is the complete [proof](proof.md), [finite verification](verify.py) and [Walsh check](walsh.py).
* **Five-slot invariance.** The maximum count, action of simultaneous conjugation and full Hessian rank are preserved by the signed maps. A physical-axis obstruction can depend on which of the five slots is omitted. Evidence is proof §1 and the two families 24/383 and 300/317/318. In particular a common quantum value is insufficient to infer self-testing.
* **Symmetric equality.** For a real multilinear form on two-dimensional unit vectors with disjoint symmetric blocks and nonzero maximum, every connected component of the projective absolute maximum set meets the block diagonal. Evidence is the equalization path and strict convexity in proof §2. The trace test applies even at a singular Hessian.
* **Finite maximum sets.** Among these 39 rows, 18 have two maxima, 10 have four, and 11 have infinitely many. In every finite case a single witness generates the entire set under the signed five-slot stabilizers. Evidence is the completeness proofs in [proof.md](proof.md) and [geometry.md](geometry.md), together with [exhaustive stabilizer evaluation](stabilizers.py).
* **Degeneracy.** The full Hessian rank is constant over the maxima of each row. The nullity equals the dimension of the maximum set except in 24 and 383, where the set is discrete and the nullity is one. Evidence is the component and rank arguments in the proof and supplement. The quartic loss in 383 gives a sharp angle-distance exponent of one quarter by proof §7.

The orbit counts and degeneracy patterns are claims for four parties. No extrapolation of the table to more parties or claim of a sharp strategy-distance exponent follows here.
