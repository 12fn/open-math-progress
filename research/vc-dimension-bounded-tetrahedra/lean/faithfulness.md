# What the Lean theorems mean

The reference is [Kalmanovich and Kontorovich, arXiv:2612.18511v1, §1](https://arxiv.org/pdf/2612.18511#page=1)
and the tetrahedron discussion on [page 25](https://arxiv.org/pdf/2612.18511#page=25).
The proof works with the defining shattering property. No particular convention for
the supremum of an empty family of cardinalities is needed.

| Paper object | Lean object |
|---|---|
| Real three-space | `Tetra.E`, the product `ℝ × ℝ × ℝ`. Its product topology is the usual Euclidean topology. |
| Four vertices of a full-dimensional simplex | `v : Fin 4 → ℝ × ℝ × ℝ` and Mathlib's `AffineIndependent ℝ v`. Four affinely independent points in dimension three have full affine span. |
| Class $\mathcal P_{3,4}$ | Realizations are `convexHull ℝ (Set.range v)` with the preceding independence property. Such hulls are bounded. Conversely a three-dimensional polytope with at most four vertices must have four affinely independent vertices. |
| Sample $X$ and cardinality | A `Finset` with `X.card = m` in `Tetra.Statement m`. The proof uses the image of sixteen explicitly specified points, with injectivity proved from integer distinctness. |
| Any $Y\subseteq X$ | `∀ Y : Set (ℝ × ℝ × ℝ), Y ⊆ (X : Set _) → ...`. There is no exclusion of the two constant labelings. |
| Positive points in the interior, all others outside | `Y ⊆ interior (convexHull ℝ (range v))` and `(X : Set _) ∩ convexHull ℝ (range v) = Y`. The origin is also required to be interior. |
| Claimed lower bounds | `Tetra.sixteen : Statement 16` and `Tetra.fifteen : Statement 15` in [Result.lean](Result.lean). |

## Proof structure

* [Defs.lean](Defs.lean) defines the dot product, cross product and determinant and proves solvability of the three-row system over the reals by an explicit formula.
* [Geometry.lean](Geometry.lean) proves that positive signed minors and positive thresholds give exactly a tetrahedron. The affine map of weighted slacks is injective and fills the hyperplane of coordinate sum one. The inverse images of the coordinate vectors are affinely independent. Mathlib's standard simplex identity then identifies the intersection with their convex hull.
* [Perturb.lean](Perturb.lean) uses the right neighborhood of zero in the reals. A single positive parameter preserves the minor signs and makes all needed inequalities strict. Strict satisfaction implies membership in the topological interior.
* [Templates.lean](Templates.lean) proves that `valid p r` and `fits r s` suffice to realize labeling `s`. True means inside. Each face stores an integer normal, positive threshold and three point indices. All ties must lie among these indices, whose vectors must be independent. This suffices to prescribe the signed changes of every tie. The allowed positive labels require all initial inequalities weakly, and the allowed negative labels require some reversed weak inequality. These conditions suffice even without assuming the exact combinatorics of ties checked by the Python verifier.
* [Certificate.lean](Certificate.lean) gives integer points in text-certificate order. The generator translates hexadecimal indices to decimal, computes oriented normals and swaps the first two faces if needed to put the cofactor signs in positive order. The kernel checks the resulting data via `decide +kernel`. A tree of Boolean cases proves coverage of every labeling with no computational oracle. Neither correctness of the generator nor of the search program is a hypothesis.
* [Result.lean](Result.lean) converts the indexed result to shattering of a finite set and takes subsets for all smaller sizes.

The formal proof covers the real lower bound and common interior point. The rational realization argument, fixed-size numerical perturbation replay and the published upper bound are in [proof.md](../proof.md).

## Build and audit

From the project root, run `FC=~/lean/formal-conjectures ./run bash lean/check.sh`.
The wrapper selects Lean 4.33.1 through the local toolchain file and reads the
prebuilt Mathlib dependencies in FC. All intermediate object files go in this
directory. The script compares the generated certificate source byte for byte,
rebuilds each proof module, verifies the two printed dependency lists, and
requires rejection of a corrupted label by the kernel check.
