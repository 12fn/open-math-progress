# What the formal theorem means

The source is [Friedman's variable-size table, row 2](https://erich-friedman.github.io/packing/squRtri/). Its objective is the sum of the side lengths. The [related arXiv model, §6.1](https://arxiv.org/pdf/2605.04850#page=16) fixes a common inner circumradius. Here each piece has its own free size. See [the proof](../proof.md) for notation.

## Model

All names below are in namespace `Packing`.

* `Pt` is the real coordinate plane, with its usual product topology. `N` is squared Euclidean length, `dot` the Euclidean scalar product and `det` the signed determinant. The product topology is the Euclidean topology since open coordinate boxes are a neighborhood basis for both.
* `Square` has an arbitrary center `o`, arbitrary vector `e` with `N e = 1`, and arbitrary positive side `s`. In `Square.body` the coordinates of $p-o$ are its dot products with $e$ and $(-e_2,e_1)$. The latter is $\det(e,p-o)$. Each coordinate ranges over $[-s/2,s/2]$. These directions are orthonormal, so this is a closed Euclidean square of side $s$. Any square is obtained by taking a unit vector along one edge. Reversing the choice of the perpendicular does not change the set.
* `r` is $\sqrt3$. In `Upper.lean`, `triangle` uses normals `U,V,W` with common offset $r/6$. The inequalities are $y\ge-r/6$ and $y\le r/3\pm rx$ (both signs). Solving the pairs gives vertices $(\pm1/2,-r/6),(0,r/3)$ with all mutual distances one. This coordinate choice fixes only the container. Translating up by $r/6$ gives the coordinates in the Python certificate.
* `Packed A B` requires both full bodies to be subsets of this triangle and their topological interiors to be disjoint. Boundary contacts are allowed. There is no constraint on the relative angle, sizes, or positions. `Sep` is derived by `separate` in `Squares.lean` using Mathlib's geometric Hahn–Banach theorem and closure of the interior of a convex body. This takes the place of the shrinking argument in §2.
* `sums` is the set of $A.s+B.s$ over such pairs. The assertion `optimum : IsGreatest sums (18-10*Real.sqrt 3)` includes membership and the bound on **all** members.

## From the proof to the declarations

| Paper | Lean |
|---|---|
| §1 | `Geometry.lean` proves `Triple.diff`, `Triple.area`, `cap_full`. `Triple` means three unit vectors with zero sum. `Triple.frame` in `Squares.lean` preserves this in each square frame. `Square.extreme` and `Square.low` exhibit points giving the two projection values. `Walls.bound` sums the wall constraints. |
| §2 | `Upper.lean` has `equality_cut`, `ordered`, `sector`, `half`, `corner`, `sum_cost`. The ordering proof allows ties. The proof assumes the sum reaches or exceeds the candidate and derives the only possible cut. |
| §3 | `Box.lean` uses `span3` for the semisum of the three absolute differences. `center_aux`, `box_area`, `box_sq`, `fee_near` and `fee_far` give the two estimates. `fee` is $F$ in the local frame. The far estimate uses $L\le3/2$ directly. |
| §4 | `sharp` in `Box.lean` gives the scalar tradeoff. `equality_sides` and `upper` in `Upper.lean` give the side pair and bound. `Main.lean` constructs the horizontal pair with `stack`, proves `witness`, then `optimum`. |

The additional `equality_layout` says every packing reaching or exceeding $q+q^2$ has `Layout` in one order. The three normals belong to the container and are distinct by the unit and zero-sum conditions. The first square has a coordinate axis along the separating normal and contacts all three walls. The second is aligned to one of the three wall directions and contacts the two remaining walls and the translated cut. The contact equations use `top`, the center projection plus the half-width. The geometric uniqueness for a chosen supporting wall and the converse for every choice of wall are explained in the paper. Lean verifies attainment with one explicit pair. The independent certificate checks each of the three choices for the small square after the large square's base is fixed.

Run `FC=~/lean/formal-conjectures ./lean/check.sh` from the task root. It rebuilds all local modules and checks the three axiom reports. The only dependencies reported are `propext`, `Classical.choice`, `Quot.sound`.
