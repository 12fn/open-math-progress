# The Lean proof

[SquaredDiagonals.lean](SquaredDiagonals.lean) proves in Lean 4 with Mathlib the whole **Theorem** of [PROOF.md](../PROOF.md): the inequality, the case of equality, and that 2/3 is the best constant for every n ≥ 4.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## The definitions

Whoever wants to know what is proved has to read these definitions. The vertices are numbered from 0 to n − 1, and `i + 1` is taken modulo n.

| In Lean | Meaning |
|---|---|
| `Plane` | `EuclideanSpace ℝ (Fin 2)`, so `dist` is the usual distance |
| `orient A B C` | (B − A) × (C − A), twice the signed area of the triangle. It is positive exactly if A, B, C is a left turn |
| `StrictlyConvexPolygon P` | For all i < j < k, `orient (P i) (P j) (P k)` is positive. So P 0, P 1, … are the corners of a convex polygon in counterclockwise order, and no three of them lie on a line |
| `ConvexPolygon P` | P is in the closure of the set of strictly convex polygons with n vertices. So P is a limit of such polygons |
| `diagonals n` | The pairs i < j that are not neighbours in the cycle |
| `meanSqSide P` | The sum of `dist (P i) (P (i + 1)) ^ 2` over all i, divided by n |
| `meanSqDiagonal P` | The sum of `dist (P i) (P j) ^ 2` over the diagonals, divided by the number of diagonals |

Only counterclockwise polygons are in these definitions. A clockwise polygon becomes counterclockwise if the order of the vertices is reversed, and all lengths stay the same.

Why a limit, and not "no right turn P i, P j, P k"? The points A, B, A, B make no right turn, but they are not a convex polygon, and the theorem is false for them.

## The theorems

| Theorem | Statement |
|---|---|
| `two_thirds_le` | n ≥ 4, P convex: 2/3 · `meanSqSide P` ≤ `meanSqDiagonal P` |
| `pairs_ge` | n ≥ 3, P convex: the sum over all pairs is at least n/3 times the sum over the sides |
| `eq_iff` | n ≥ 4, P convex, not all vertices equal: equality holds in `two_thirds_le` if and only if there is an a such that every vertex other than P a and P (a + 1) is the midpoint of these two |
| `pairs_eq_iff` | n ≥ 4, P convex, not all vertices equal: equality holds in `pairs_ge` for the same polygons |
| `convex_of_flat` | All polygons of this shape are convex |
| `two_thirds_lt` | n ≥ 4, P strictly convex: the inequality is strict |
| `isLeast_ratio` | n ≥ 4: 2/3 is the minimum of the quotient for convex polygons, not all vertices equal |
| `isGLB_ratio` | n ≥ 4: 2/3 is the infimum of the quotient for strictly convex polygons |
| `card_diagonals` | There are n(n − 3)/2 diagonals |

## Differences to the page

The proof follows PROOF.md, with small changes. Lemma 1 comes from an identity between the four signed areas instead of a crossing point (`StrictlyConvexPolygon.fourPoint`). Every direction is allowed as a pair of numbers u, v, not only unit vectors. In the equality case for the means (`eq_iff`), the quantity Φ of Section 4 is a quadratic form in u and v that is never negative and vanishes on both axes, so it is 0 (`defect_form`).

## Not in the file

The separate proof for four vertices (Section 7) and the remarks (Section 8).

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes about ten seconds and ends with `LEAN CHECK PASSED`.
