# The Lean proof

[SimplexInBall.lean](SimplexInBall.lean) proves in Lean 4 with Mathlib the **Theorem** of [PROOF.md](../PROOF.md), Section 1, for every dimension n ≥ 2. The proof is the one of Sections 2 to 4.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## The statements

Whoever wants to know what is proved has to read the statements of the theorems and compare them with the page.

| In Lean | Meaning |
|---|---|
| `E n` | ℝⁿ with the usual distance (`EuclideanSpace ℝ (Fin n)`) |
| `s : Affine.Simplex ℝ (E n) n` | A simplex that is not flat, with the vertices `s.points 0`, …, `s.points n` |
| `facet s i` | The hyperplane through all vertices except `s.points i` |
| `reflection (facet s i) x` | The mirror image of `x` in this hyperplane |
| `orthogonalProjection (facet s i) c` | The foot of the perpendicular from `c` |
| `hB` | All vertices lie in the closed ball with centre `c` and radius `R`. Then the whole simplex does |
| `convexHull ℝ (Set.range s.points)` | The simplex as a set |
| `s.circumradius` | The radius of the sphere through all vertices |
| `Function.update s.points i x` | The vertices, with the i-th one replaced by `x` |

| Theorem | Statement |
|---|---|
| `exists_dist_reflection_sq_le` | Part (a) with the constant 4/n², for n ≥ 1 |
| `exists_reflection_mem` | Statement 2 of Vince |
| `exists_forall_reflection_mem` | Statement 3 |
| `feet_mem_closedBall` | Part (c), for every ball that contains the simplex |
| `two_mul_minRadius_feet_le` | Statement 1: if `r` is at most the radius of every ball that contains the feet, then 2r ≤ R. Take for `r` the smallest radius for the feet, and for `c` and `R` the smallest ball around the simplex |
| `circumradius_le_replace` | Statement 4, for `x` in the interior of the simplex. The theorem also says that the new simplex is not flat |

## Not in the file

The remark on points `x` on the boundary in statement 4 (end of Section 4), the examples for the best constants (Section 5) and the step from Egan's inequality (Section 6).

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes less than a minute and ends with `LEAN CHECK PASSED`.
