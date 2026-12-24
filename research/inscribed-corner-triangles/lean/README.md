# The Lean proof

[InscribedTriangle.lean](InscribedTriangle.lean) proves in Lean 4 with Mathlib **Theorem 1** of the page: if i, j and i + j are all different from 0, then every triangle with three different sides has minimal configurations for FⁱUʲ, as near to the midpoints as one likes. It also states the conjecture of C. Schütz (2005) and proves that both directions are false.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## The statement

Whoever wants to know what is proved has to read the following definitions, and the statements of `minimal_configuration_near_midpoints` and `conjecture_false`. Everything else is from Mathlib.

| In Lean | Meaning |
|---|---|
| `Plane` | The Euclidean plane, `EuclideanSpace ℝ (Fin 2)` |
| `AffineIndependent ℝ ![A, B, C]` | A, B, C are not on one line |
| `val μ P Q R` | The value of μ for the three side lengths of the triangle PQR |
| `Symmetric3 μ` | μ does not depend on the order of the three sides |
| `IsMinimalConfiguration μ A B C X Y Z` | X, Y, Z lie inside the sides BC, CA, AB, and μ(XYZ) is smaller than μ(AZY), μ(BXZ) and μ(CYX) |
| `area`, `perimeter` | Heron's formula, and the sum of the sides. `area_eq` checks Heron's formula against the usual determinant |
| `powerProduct i j` | FⁱUʲ with real exponents |
| `HasMinimalConfiguration μ` | Some triangle has a μ-minimal configuration |
| `HasLocalMinimum μ` | For some triangle ABC, the value μ(A'BC) has a local minimum at a point A' inside the side CA |
| `HasStrictLocalMinimum μ` | The same with a strict local minimum |
| `IncreasesOnSide μ` | In every triangle, μ(A'BC) increases strictly while A' moves from C to A. The end A is included |

The conjecture says that `HasMinimalConfiguration μ` and `HasLocalMinimum μ` are equivalent for every symmetric μ. This is the reading of the page: "exists" means for some triangle.

## The theorems

| Theorem | Statement |
|---|---|
| `minimal_configuration_near_midpoints` | **Theorem 1**, for all triangles with three different sides, all real i, j with i, j, i + j ≠ 0, and every distance ε > 0 from the midpoints |
| `no_speeds` | Why F, U and the inradius are exceptions: if i = 0, j = 0 or i + j = 0, then the three first-order changes at the midpoints are never all positive |
| `powerProduct_increases` | FⁱUʲ increases on the side if i > 0 and i + j > 0 |
| `powerProduct_counterexample` | So for i > 0, i + j > 0, j ≠ 0 there is a minimal configuration, but no local minimum |
| `equilateral_thirteen` | The equilateral triangle with the side 13, divided 8 : 5. The inner triangle has the sides 7, 7, 7 and each corner has 5, 7, 8 |
| `longestPlus_counterexample` | So the longest side plus ε times the perimeter, 0 < ε < 1, has a minimal configuration, but no local minimum. The case ε = 1/2 is the example of the page |
| `shortest_counterexample` | The shortest side has a strict local minimum, but no minimal configuration in any triangle |
| `conjecture_false` | Both directions of the conjecture are false |
| `area_no_minimal_configuration` | The classic fact that the area has no minimal configuration |

## Where the proof differs from the page

* **The determinant** (`exists_speeds`) is computed directly in a, b, c, without κ, λ, τ. It is −16 i j (i + j)(a − b)(b − c)(c − a)/(abc), which is 8D in the page.
* **No local minimum** (`powerProduct_increases`). The page uses that F, U and the inradius are monotone for all nested triangles. The file proves only what the conjecture needs, for the triangles A'BC. The area is proportional to A'C. The perimeter does not decrease, and it grows at most in proportion to A'C, by the triangle inequality.
* **The area.** Let I be the inner area as a part of the whole, and α, β, γ the corners. Then I = P + Q and αβγ = PQ for two positive numbers P, Q, so 4αβγ ≤ I². This is impossible if α, β, γ are all larger than I, because α + β + γ = 1 − I.

## Not in the file

The classic facts for the perimeter and the inradius. The file has only the first-order statement `no_speeds` for them. Also not included: the corollary in Section 4, the remark on negative powers, the general tests in Section 5, the isosceles triangles in Section 6, and the examples with coordinates for FU and for the other measures.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes less than a minute and ends with `LEAN CHECK PASSED`.
