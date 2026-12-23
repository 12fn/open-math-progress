# What the Lean file states, and how it maps to the page

`LayerAlgebra.lean` was checked with Lean 4.33.1 and Mathlib. It uses only the axioms `propext`, `Classical.choice` and `Quot.sound`, and no `sorry`.

| Lean | Place in proof.md | Notes |
|---|---|---|
| `kernel_of_nonneg` | kernel lemma, Section 5 | `B` is Q at one point of S, `U` the open timelike cone |
| `zero_of_open` | algebraic step of Lemma 1 | `B` is the sum of the two extrinsic curvatures at one point of S |
| `Q` (definition) | trace-reversed layer stress, D = 4, orthonormal frame, diagonal stress | Q(u,u) = S(u,u) + (S/2)(u0² - u1² - u2²), as in the 2016 paper |
| `sec_iff` | SEC is equivalent to σ+P₁+P₂ ≥ 0, σ+P₁ ≥ 0, σ+P₂ ≥ 0 | matches the formulas for disks in the 2016 paper |
| `sec_strict` | SEC is strict if σ+P₁+P₂ > 0 and the other two are nonnegative | |
| `zero_of_equality_moving` | equality for a vector moving along both axes forces zero stress | not used in the proofs |

**Not formalised:** manifolds, geodesics, the junction condition, Theorems 1 to 8, and Theorems A and B. Lean checks linear algebra only. It is not a formal proof of any stability result.
