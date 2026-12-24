# The Lean proof

[InverseBandNorm.lean](InverseBandNorm.lean) proves in Lean 4 with Mathlib Theorems 1, 2 and 3 of the page, for real matrices. So the conjecture is false in the reading of the page, and the exponent 5/4 is the best one.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## The statements

Whoever wants to know what is proved has to read the theorems in the second table and these three definitions at the top of the file. Everything else in the statements is from Mathlib.

| In Lean | Meaning |
|---|---|
| `rowNorm A` | ‖A‖_∞, the largest value of `∑ j, \|A i j\|` over the rows i |
| `specNorm A` | ‖A‖₂, the norm of A as an operator on `EuclideanSpace ℝ (Fin n)` |
| `Tridiagonal A` | `A i j = 0` if i and j differ by more than 1 |
| `A.PosDef` | A is symmetric and positive definite (Mathlib) |
| `A⁻¹` | The inverse matrix (Mathlib) |

| Theorem | Statement |
|---|---|
| `no_constant` | For every C there is a tridiagonal positive definite A with C ‖A⁻¹‖₂ < ‖A⁻¹‖_∞ |
| `exponent` | For all real C, α and β < 5/4 there is a tridiagonal positive definite A with C ‖A‖₂^α ‖A⁻¹‖₂^β < ‖A⁻¹‖_∞ |
| `exponent_normalized` | For all real C and β < 5/4 there is one with ‖A‖₂ = 1 and C ‖A⁻¹‖₂^β < ‖A⁻¹‖_∞ (Theorem 2) |
| `isLUB_tridiagonal` | For n ≥ 1, (1 + √n)/2 is the least upper bound of ‖A⁻¹‖_∞ / ‖A⁻¹‖₂ over the tridiagonal positive definite n × n matrices (Theorem 1) |
| `isLUB_posDef` | The same over all positive definite n × n matrices |
| `demko` | ‖A⁻¹‖_∞ ≤ 2 √k ‖A‖₂^(1/4) ‖A⁻¹‖₂^(5/4) (Theorem 3). In place of the distance d(i, j) any numbers `d i j` are allowed with `d i i = 0`, a change of at most 1 along non-zero entries, and at most km indices j with `d i j ≤ m` for every m ≥ 1 |
| `demko_tridiagonal` | The case of tridiagonal matrices, with k = 3 |

## How the proof goes

It follows the page, with these differences.

* The matrix `A L s e` has the size L + 1 and is written as `Bᵀ * B + e • 1`, where the rows of `B` are the forms in the squares.
* `lower` is Lemma 2, with the same vector u. `rowNorm_le_of_posSemidef` is Lemma 1, also for semidefinite matrices.
* `comm_sq_le` is Step 1 of Section 6 for two real vectors in place of one complex vector. `weighted` is Step 2. It uses no square root of A.
* `sum_weights` is the summation by parts of Step 4, for finite sums.

## Not in the file

The strict inequality in Lemma 1, the constants 1/2 and 2.52 for tridiagonal matrices, Section 7 of [PROOF.md](../PROOF.md), the example with five rows, and complex matrices.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes less than a minute and ends with `LEAN CHECK PASSED`.
