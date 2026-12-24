# The Lean proof

[SymmetrizedChebyshev.lean](SymmetrizedChebyshev.lean) proves in Lean 4 with Mathlib the whole **Theorem** of the page, for all numbers of variables, and the corollary for the first kind.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## The statement

Whoever wants to know what is proved has to read the last section of the file: the definitions `x`, `xinv`, `arg`, `Rn`, `Sn` and the theorems. Everything else in the statements is from Mathlib.

| In Lean | Meaning |
|---|---|
| `Laurent k` | Laurent polynomials in k variables with real coefficients: `AddMonoidAlgebra ℝ (Fin k → ℤ)` |
| `f.coeff e` | The coefficient of x₁^(e₁) ⋯ x_k^(e_k) in f |
| `x i`, `xinv i` | The variable x_i and its inverse; `x_mul_xinv` says that the product is 1 |
| `arg k c` | (c/(2k)) Σ (x_i + 1/x_i) |
| `Rn k c n`, `Sn k c n` | T_n and U_n of Mathlib (`Polynomial.Chebyshev`) at `arg k c` |

## The theorems

| Theorem | Statement |
|---|---|
| `Rn_nonneg_iff` | For k ≥ 1 and real c: all coefficients of all R_n are ≥ 0 if and only if √k ≤ c |
| `Sn_nonneg_iff` | For k ≥ 2 and real c: all coefficients of all S_n are ≥ 0 if and only if √(k/2) ≤ c |
| `Sn_nonneg_iff_one` | For k = 1 the condition for S_n is 1 ≤ c |
| `R_two_const`, `S_two_const` | The constant coefficients of R_2 and S_2 are c²/k − 1 and 2c²/k − 1 |
| `power_not_enough` | For all real A and ε < 1/2, and all large k, the constant coefficient of R_2 at c = A k^ε is negative |

## How the proof goes

It follows the page, with these differences.

* **A general cone.** The positive series are treated over any commutative ring with a set of "nonnegative" elements that is closed under sums and products (`PP`). `mem_of_rec` is the induction used everywhere.
* **Two variables** (`goodU_two`). The coefficients K(i, j) K(j, i) are checked against the recursion (`c2_rec`), without the matrices of the page. `kr_symm` is the symmetry of the Krawtchouk numbers.
* **Three variables** (`three_core`, `three_final`). These are the steps 2, 3 and 4 of Section 6. The series η is defined by its recursion (`etaC`).

## Not in the file

The remarks in Section 8 of [PROOF.md](../PROOF.md), in particular the one on cyclically reduced words.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes less than a minute and ends with `LEAN CHECK PASSED`.
