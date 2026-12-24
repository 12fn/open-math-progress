# The Lean proof

[ZeroDiagonalSpread.lean](ZeroDiagonalSpread.lean) proves in Lean 4 with Mathlib Theorem 1 and Theorem 2 of [PROOF.md](../PROOF.md).

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

| Theorem | Statement |
|---|---|
| `lower_bound` | 2/(1+√n) ≤ s(A)/r(A) for every nonnegative real n × n matrix A with a zero on the diagonal, n ≥ 2 and r(A) > 0. The eigenvalues may be complex. |
| `lower_bound_corner` | n/(m + √(m(n−1)(n−m))) ≤ s(A)/r(A) for some m with 1 ≤ m ≤ n−1. This is s(A)/r(A) ≥ 1/D_n. |
| `k_two`, `k_three`, `k_four`, `k_five` | k_2 = 1, k_3 = 3/4, k_4 = 2/3, k_5 = 5/8, and in each case the infimum is reached. |
| `radius_mem` | The spectral radius of a nonnegative matrix is an eigenvalue. This part of the theorem of Perron and Frobenius is proved in the file. |

## Definitions

* `eigs A` is the set of the complex eigenvalues of the real matrix A.
* `radius A` is the largest modulus of an eigenvalue, `spread A` the largest distance between two eigenvalues (the diameter of the set).
* `quotients n` is the set of all numbers s(A)/r(A) for nonnegative n × n matrices A with a zero somewhere on the diagonal and r(A) > 0. `k n` is its infimum.

## Not in the file

Kingman's constants (Section 4), the strict inequality for n ≥ 6 (Section 5), and the matrices for n = 7, 8, 11 (Section 6). The last ones are checked with exact fractions by [check.py](../check.py).

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib v4.33.1. The check takes a few seconds and ends with `LEAN CHECK PASSED`.

The Lean proof was written by a Claude model (Anthropic). Another AI session compared the definitions and the statements with the page and with the paper of 2021.
