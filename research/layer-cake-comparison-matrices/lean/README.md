# The Lean proof

[LayerCake.lean](LayerCake.lean) proves Hypothesis 6 in Lean 4 with Mathlib, for all even n ≥ 4 and all real x > 1: both bounds, strictly, and the growth in x and in n. It follows Sections 1 to 5 of [PROOF.md](../PROOF.md).

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

| Theorem | Statement (n ≥ 4 even, x > 1) |
|---|---|
| `existsUnique_perron` | LPC(x, n) has exactly one eigenvalue with a positive eigenvector. |
| `perron_largest` | No complex eigenvalue has a larger modulus (this holds for every n). |
| `hypothesis6_bounds` | 1 + 2rR/(r + R) < λ < 1 + √(rR), with r and R as in (13) of the paper. |
| `hypothesis6_mono_x` | If x < x′ then λ(x, n) < λ(x′, n). |
| `hypothesis6_mono_n` | If n < n′ are even then λ(x, n) < λ(x, n′). |
| `perron_eqn` | m = λ − 1 + c satisfies m(nc − m) = c s T_n(s/m). |
| `isPerron_of_eqn` | Every solution m > c of the equation gives a positive eigenvector (the explicit one). |
| `T_eq_tanh` | T_n(ρ) = tanh(n artanh ρ) for 0 < ρ < 1. |

## Definitions

* `LPC x n` is the matrix of the paper. The rows and columns are numbered from 0. The case n = 4, x = 2 is written out as an example in the file.
* `IsPerron A l` says that A has an eigenvector with positive entries for the eigenvalue l. By the first two theorems this is the Perron root.
* `rad` and `Rad` are r and R in (13). `T` is the rational function T_n.
* `vec` is the eigenvector of Section 2.

## Not in the file

The bounds for the consistency index (Section 6 of PROOF.md), the comparison with odd orders, and the comparison with other matrices.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib v4.33.1. The check takes less than a minute and ends with `LEAN CHECK PASSED`.

The Lean proof was written by a Claude model (Anthropic). Another AI session, the referee of 24 December 2026, compared every definition and the main statements with the paper and compiled the file. No human expert has done so.
