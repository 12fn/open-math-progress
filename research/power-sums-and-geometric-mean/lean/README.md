# The Lean proof

[PowerSumGeom.lean](PowerSumGeom.lean) proves the theorem of the [page](../README.md) in Lean 4 with Mathlib. The proof follows [PROOF.md](../PROOF.md).

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

| Theorem | Statement |
|---|---|
| `G_le_H_iff` | Let n ≥ 3, p ≠ 0, 1. Then G ≤ H_p for all positive t if and only if p ≥ n/(n − 1). |
| `H_le_G_iff` | Let n ≥ 3, p ≠ 0, 1. Then H_p ≤ G for all positive t if and only if p < 0. |
| `G_lt_H` | Let n ≥ 3 and p ≥ n/(n − 1). Then G < H_p if the t_i are not all equal. |
| `H_lt_G` | Let p < 0. Then H_p < G if the t_i are not all equal (any n). |
| `eq_of_const` | G = H_p if all t_i are equal. |
| `exists_H_lt_G` | Let n ≥ 2, 0 < p < n/(n − 1), p ≠ 1. Then some positive t has H_p < G. |
| `exists_G_lt_H` | Let n ≥ 3, p > 0, p ≠ 1. Then some positive t has G < H_p. |
| `conjecture_false` | Let n ≥ 3 and 1 < p < n/(n − 1). Then p ≤ n^(p−1), but some positive t has H_p < G. |
| `example_neg` | For t = (1, 1, 2), H₋₁ = 32/27, and this is less than G. |

## Definitions

* The numbers t_i are a function `t : ι → ℝ` on a finite type `ι`, and n is the number of elements of `ι`.
* `G t` is (∏ t_i)^(1/n).
* `Q p t` is ((Σ t_i)^p − Σ t_i^p)/(n^p − n), and `H p t` is `Q p t` to the power 1/p. All powers are real powers (`Real.rpow`).

## Not in the file

* The case n = 2 for 0 < p ≤ 2 (section 7 of [PROOF.md](../PROOF.md)).
* The remarks of section 8: nearly equal numbers, and the limits p → 0 and p → 1.
* The number p₀.
* The numerical examples other than t = (1, 1, 2).

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib v4.33.1 (commit `0df444a360eaa60ab8c11dca51a86af692955474`). The check takes a few seconds and ends with `LEAN CHECK PASSED`.

The Lean proof was written by a Claude model (Anthropic). No human expert has checked it.
