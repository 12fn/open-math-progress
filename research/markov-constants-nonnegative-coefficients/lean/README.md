# The Lean proof

[MarkovNonneg.lean](MarkovNonneg.lean) proves in Lean 4 with Mathlib the conjecture of 1986 (Theorem 1 of the page without the statement on equality), Theorem 2, that the formula fails for every s < 1, and Theorem 3, the best constant for every s > 0.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## The statement

Whoever wants to know what is proved has to read the theorems below and these definitions, and compare them with the page.

| In Lean | Meaning |
|---|---|
| `weight α s x` | The weight x^α exp(−x^s) |
| `normSq α s P` | ‖P‖² = ∫ x^α exp(−x^s) P(x)² dx over (0, ∞), for a real polynomial P |
| `W n` | The polynomials of exact degree n with all coefficients ≥ 0 |
| `ratios n α s` | The set of all quotients ‖P′‖²/‖P‖² with P in `W n` |
| `bestC n α s` | The supremum of this set, C_n(α; s) |
| `H k α s` | (k²/4) Γ((α+k−1)/s) / Γ((α+k+1)/s) |
| `IsRoot n s α` | The equation of the conjecture: Γ((α+1)/s)/Γ((α+3)/s) = n² Γ((α+2n−1)/s)/Γ((α+2n+1)/s) |

In Mathlib the supremum of an unbounded set is 0 by convention. This plays no role here: `isLUB_max` says that the set is bounded and that the number is its least upper bound.

## The theorems

| Theorem | Statement |
|---|---|
| `isLUB_max` | For s ≥ 1, α > −1, n ≥ 1 the least upper bound of the quotients is max(H_2, H_2n) |
| `conjecture` | For s ≥ 1 and n ≥ 2 the equation has exactly one root α_n > −1. For −1 < α ≤ α_n the best constant is H_2, and for α ≥ α_n it is H_2n |
| `false_of_lt_one` | For every 0 < s < 1 there are α > −1 and n ≥ 2 and a quotient that is larger than H_2 and H_2n |
| `best_all` | For every s > 0, α > −1 and n ≥ 1 there is an m from 1 to n such that H_2m is the largest of H_2, H_4, …, H_2n, and it is the least upper bound of the quotients and equal to `bestC` |

## Where the proof differs from the page

* **Finite sums.** The key inequality (`key`) is proved for the first N + 1 terms of D and E, by induction. The logarithm of the gamma function is the limit of finite sums of logarithms (Mathlib, theorem of Bohr and Mollerup). For each finite sum there is no interior maximum (`le_max_ends`), and the inequality between the values passes to the limit (`gamma_le_max`). So no series for the derivatives of the gamma function is needed.
* **The threshold.** That q is strictly increasing comes from the same finite sums (`Q_le`, `Q_lt`). The root is found with the intermediate value theorem for a function that is continuous up to α = −1 (`exists_root`).
* **s < 1.** The estimates for Γ(x+c)/Γ(x) come from the convexity of log Γ, and α is a little different from the page.

## Not in the file

The statements on equality, the numbers in the examples, the table of thresholds, the exact values of α_n, and the remarks on the key inequality (c ≤ 2 is sharp, and the second proof).

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes less than a minute and ends with `LEAN CHECK PASSED`.
