# The Lean proof

[CircularMajorant.lean](CircularMajorant.lean) proves in Lean 4 with Mathlib **Theorem 1** of the page: the conjectured bound (π/2 + o(1)) n is false. For every multiple n of 18 there is a polynomial P of degree n with 0 ≤ P(x) ≤ √(1 − x²) on [−1, 1] and |P′(1)| = (1849/1170) n, and 1849/1170 > π/2.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## The statement

Whoever wants to know what is proved has to read the definition `Admissible` and the statement of `conjecture_false`. Everything else in the statement is from Mathlib.

| In Lean | Meaning |
|---|---|
| `Admissible P` | 0 ≤ P(x) ≤ √(1 − x²) for all real x in [−1, 1] |
| `P.natDegree ≤ n` | The degree of P is at most n |
| `P.derivative.eval x` | P′(x) |
| `∀ ε > 0, ∃ N, ∀ n ≥ N, …, abs (P.derivative.eval x) ≤ (π / 2 + ε) * n` | The conjecture: the largest \|P′\| is at most (π/2 + o(1)) n. In the file the absolute value is written with bars |
| `conjecture_false` | The negation of this |

## The theorems

| Theorem | Statement |
|---|---|
| `conjecture_false` | The conjecture is false |
| `example_multiple` | For every k ≥ 1 there is an admissible P of degree exactly 18k with P′(1) = −(1849/1170) · 18k |
| `constant_gt` | π/2 < 1849/1170 |
| `example_all` | For every n ≥ 5000 there is an admissible P of degree at most n with \|P′(1)\| > (π/2 + 1/1000) n |
| `admissible_P₀`, `natDegree_P₀`, `deriv_P₀` | The example of degree 18: it is admissible, and P₀′(1) = −1849/65 |
| `p_cos` | p(cos t) = 3 + 7 cos 2t + 8 cos 4t + 9 cos 6t + 16 cos 8t |
| `Admissible.lift`, `natDegree_lift`, `deriv_lift` | The step from P to P(T_k)/k |

## How the proof goes

It follows Section 2 of the page. The inequality H(y) ≥ 0 on [0, 1] is proved on 11 intervals (`piece0` to `piece10`). On each of them H is written with nonnegative coefficients in the powers of u = y − a and v = b − y. The coefficients were found by a program with exact fractions, and Lean checks the identity.

## Not in the file

Theorems 2 and 3 of the page: the exact value of the largest derivative for every n, and the bounds for the constant c.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes less than a minute and ends with `LEAN CHECK PASSED`.
