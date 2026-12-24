# The Lean proof

[HlawkaNorm.lean](HlawkaNorm.lean) proves in Lean 4 with Mathlib the Hornich–Hlawka inequality for functions of the norm, in every real or complex inner product space.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

| Definition | Meaning |
|---|---|
| `Alternating3 f` | f is continuous on [0, ∞) and three times differentiable on (0, ∞), with f′ ≥ 0, f″ ≤ 0, f‴ ≥ 0. The third derivative need not be continuous |
| `Convex3 f` | The same with only f‴ ≥ 0 |
| `Norms a b c d p q r` | What is used about the norms of x, y, z, x+y+z and x+y, y+z, z+x |

The functions are `f : ℝ → ℝ`; their values at negative numbers play no role. In the vector theorems `𝕜` is ℝ or ℂ (`RCLike`), and `H` is any inner product space over `𝕜`, also with a seminorm and without completeness.

| Theorem | Statement |
|---|---|
| `frechet` | Fréchet's identity for the squares of the norms |
| `hornich_hlawka` | The Hornich–Hlawka inequality, with Hlawka's identity |
| `core`, `Norms.kernel` | Lemma 4 of the paper, for eight numbers |
| `hlawka_kernel` | The inequality for f(t) = s² − max(s − t, 0)² |
| `hlawka_of_alternating3` | **Theorem 1:** f‖x+y‖ + f‖y+z‖ + f‖z+x‖ + f 0 ≤ f‖x‖ + f‖y‖ + f‖z‖ + f‖x+y+z‖ for `Alternating3 f` |
| `hlawka_of_alternating3_add_sq` | The same for f(t) + b·t², b any real number |
| `hlawka_mul`, `hlawka_div`, `hlawka_exp`, `hlawka_rpow` | The cases ln(1+t) in multiplicative form, t/(1+t), 1 − e^(−t), and tᵃ for 0 < a ≤ 1 |
| `hlawka_iff` | **Theorem 2:** for `Convex3 f` three statements are equivalent: the inequality for all real x, y, z; f(2t) + 3f(0) ≤ 4f(t) for all t ≥ 0; f(t) − b·t² is `Alternating3` for some b. With `hlawka_of_alternating3_add_sq` this gives all inner product spaces |

The step from the building blocks to all functions uses Taylor's formula and monotonicity. No integral is needed.

## Not in the file

* Functions without a third derivative, except the building blocks, and 3-alternating functions defined by differences.
* Corollary 3 (shifted functions), the inequality for n vectors, the statements on the exponent 2 and on necessary conditions, and Proposition 6.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes a few seconds and ends with `LEAN CHECK PASSED`.
