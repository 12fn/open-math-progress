# The Lean proof

[RemovablePhase.lean](RemovablePhase.lean) proves in Lean 4 with Mathlib that the answer to the question for the integers is **no**, with the example of the page: the product of cosines f(n) = cos(πn/2!) · cos(πn/3!) · cos(πn/4!) · …. It also proves the stronger statement of Corollary 1 for this f: for every z₀ on the circle there are n₀ < n₁ < … with |f(n_i)| → 1 and z₀^(n_i) f(n_i) → −1.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## The statements

Whoever wants to know what is proved has to read the statements of `no_removable_phase` and `coinMeasure_phase`, and the definitions `coin`, `sgn`, `series` and `coinMeasure`.

| Theorem | Statement |
|---|---|
| `no_removable_phase` | **The answer.** There is a probability measure μ on the circle such that no z₀ has the property: for all sequences of integers n_i, if \|φ(n_i)\| → 1, then z₀^(n_i) φ(n_i) → 1. Here φ(n) = ∫ zⁿ dμ |
| `coinMeasure_phase` | **The example.** `coinMeasure` is a probability measure, φ(n) = f(n) for all integers n, and for every z₀ there are natural numbers n₀ < n₁ < … with \|φ(n_i)\| → 1 and z₀^(n_i) φ(n_i) → −1 |
| `cosProd_near` | For every z₀ and every ε > 0 there is an integer n with \|z₀ⁿ f(n) + 1\| ≤ ε |

| In Lean | Meaning |
|---|---|
| `Circle` | The complex numbers of modulus 1. This Mathlib has no σ-algebra on `Circle`, so the file takes the Borel sets |
| `coin`, `sgn` | A fair coin with the values `true` and `false`, read as 1 and −1 |
| `Measure.infinitePi fun _ : ℕ => coin` | Infinitely many independent fair coins |
| `series ω` | The sum ±1/2! ± 1/3! ± 1/4! ± … with the signs of the coins. The coins are numbered from 0, so coin k has the weight 1/(k + 2)! |
| `coinMeasure` | The law of exp(πi · `series`) |
| `∏' k : ℕ, Real.cos (Real.pi * n / (k + 2).factorial)` | The product f(n), in the file also `cosProd n`. It converges (`hasProd_cos`) |

## Where the proof differs from the page

The page assumes that some z₀ works, looks for a contradiction, and gets −1 by a second step on closed subgroups of the circle. The Lean proof finds n directly, for a given z₀ and ε.

* **One exact recursion.** For i ≥ 0 let x_i be the phase that belongs to n = (i + 1)!, in turns: half the sum of (i + 1)!/j! over j ≥ i + 2, minus (i + 1)!·w, where z₀ = exp(2πi(s/2 − w)) and s = 1/2! + 1/3! + …. Then (i + 2) x_i = 1/2 + x_{i+1}. These are real numbers, not only numbers modulo 1.
* **What is needed** (`phase_half`). Find integers c_i with Σ c_i x_i near to 1/2 modulo 1, and with c_i/(i + 2) so small that the sum of their squares is small. Then n = Σ c_i (i + 1)! has |f(n)| near 1 and z₀ⁿ f(n) near −1 (`cosProd_near`).
* **Dirichlet's theorem** (`dirichlet`). Every x_i has a multiple c·x_i with c ≤ Q that is within 1/Q of 1/2 modulo 1, or an odd multiple d·x_i with d ≤ Q that is within 1/Q of an integer. If the first case happens for some large i, one coefficient is enough.
* **Otherwise many small steps** (`walk`). Let y_i be the distance with sign from d·x_i to the integer. By the recursion, and as d is odd, (i + 2) y_i is equal to d·x_{i+1} − 1/2 modulo 1. This is not near to 0, because the first case does not happen for i + 1. So |y_i| ≥ ε/(i + 2), and multiples of d with coefficients at most δ(i + 2) move the sum by at least a fixed amount for each i. A bounded number of indices i is enough to reach 1/2, in steps of length at most ε.
* **Size of the error.** With n/(j + 2)! equal to ρ_j modulo 1, the bound is Σ ρ_j² ≤ max |ρ_j| · Σ |ρ_j|. No variance is used.

## Not in the file

Theorem 1 for general digits, Corollary 2 (equally likely digits, with a z₀ for odd h), Corollary 3 (biased coins), Theorem 2 and Corollary 4 (when z₀ exists), Theorem 3 (Kronecker sets), Theorem 4 (all abelian groups), and the remarks on Theorem 3 of the source. The file also does not prove that the measure has no atoms.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes less than a minute and ends with `LEAN CHECK PASSED`.
