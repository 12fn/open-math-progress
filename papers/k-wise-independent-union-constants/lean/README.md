# The Lean proof

[KWiseUnion.lean](KWiseUnion.lean) proves in Lean 4 with Mathlib the sharp constant for 4-wise and 5-wise independent events, c = 4/(5(1 − e⁻²)) = 0.92521…. The main statements are listed at the top of the file.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

The events A₁, …, Aₙ are measurable sets in any probability space, and pᵢ is the probability of Aᵢ. `KWiseIndep k A μ` means: for every set s of at most k events, the probability that all of them happen is the product of their probabilities.

| Theorem | Statement |
|---|---|
| `none_lt` | For every k. Let q(z) = Σ aⱼ·C(z, j), j ≤ k, be a test function with a₀ = q(0) = 1, q ≥ 0 on the natural numbers, and q(z) > 0 for large z. For k-wise independent events with all pᵢ < 1, not all 0, the probability that none happens is smaller than Σ aⱼTʲ/j!, where T = −Σ ln(1 − pᵢ) |
| `union_lower` | For 4-wise independent events, not all pᵢ = 0: P(at least one) > c·(1 − ∏(1 − pᵢ)) |
| `union_lower_le` | The same with ≥ and without a condition on the pᵢ |
| `five_wise_law` | For every n ≥ 6 there are n events with probability 2/(n − 2) each that are 5-wise independent, with P(at least one) = 1 − (n − 4)((n − 4)²(n − 2) + 4)/(5(n − 2)⁴) |
| `five_wise_ratio_tendsto` | In this example the quotient of the two probabilities tends to c |
| `sharp` | No larger constant works, not even for 5-wise independent events |
| `c_isGreatest` | c is the largest constant for k = 4, and also for k = 5 |

## The idea of `none_lt`

The paper replaces each event that happens by a Poisson variable that is conditioned to be positive. The Lean proof needs no new random variables. Let Δ be the forward difference, Δq(z) = q(z + 1) − q(z). For a polynomial q, e^(sΔ)q(z) is the mean of q(z + N) for a Poisson variable N with mean s. Conditioning on N > 0 replaces e^(sΔ) by 1 + D with D = (e^(sΔ) − 1)/p. This keeps polynomials nonnegative on the natural numbers. Each D lowers the degree. So in the product over the events that happen, all terms with more than k factors D vanish, and only the probabilities of at most k events at a time are needed. In the file, power series in X stand for power series in Δ.

## Not in the file

* That the reduction to one variable is exact (Theorem 1(b) of the paper).
* The pairs of consecutive integers and c₂ₘ₊₁ = c₂ₘ for all m (Theorem 3), the table, and the golden ratio (Theorem 4).
* The case k = 2, 3. It is in the Lean file of the page [pairwise-independent-union-constant](https://github.com/12fn/open-math-progress/tree/main/research/pairwise-independent-union-constant).
* The expected maximum (Corollary 5).

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes about 10 seconds and ends with `LEAN CHECK PASSED`.
