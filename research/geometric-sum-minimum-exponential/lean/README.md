# The Lean proof

[GeometricMinimum.lean](GeometricMinimum.lean) proves in Lean 4 with Mathlib **Theorem 1** of the page, and its converse: if p S_ν and n min(X₁, …, X_n) have the same law for one p with 0 < p < 1 and one n ≥ 1, then X is exponential. The condition (C) is not assumed, and nothing about moments.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## The statement

Whoever wants to know what is proved has to read the statement of `geometric_sum_minimum` and compare it with Theorem 1. It uses only notions of Mathlib. The random variables are numbered from 0, so X₁, X₂, … are `X 0`, `X 1`, ….

| In Lean | Meaning |
|---|---|
| `hX`, `hν` | All `X i` and `ν` are measurable |
| `hind`, `hid` | The `X i` are independent and have the same law |
| `hνX` | `ν` is independent of the whole sequence of the `X i` |
| `hX0`, `hne` | X ≥ 0 almost surely, and P(X > 0) > 0 |
| `hlaw` | P(ν = k + 1) = p (1 − p)ᵏ for k = 0, 1, 2, …. These numbers have the sum 1, so ν = 0 has probability 0 |
| `∑ i ∈ Finset.range (ν ω), X i ω` | The sum S_ν of the first ν terms |
| `(Finset.range n).inf' _ fun i => X i ω` | The smallest of the first n terms |
| `h` (`IdentDistrib`) | p S_ν and n min(X₁, …, X_n) have the same law |
| Conclusion | There is λ > 0 such that the law of X is `expMeasure lam`, the exponential law of Mathlib, and P(X > x) = e^(−λx) for all x ≥ 0 |

## The theorems

| Theorem | Statement |
|---|---|
| `geometric_sum_minimum` | **Theorem 1**, for random variables |
| `geometric_sum_minimum_converse` | If the X_i are exponential, then p S_ν and n min(X₁, …, X_n) have the same law |
| `exponential_of_geomSum` | Theorem 1 for a law `μ` on [0, ∞), without random variables. `convPow μ k` is the k-fold convolution power, and `geomSum p μ` is the sum of p (1 − p)ᵏ⁻¹ times `convPow μ k` over k ≥ 1. The assumption is the equation (E) of the page, for the tails |
| `geomSum_expMeasure` | The converse for laws |

## Where the proof differs from the page

* **One equation instead of the series.** The proof uses the tail K(y) = P(S_ν > y) only through K(y) = p P(X > y) + q E K(y − X), with K = 1 on the negative numbers (`Renewal`). Either ν = 1, or the first term is followed by a new geometric sum.
* **A maximum principle instead of stopping times** (`max_principle`). If a bounded function D satisfies: D ≤ M everywhere implies D ≤ qM everywhere, for all M ≥ 0, then D ≤ 0. This gives K(x + y) ≥ q K(x) K(y) of Lemma 2 (`Renewal.supermul`) and the comparison of Lemma 3.
* **Lemma 3 is one inequality** (`Renewal.compare`). Let G be exponential with rate λ, and let e(x) = |P(X > x) − e^(−λx)|, where the difference has the same sign for all x. Then p e(y) + q pλ e^(−pλy) ∫₀^y e(u) du ≤ |K(y) − e^(−pλy)|, and the right side is at most n e(ry), with r = p/n. So if e(x)/x comes near to 0 on a bounded interval, then e = 0 (`Renewal.exp_of_touch`). Left limits and convergent subsequences are not needed, and the cases z = 0 and z > 0 are one case.
* **The upper bound in Lemma 1(c) is shorter** (`Renewal.psi_upper`). Let w(x) = 1/P(X > x) − 1. Then (1 + w(ry))ⁿ ≤ 1 + p w(y), so w(ry) ≤ r w(y) by the inequality of Bernoulli. No product of factors is needed. Lemma 1(a), F(0) = 0, is not used.
* **The end** (`Renewal.exponential`) starts from the limit ℓ of α(x) = −log P(X > x)/x at infinity. If α is somewhere smaller than ℓ, the infimum is approached on a bounded interval. If α is somewhere larger than ℓ, the supremum is. Otherwise α = ℓ everywhere.

## Not in the file

Sections 6 and 7 of the page: the example for p = 1, the remarks on solutions near 0, and Theorem 2 on a random number of parts with its corollary. The file also does not construct random variables with the properties `hX` to `hlaw`; that they exist is standard.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes less than a minute and ends with `LEAN CHECK PASSED`.
