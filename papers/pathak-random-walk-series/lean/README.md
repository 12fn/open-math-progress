# The Lean proof

[LongPositiveStretches.lean](LongPositiveStretches.lean) proves in Lean 4 with Mathlib **Theorem 1** and **Corollary 2** of the paper. Theorem 1: if X₁, X₂, … are independent copies of an integrable X with mean 0 and P(X = 0) < 1, then there is c > 0 such that almost surely S_k ≥ c√T for all integers k in [T, 3T/2], for infinitely many T, and Σ n^(−3/2) S_n⁺ = ∞ almost surely.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## The statement

Whoever wants to know what is proved has to read the statement of `long_positive_stretches` and compare it with Theorem 1. It uses only notions of Mathlib. The random variables are numbered from 0, so X₁, X₂, … are `X 0`, `X 1`, ….

| In Lean | Meaning |
|---|---|
| `hind`, `hid` | The `X i` are independent, and each has the same law as `X 0`. `IdentDistrib` contains that they are measurable up to a null set |
| `hint`, `hmean` | E\|X\| < ∞ and E X = 0 |
| `hne` | It is not true that X = 0 almost surely |
| `∑ i ∈ Finset.range k, X i ω` | S_k, the sum of the first k terms |
| `∃ c, 0 < c ∧ ∀ᵐ ω ∂P, …` | One constant c, chosen before ω |
| `∃ᶠ T : ℕ in atTop` | For infinitely many T |
| `¬ Summable fun n => n ^ (-(3/2)) * max 0 (…)` | Σ n^(−3/2) S_n⁺ = ∞, because the terms are not negative. The term for n = 0 is 0 |

## The theorems

| Theorem | Statement |
|---|---|
| `long_positive_stretches` | **Theorem 1** |
| `summable_iff` | **Corollary 2** for all weights a_n with a_n ≥ n^(−3/2) for n ≥ 1: for integrable X, Σ a_n S_n⁺ < ∞ almost surely if and only if E X < 0 or X = 0 almost surely |
| `pathak` | The same for a_n = 1/n, the weight in the question of Pathak |

## Where the proof differs from the paper

The proof works on the space of real sequences with the product measure (`W μ`). At the end the theorem is carried over to random variables.

* **Stopping times are finite sums.** An event of the first m steps is a measurable set of sequences that depends only on the first m terms (`Det`). The strong Markov property (`strong_markov`) is a sum over the values of a bounded stopping time.
* **Lemma 3 without the Hewitt–Savage law and without the conditional Borel–Cantelli lemma** (`restart`, `criterion`). Let A be an event of the first m steps. The start of the walk is negligible, so A ∩ {S_{n_i} ≥ −2d_i} has at least the probability (a/2) P(A) for all large i. Since the sum of the p_i is infinite, a proportion a/4 of A lies in the event that infinitely many plateaus occur. Every event can be approximated by events of finitely many steps, so the complement of this event has probability 0. The constant is c/2 instead of √2 c.
* **Lemma 4 with a Gaussian weight** (`smoothing`, `concentration`). It is proved only in the form that Case A needs: for every ε > 0 there is c > 0 with P(|S_n| ≤ c√n) ≤ ε for all large n.
* **Lemma 5 (i) by recursion** (`trial`, `eight_trials`). One trial after the other gives 18e(e + p) + 3p instead of 8p + 28e².
* **Lemma 5 (ii) with one stopping time** (`jumps_balance`), the first exit from (−b, 4b). The bound is the same.
* Lemma 5 (iii), Case A, and Steps 1 to 4 of Case B (`few_jumps`, `caseA`, `caseB`) follow the paper. The infinite product is replaced by an exponential function.

## Not in the file

Proposition 6 on symmetric laws, the section on the theorem of Stone, the example of Section 2, and the remark that the exponent 3/2 cannot be raised. The file also does not construct random variables with the assumed properties; that they exist is standard.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes less than a minute and ends with `LEAN CHECK PASSED`.
