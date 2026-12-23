# The Lean proof

[PairwiseUnion.lean](PairwiseUnion.lean) proves the theorem of the [page](../README.md) in Lean 4 with Mathlib. The proof follows [PROOF.md](../PROOF.md) step by step.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

| Theorem | Statement |
|---|---|
| `union_lower` | Let `A i` be finitely many measurable events in any probability space, with P(A_i ∩ A_j) ≤ P(A_i)P(A_j) for i ≠ j, and not all of probability 0. Then P(⋃ A_i) > c · (1 − ∏(1 − P(A_i))). |
| `union_lower_indep` | The same for pairwise independent events (`IndepSet` in Mathlib). |
| `triple_law` | The example of Caragiannis, Gravin, Lu and Wang (2021), for n = m + 3 events: a probability measure, P(A_i) = 2/(n − 1), pairwise independent, P(⋃ A_i) = 2n/(3(n − 1)). |
| `triple_ratio_tendsto` | In this example the ratio of the two probabilities tends to c. |
| `three_wise_law` | The three-wise independent example, for n = m + 5 events. |
| `three_wise_ratio_tendsto` | Its ratio tends to c as well. |
| `sharp` | For every C > c there are finitely many three-wise independent events with P(⋃ A_i) < C · (1 − ∏(1 − P(A_i))). |
| `c_isGreatest` | c is the largest valid constant for pairwise independent events, and also for three-wise independent events. |
| `max_lower` | E max X_i ≥ c · E max Y_i for nonnegative integrable X_i with P(X_i > t, X_j > t) ≤ P(X_i > t)P(X_j > t), and independent Y_i with the same laws. |

## Definitions

* `c` is 2/(3(1 − e⁻²)).
* `KWiseIndep k A μ`: for every set of at most k of the events, the probability that all of them happen is the product of their probabilities. For k ≥ 2 this contains pairwise independence (`KWiseIndep.pairwise`).
* `Valid k C`: P(⋃ A_i) ≥ C · (1 − ∏(1 − P(A_i))) for all n, all probability spaces (on a `Type`) and all n measurable, k-wise independent events. `union_lower` has no restriction on the universe.
* In the examples an outcome is the set of the events that happen, and `ev n i` is the event with the number i.

## Not in the file

* The table of Section 3 of [PROOF.md](../PROOF.md): that c is the minimum of k/((k + 1)(1 − e^(−k))), and the examples for k other than 2.
* For the expected maximum: strictness, and the remark that c is the largest constant there. This remark follows from `sharp` with variables that have the values 0 and 1.
* The remark on Theorem 1 of the 2021 paper (the revenue of a seller).
* Everything on the page that is marked as computed: which example is better for which n, and four-wise independence.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib v4.33.1 (commit `0df444a360eaa60ab8c11dca51a86af692955474`). The check takes a few seconds and ends with `LEAN CHECK PASSED`.

The Lean proof was written by a Claude model (Anthropic). No human expert has checked it.
