# The Lean proof

[TwoDice.lean](TwoDice.lean) proves Theorem 1 of the page in Lean 4 with Mathlib. The definitions and statements are at the top of the file, the theorems at the end.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

| Theorem | Statement |
|---|---|
| `dichotomy` | For any two dice with at least two sides the measures are equal or mutually singular. |
| `equal_cases` | They are equal exactly in the three cases of Theorem 1. |
| `equal_cases_irrational` | If log q / log q′ is irrational, only cases 1 and 2 occur. |
| `singular_of_irrational` | The main case: log q / log q′ irrational, no die degenerate, not both fair. Then the measures are mutually singular. |
| `criterion` | Dice with r^a and r^b sides, a and b without a common divisor above 1: equal measures if and only if both are made of rolls of one r-sided die. |
| `criterion_needs_coprime` | Without the condition on a and b the criterion is false. |
| `example_sixteen` | The 16-sided die with the possible faces 0, 1, 4, 5 has the same measure as the four-sided die (1/3, 2/3, 0, 0). |

## Definitions

* `Die q`: a vector of q non-negative numbers with sum 1. Zeros are allowed.
* `D.dist`: the law of Σ x_i / q^(i+1), i = 0, 1, 2, …, for independent rolls x_i (a product measure), as a measure on ℝ.
* `IsPower s a D`: the die D has r^a sides, and the probability of a face is the product of the probabilities of its a base-r digits under s.

## Differences from the paper proof

* Lemma 1 uses a convergence theorem of Lévy instead of the direct estimate.
* In Section 3, Step 2 uses explicit points, and Step 4 an average of translates of μ. Lebesgue measure is replaced by the measure of the fair die.
* In Section 4 the rolls are not grouped for "equal or singular".

## Not in the file

* Section 5 of [PROOF.md](../PROOF.md) (the rate and the arc length), and the conditions under which the remark of the source is right (Section 6).
* That the measure of a fair die is Lebesgue measure. The theorems do not need it.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes a few seconds and ends with `LEAN CHECK PASSED`.
