# The Lean proof

[AlternatingPowerTowers.lean](AlternatingPowerTowers.lean) proves in Lean 4 with Mathlib the whole **Theorem** of the page and its two corollaries. The conjecture is false for 1 < a < e^(1/e) and true for a ≥ e^(1/e), with the exact limit in both cases. Theorem 2.1 of the source is also proved there, and not assumed.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## The statement

Whoever wants to know what is proved has to read the definitions of `pair`, `A`, `B`, `base`, `boundary` and the statements in the second table.

| In Lean | Meaning |
|---|---|
| `A a b n`, `B a b n` | The numbers a_n and b_n of the page. `A a b 1 = a`, `B a b 1 = b`, `A a b (n+1) = a ^ B a b n`, `B a b (n+1) = b ^ A a b n` (`A_one`, `B_one`, `A_succ`, `B_succ`). The index 0 has the value 1 |
| `2 * m + 2` with m = 0, 1, 2, … | The even numbers n = 2, 4, 6, … |
| `base u` | a(u) = exp(u e^(−1/u)) |
| `boundary u` | β(a) = exp(e^(−u)/u) for a = `base u` |
| `firstReversal a m` | The infimum of all b > a with a_n ≥ b_n, for n = 2m + 2. Mathlib gives the infimum of an empty set the value 0. This does not matter for the limit, because the proof shows that the set is not empty for large m |
| `IsThreshold a n ε` | The property in Conjecture 3.1 of the source: for every b > a, b is smaller than, equal to or larger than a + ε exactly if a_n is smaller than, equal to or larger than b_n |

## The theorems

| Theorem | Statement |
|---|---|
| `existsUnique_base` | Every a with 1 < a < e^(1/e) is `base u` for exactly one u with 0 < u < 1 |
| `base_lt_boundary` | β(a) > a |
| `even_lt` | **Part 1.** If a < b ≤ β(a), then a_n < b_n for every even n ≥ 2 |
| `even_reversed` | **Part 2.** If b > β(a), then a_n > b_n for all large even n |
| `even_reversed_of_large` | **Part 3.** If a ≥ e^(1/e) and b > a, then a_n > b_n for all large even n |
| `tendsto_firstReversal`, `tendsto_firstReversal_of_large` | **Corollary 1.** The first reversal tends to β(a), and to a for a ≥ e^(1/e) |
| `tendsto_threshold`, `tendsto_threshold_of_large` | **Corollary 2.** If the numbers ε ≥ 0 of Conjecture 3.1 exist, they tend to β(a) − a, and to 0 for a ≥ e^(1/e) |
| `example_bounds`, `example_lt`, `example_threshold` | For a = 1.1, b = 2: a_n ≤ 1.5 and b_n ≤ 3, so a_n < b_n for every n ≥ 1, and each threshold ε for a = 1.1 is larger than 0.9 |
| `conjecture_false` | It is not true that the first reversal tends to a for every a > 1 |
| `ratios` | Theorem 2.1 of the source, with the fractions multiplied out, and a_n < b_n for odd n |

The proof follows the page.

## Not in the file

Conjecture 3.1 itself, which is open here. The numbers of the table on the page are not in Lean, they come from `check.py`.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes less than a minute and ends with `LEAN CHECK PASSED`.
