# The Lean proof

[BinaryKaprekar.lean](BinaryKaprekar.lean) proves in Lean 4 with Mathlib the theorem of the [page](../README.md), for every length.

Source of the conjecture: S. Takahashi, U. Lee, H. Manabe, A. Murakami, D. Minematsu, K. Omori, R. Miyadera, *Curious properties of iterative sequences*, Parabola 59 (2023), no. 3, Definition 7 and Conjecture 8.

## The definitions

```lean
def digitList (L n : ℕ) : List ℕ :=      -- L binary digits of n, lowest first, with leading zeros
  Nat.digits 2 n ++ List.replicate (L - (Nat.digits 2 n).length) 0
def rearrangements (L n : ℕ) : Finset ℕ := ((digitList L n).permutations.map (Nat.ofDigits 2)).toFinset
def alpha2 (L n : ℕ) : ℕ := ((rearrangements L n).sort (· ≥ ·)).getD 1 0    -- second in falling order
def beta2 (L n : ℕ) : ℕ := ((rearrangements L n).sort (· ≤ ·)).getD 1 0     -- second in rising order
def K (L n : ℕ) : ℕ := alpha2 L n - beta2 L n
```

The length L is the same in every step. If there is only one rearrangement, `alpha2` and `beta2` have the meaningless value 0. By `two_le_card` this happens only for 0 and 11…1. The subtraction is that of natural numbers, and `two_le_card` shows that the result is never cut off at 0 if L ≥ 3.

## What is proved

No `sorry`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
`fixedPoint m`, `loopA m`, `loopB m` are the three numbers of the conjecture.

| Theorem | Statement |
|---|---|
| `conjecture8` | Let m ≥ 3. If n has exactly 2m binary digits and is not 11…1, then `K` fixes `fixedPoint m`, and the t-th iterate of n is `fixedPoint m` for every t ≥ m − 1. If n has exactly 2m + 1 digits and is not 11…1, then `K` exchanges the two different numbers `loopA m` and `loopB m`, and the t-th iterate is one of them for every t ≥ m − 1. |
| `even_length`, `odd_length` | The same for all n with leading zeros allowed: n < 2^L, n ≠ 0, n ≠ 2^L − 1. |
| `row_zero`, `row_one`, `row_two`, `row_single` | The four rows of the table: the digits of K(n), and the numbers of ones and zeros. |
| `rearrangements_all_ones` | The number 2^L − 1 has only one rearrangement. |
| `two_le_card` | If n < 2^L is not 0 and not 2^L − 1, it has at least two rearrangements; if also L ≥ 3, then β₂ ≤ α₂. |

The file also computes α₂, β₂ and K for the example of the page (32 → 14 → 41 → 41).

## What is not proved

* The two remarks of the page.
* Nothing is said about whether the result is new.

## How to check it

The file was compiled with Lean 4.33.1 and Mathlib v4.33.1 (commit `0df444a360eaa60ab8c11dca51a86af692955474`):

```sh
export FC=/path/to/project   # a Lean 4.33.1 project with a built Mathlib in .lake/packages
./check.sh                   # about 5 seconds, should end with LEAN CHECK PASSED
```

The Lean proof was written by a Claude model (Anthropic). Another AI session compared its definitions and statements with the paper and the page.
