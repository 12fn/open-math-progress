# The Lean proof

[PositiveEntries.lean](PositiveEntries.lean) proves in Lean 4 with Mathlib the Theorems 1, 2 and 3 of the page, for real matrices.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## The statements

Whoever wants to know what is proved has to read the theorems in the second table and the definitions in the first one. Everything else in the statements is from Mathlib.

| In Lean | Meaning |
|---|---|
| `k A` | The number of positive entries of the M × M matrix A |
| `F A I` | The set of columns with a positive entry in a row of I |
| `Connected A` | A is nonnegative; for all i and j some power Aⁿ with n ≥ 1 has a positive entry (i, j) (*irreducible*); and F(I) meets F(Iᶜ) for every nonempty I that is not everything |
| `starLoop M` | The example. Lean counts rows and columns from 0 |

| Theorem | Statement |
|---|---|
| `not_conjecture` | It is not true that k(Aⁿ) ≤ k(Aⁿ⁺¹) for all connected matrices and all n ≥ 1 |
| `conjecture_false` | For every M ≥ 5 there is a connected symmetric A with k(A³) < k(A²) |
| `largest_fall` | For M ≥ 4, (M − 2)(M − 4) is the greatest value of k(Aⁿ) − k(Aⁿ⁺¹) over all connected A of order M and all n ≥ 1 |
| `monotone_of_le_four` | For M ≤ 4 and connected A, k(Aⁿ) ≤ k(Aⁿ⁺¹) for all n ≥ 1 |
| `star_connected`, `star_symm` | The example is connected (M ≥ 3) and symmetric |
| `k_star`, `k_star_sq`, `k_star_cube` | It has 2M − 1, M² − 2M + 4 and 4M − 4 positive entries in A, A² and A³ (M ≥ 3) |
| `vrba` | Vrba's theorem: if all entries (i, σ(i)) are positive for a permutation σ, then k(Aⁿ) ≤ k(Aⁿ⁺¹) |

## How the proof goes

It follows the page, with these differences.

* `reach f n v` is the set Fⁿ(v). `matching_bound` is Lemma 2, with d places for unmatched rows.
* Kőnig's theorem is replaced by Hall's theorem from Mathlib. Either M − (M − 4) = 4 rows can be matched (for M ≤ 4: all rows), or a set of rows with too few columns gives the hub form at once.
* `hub_loop` and `hub_noloop` are the two cases of Lemma 4. `core_bound` puts everything together.

## Not in the file

Section 4 of the proof (when the bound is attained), Lemma 2 as a statement on matrices (`matching_bound` is about sets), the symmetric example with zero diagonal, the numbers for order 5, and the largest exponents.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes less than a minute and ends with `LEAN CHECK PASSED`.
