# The Lean proof

[QuasiSubordinate.lean](QuasiSubordinate.lean) proves in Lean 4 with Mathlib **parts (a) and (b)** of the theorem of the page: the conjectured constant c_n is too small for every n ≥ 3, and the best constant U_n lies between √(n+1)/2 and √(n+1) for every n.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## The statement

Whoever wants to know what is proved has to read the five definitions in this table and the statement of `main`. Everything else in the statement is from Mathlib.

| In Lean | Meaning |
|---|---|
| `QuasiSubordinate g f` | g(z) = φ(z) f(w(z)) in the open unit disc `D`, where φ and w are analytic there, \|φ\| ≤ 1, \|w\| ≤ 1 and w(0) = 0 |
| `coeff h n` | The n-th Taylor coefficient of h at 0: the n-th derivative divided by n! |
| `c n` | The supremum of 1 + 2t − tⁿ − tⁿ⁺¹ over 0 ≤ t ≤ 1 |
| `Bound n C` | \|b_n\| ≤ C · M for all f, g analytic in `D` with g quasi-subordinate to f, and for every M with \|a_k\| ≤ M for k = 0, …, n |
| `U n` | The infimum of all C with `Bound n C` |

## The theorems

| Theorem | Statement |
|---|---|
| `main` | c_n < U_n for every n ≥ 3, and √(n+1)/2 < U_n ≤ √(n+1) for every n |
| `counterexample` | For every n ≥ 3 there are f and g with \|a_0\| = … = \|a_n\| = 1 and \|b_n\| > c_n |
| `conjecture_false` | The inequality of the conjecture with the constant c_n is false for every n ≥ 3 |
| `printed_false` | The same for the formula as printed, with the exponent n − 1 in place of n + 1 |
| `case_three` | c_3 < 241/128, and every correct constant for n = 3 is at least 241/128 |
| `lower_bound`, `upper_bound` | The two bounds in `main` |

## How the proof goes

It follows Sections 2 to 5 of the page. The lemma `reduction` is Lemma 1, `key₁` is the identity for the function φ, `coeffs₁` has its coefficients up to z¹², and `U3` to `U18` are the tangents. `Golay.double`, `golay_ten` and `Golay.function` are Section 4. `mean_const_add`, `littlewood` and `coeff_le_mean` are Section 5.

## Not in the file

Part (c) of the theorem, the limit of U_n/√(n+1), and the remarks in Section 7 of the page.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes less than a minute and ends with `LEAN CHECK PASSED`.
