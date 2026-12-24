# The Lean proof

[SpecialMoments.lean](SpecialMoments.lean) proves in Lean 4 with Mathlib **Conjecture 6** of G. Kuperberg, *Special moments*, for all n and all integers p_1, …, p_n ≥ 2, with its geometric interpretation.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## The statement

Whoever wants to know what is proved has to read the statement of `conjecture_six` and the three definitions `digit`, `digitMoment` and `uniformMoment`, and compare them with the conjecture.

| In Lean | Meaning |
|---|---|
| `p : Fin n → ℕ`, `hp` | The numbers p_1, …, p_n, all at least 2 |
| `digit p d`, for `d : Fin p` | The value p − 1 − 2d, so the values are p − 1, p − 3, …, 1 − p |
| `digitMoment p a k` | The mean of (a_1X_1 + … + a_nX_n)^k over all p_1⋯p_n words of digits. This is the k-th moment, if the X_j are independent and uniform |
| `uniformMoment k` | ∫ x^k · ½ dx over [−1, 1], the k-th moment of the uniform law. `uniformMoment_eq`: it is 1/(k + 1) for even k and 0 for odd k |
| `StrictAnti a`, `∀ j, 0 < a j` | a_1 > a_2 > … > a_n > 0 |
| `∏ i ∈ Iic j, (p i)⁻¹` | 1/(p_1⋯p_j) |

`conjecture_six` says: there is exactly one a with a_1 > … > a_n > 0 for which the moments of the orders 1, …, 2n agree, and for it Σ (p_j − 1)|a_j − 1/(p_1⋯p_j)| < 1/(p_1⋯p_n).

## The theorems

| Theorem | Statement |
|---|---|
| `conjecture_six` | **The conjecture** |
| `Matching.sum_dist_le` | The inequality with 4/5 of the right side |
| `existsUnique_order` | For every order of the indices there is exactly one solution with positive weights that decrease in this order |
| `Matching.mem_part` | The ruler: cut [−1, 1] into p_1⋯p_n equal parts, numbered from the right end. The value of a word of digits lies in the interior of the part whose number is `word p d`, the value of the word in the mixed number system |
| `Matching.ruler` | Each part contains the value of exactly one word |
| `Matching.dictionary` | The values are ordered like the words in a dictionary |
| `system_existsUnique` | The system Σ (P_j^k − 1) x_j^k = 1, k = 1, …, n, has exactly one ordered positive solution, for all **real** P_j ≥ 4 |
| `sum_dist_le` | The inequality with 4/5 for all **real** p_j ≥ 2, where the a_j² solve this system with P_j = p_j² |
| `moments_iff_system` | The moments of the orders 1, …, 2n agree if and only if x_j = a_j², P_j = p_j² solve the system |

In the system the unknowns are numbered from the smallest one, and `y n = 1`.

## Where the proof differs from the page

* **No theorem of Brouwer.** The system is written as an explicit fixed point equation for the numbers w_j = P_jx_j/x_{j−1} (`link`). On a small box the map is a contraction with the factor 0.9 (`Tm_lip`), so Banach's theorem gives the solution.
* **No theorem of Bézout.** Every ordered solution has interlacing roots (`Ord.even`, `Ord.low`), by counting signs and by the strict concavity of the logarithm of a product. Then every ordered solution lies in the box (`Ord.zero`, `Ord.ratio`, `Ord.odd_low`), and there the contraction has only one fixed point.
* **No Bernoulli numbers.** The coefficients of s coth(s) − 1 alternate in sign, by the equation sL′ + L + L² = s² (`lam_riccati`, `lam_sign`).
* **Power series instead of Newton's identities.** Two power series with constant term 1 agree up to an order if and only if their logarithmic derivatives do (`logDeriv_dvd_iff`). This is used for the moments and for the power sums.
* **The inequality** has the constant 4/5, with a shorter estimate than on the page.

## Not in the file

* The constant 9/20 of the page. The file has 4/5, and the conjecture asks for 1.
* The count of all solutions: that the n! solutions of `existsUnique_order` are the only ones with positive weights (no two weights can be equal), and that the system has no other complex solutions.
* The remarks on real p_j below 2.
* `digitMoment` is a finite mean. The file does not speak of random variables or of the law of a sum.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes less than a minute and ends with `LEAN CHECK PASSED`.
