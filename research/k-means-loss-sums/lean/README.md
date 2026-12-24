# The Lean proof

[KVariance.lean](KVariance.lean) proves in Lean 4 with Mathlib that the conjecture D_k(X + Y) ≥ D_k(X) + D_k(Y) of Pärna and Lember is false **for every k ≥ 2**, with laws that have finitely many values and are the same for X and Y. It also proves **Theorem 2** (the lower bound) and **Theorem 4** (the best constant) of the page.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## The statement

Whoever wants to know what is proved has to read the definition of `kVar` and the statement of `exists_same_law`, or only the statement of `exists_random_variables`, which uses no definition of ours.

| In Lean | Meaning |
|---|---|
| `kVar k μ` | D_k for the law `μ`: the infimum, over all `a : Fin k → ℝ`, of the integral of min_i (x − a_i)² |
| `μ ∗ ν` | The convolution of Mathlib (`Measure.conv`), the law of X + Y for independent X and Y |
| `FinSupp μ` | There is a finite set of numbers outside of which `μ` is 0 |
| `Integrable (fun x => x ^ 2) μ` | The second moment is finite |
| `Var[id; μ]` | The variance of the law `μ` |

The page defines D_k as a minimum. The file uses the infimum. It does not prove that the infimum is attained, and does not need it.

## The theorems

| Theorem | Statement |
|---|---|
| `exists_same_law` | **For every k ≥ 2** there is a probability law `μ` with finitely many values and D_k(`μ ∗ μ`) < D_k(`μ`) + D_k(`μ`) |
| `exists_random_variables` | The same with independent random variables X and Y that have the same law and finitely many values |
| `conjecture_false` | The conjecture, as a statement about all pairs of laws with finite second moment, is false for every k ≥ 2 |
| `lower_bound` | **Theorem 2**: 0 ≤ κ ≤ 1 and D_k(X + Y) ≥ (D_k(X) + D_k(Y)) / (1 + √(1 − κ)) for k ≥ 1 and finite second moments |
| `half_bound` | D_k(X + Y) ≥ (D_k(X) + D_k(Y)) / 2 |
| `kVar_one` | D_1 is the variance |
| `bestConst_one`, `half_le_bestConst`, `bestConst_succ_le` | **Theorem 4**: C_1 = 1, and 1/2 ≤ C_k and C_{k+1} ≤ C_k for all k ≥ 1 |
| `bestConst_lt_two`, `bestConst_lt_three` | **Theorem 4**: C_k < 0.81 for all k ≥ 2, and C_k < 0.777 for all k ≥ 3 |
| `valid_bestConst` | The constant C_k is itself allowed: D_k(X + Y) ≥ C_k (D_k(X) + D_k(Y)) |

`bestConst k` is the supremum of all c with D_k(X + Y) ≥ c (D_k(X) + D_k(Y)) for all independent X and Y with finite second moments (`Valid k c`).

For k = 2 the example is the law −1, 0, 1 with the chances 1/6, 4/6, 1/6 (`three`). The file proves D_2(X) ≥ 2/15 and D_2(X + Y) ≤ 62/243. This is enough. That both are equalities is not in the file.

## Where the proof differs from the page

* **The step from k to k + 1 works for all laws with finite second moment** (`step`). The page first goes over to laws with finitely many values. Here, a point near the far value M can serve values x of X only at the cost of the second moment of X outside [−M/8, M/8], and this tends to 0 (`lower_aux`, `tail_tendsto`). The chance of the far value is t⁴ and M = t⁻³, for t = 1/(n + 1).
* **Theorem 2 without a best choice of points.** The page uses that a best choice exists and that its points are the means of the values that they serve. The file takes points that are best up to s², and moves all of them a little towards or away from the mean of X + Y (`nearly_centred`). This gives the equation (1) up to a multiple of s.
* **Theorem 2 without conditional expectations** (`half`). Let R be the error of X + Y, and let EY = 0. For every number l and every fixed y, the values R − l y have the form x − (one of k numbers). So E(R − lY)² ≥ D_k(X). This is one linear inequality for every l, and together they give the inequality (3) (`linear_bound`).
* **The bounds 0.81 and 0.777.** The function `check` goes through all ways to give the values of a law to two or three points, with whole numbers only, and the kernel of Lean evaluates it (`decide +kernel`). There are at most 3⁸ = 6561 ways. `check_sound` proves that this gives a lower bound for D_k.

## Not in the file

Theorem 3 of the page (the failure near the normal law, and in every dimension), the example with the Laplace law, the other laws in the table of Section 2 with their exact values, and the cases of Section 6 other than k = 1.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes less than a minute and ends with `LEAN CHECK PASSED`.
