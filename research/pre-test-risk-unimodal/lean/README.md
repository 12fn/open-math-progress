# The Lean proof

[PretestRisk.lean](PretestRisk.lean) proves in Lean 4 with Mathlib the **Theorem** of the page: the function h(λ, α; l, ν) of Venter and Steel rises strictly up to one point λ\* > 0 and falls strictly after it, for all l ≥ 1, α > 0 and 0 < ν ≤ ∞. The other claims of the theorem are included: h(0) < 0, h(λ) → 0 for λ → ∞, and h(λ) > 0 for λ ≥ λ\*.

The statement is about definition (3.8) itself, with random variables U, W, V as in (3.9). The step from this definition to the Poisson average (Lemma 1 of the page) is also in Lean.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## The statement

Whoever wants to know what is proved has to read the definitions `chiSq` and `h` and the statement of `pretest_risk_unimodal`, and compare them with (3.8) and (3.9).

| In Lean | Meaning |
|---|---|
| `chiSq n` | The chi-square law with n degrees of freedom, n a real number: the law `gammaMeasure (n / 2) (1 / 2)` of Mathlib. For n = 0 it is the unit mass at 0 |
| `h P U W V l α lam` | (1/l) E[(λ² − U² − W) · 1{(U + λ)² + W ≤ αlV}], written as an integral over the probability space with the measure `P` |
| `hU` | U has the standard normal law |
| `hW` | W has the chi-square law with l − 1 degrees of freedom. So W = 0 almost surely for l = 1 |
| `hV` | There is a real number ν > 0 such that νV has the chi-square law with ν degrees of freedom, or V = 1 almost surely (this is ν = ∞) |
| `hind` | U, W and V are independent |
| Conclusion | There is `lamStar` > 0 such that h is strictly increasing on [0, `lamStar`] and strictly decreasing on [`lamStar`, ∞). Further h(0) < 0, h tends to 0 at infinity, and h > 0 from `lamStar` on |

## The theorems

| Theorem | Statement |
|---|---|
| `pretest_risk_unimodal` | **The Theorem** of the page |
| `core` | The same for a general law of the threshold αlV on [0, ∞) with a finite mean, if the numbers d_k satisfy the few conditions that Section 3 of the page uses |
| `risk_fixed` | Lemma 1 of the page for a fixed threshold t |
| `sign_pattern` | Section 3: the numbers c_k rise and then fall |
| `poisson_unimodal` | Section 4: a Poisson average of such numbers rises and then falls |
| `hasLaw_chiSq` | A check of the definition: `chiSq n` is the law of the sum of the squares of n independent standard normal variables |
| `exists_variables` | A check of the assumptions: independent U, W, V with the assumed laws exist, for every l ≥ 1 and every law of V |

## Where the proof differs from the page

* **Lemma 1 without the noncentral chi-square law** (`shift_inner`, `symm_inner`, `risk_fixed`). The normal density turns the shift by λ into a factor e^(λU − λ²/2). By the symmetry U → −U, only even powers of λU remain. The power U²ᵏ changes the law of U² + W, up to a constant, into the chi-square law with l + 2k degrees of freedom (`lintegral_pow_chiSq`).
* **No limits of L_k and R_k.** The page shows that L_k − R_k is negative for large k by the limits of both terms. Here it follows from c_k → 0 together with c_k > 0 for k > l/2: such numbers cannot rise forever. That c_k → 0 comes from the inequality (l + 2k) P(χ²_{l+2k+2} ≤ t) ≤ t P(χ²_{l+2k} ≤ t) (`F_succ_le`).
* **The derivative at 0.** That the derivative of l·h with respect to θ = λ²/2 is positive near θ = 0 follows from its value c₁ − c₀ > 0 at θ = 0. The page uses the behaviour of Q near 0.
* **The limit of h at infinity** is taken by dominated convergence in the definition. The bound is 2U² + 2αlV.

## Not in the file

The linear model of the paper and the derivation of (3.7) and (3.8) from the risk of the estimator. The remarks of Section 5 of the page, among them the example of a law of V with two peaks, and the numbers in the tables are also not in Lean.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes less than a minute and ends with `LEAN CHECK PASSED`.
