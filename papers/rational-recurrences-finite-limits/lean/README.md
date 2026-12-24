# The Lean proof

[RationalRecurrences.lean](RationalRecurrences.lean) proves in Lean 4 with Mathlib that the solutions converge, and all nine conjectures. It has no `sorry` and uses only the three standard axioms `propext`, `Classical.choice` and `Quot.sound`.

In Lean the sequence starts at index 0. So `x 0, x 1, x 2` are $`x_{-1},x_0,x_1`$ in the paper.

## What the theorems say

```lean
theorem converges_beta_pos {α β γ A B C : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 ≤ γ) (hA : 0 ≤ A)
    (hB : 0 < B) (hC : 0 ≤ C) {x : ℕ → ℝ} (hx0 : 0 < x 0) (hx1 : 0 < x 1)
    (h : ∀ n, x (n + 2) =
      (α + β * x (n + 1) * x n + γ * x n) / (A + B * x (n + 1) * x n + C * x n)) :
    ∃ L, 0 ≤ L ∧ (0 < α → 0 < L) ∧ L * (A + B * L ^ 2 + C * L) = α + β * L ^ 2 + γ * L ∧
      Tendsto x atTop (𝓝 L)
```

| Name in the file | In the paper | Statement |
|---|---|---|
| `period_two` | Lemma 4 | no two different positive numbers p, q, p, q, … |
| `tendsto_of_lyapunov` | Lemma 5 | a function that falls in every step forces convergence; for any continuous f without a two-cycle and with finitely many equilibria in the compact set |
| `converges_beta_zero` | Theorem 1 | β = 0, α, B > 0, γ, A, C ≥ 0, A + γ > 0, positive starting values: the solution tends to the only positive root of Bt³ + Ct² + (A − γ)t − α |
| `converges_of_parity`, `lemma_M` | Lemmas 6 and 7 | the two classes of terms; monotone f |
| `case_I`, `case_II`, `case_III`, `case_IV` | Sections 5 and 6 | the four cases, with B = 1 |
| `star` | the claim (∗) in Section 6 | the main inequality of the hardest case |
| `converges_beta_pos` | Theorem 2 | as printed above |
| `conjecture_2_3`, `conjecture_4_3`, `conjecture_7_1` | Table 1 | starting values ≥ 0, all denominators positive |
| `conjecture_13_1`, `conjecture_14_1`, `conjecture_15_1`, `conjecture_16_1`, `conjecture_18_1`, `conjecture_19_1` | Table 1 | all terms positive |

In each conjecture the equation is written as in the source, its parameters are positive, and the conclusion is that the solution has a finite limit.

## What is not covered

- **The stability** of the equilibrium in Theorem 1.
- **Starting values 0,** except in 2.3, 4.3 and 7.1. For α > 0 the paper covers them with one more sentence.
- **How many equilibria** there are for β > 0, and which one a solution tends to.

## Check it

```sh
export FC=/path/to/project   # a Lean 4.33.1 project with a built Mathlib in .lake/packages
lean/check.sh                # about half a minute, should end with LEAN CHECK PASSED
```

It was compiled with Lean 4.33.1 and Mathlib v4.33.1, commit `0df444a360eaa60ab8c11dca51a86af692955474`. In a project with this version, `lake env lean RationalRecurrences.lean` does the same.

`lean` is taken from [elan](https://github.com/leanprover/elan), also from its default folder. The script builds nothing in the project. It compares everything that Lean prints with [axioms.txt](axioms.txt). So it fails for an error, for a warning, and for any axiom besides the three standard ones.
