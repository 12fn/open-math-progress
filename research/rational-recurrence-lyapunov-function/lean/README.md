# The Lean proof

[RationalRecurrence.lean](RationalRecurrence.lean) proves in Lean 4 with Mathlib that the solutions converge. It covers the three conjectures of the page (β = 0) and six more conjectures of the same paper (β > 0). It has no `sorry`, and it uses only the three standard axioms of Mathlib (`propext`, `Classical.choice`, `Quot.sound`). The last lines of the file print them.

| name in the file | statement |
|---|---|
| `converges_beta_zero` | the theorem of the page: α, B > 0, γ, A, C ≥ 0, A + γ > 0, positive starting values. The solution converges to the only positive root of Bt³ + Ct² + (A − γ)t − α |
| `converges_beta_pos` | β, B > 0, α, γ, A, C ≥ 0, positive starting values. The solution converges to a number L ≥ 0 that satisfies the equilibrium equation. If α > 0, then L > 0 |
| `conjecture_4_3`, `conjecture_7_1`, `conjecture_2_3` | equations #15, #18 and #13. Starting values ≥ 0, denominators positive |
| `conjecture_14_1` | equation #25. Positive solutions, as in the text of the paper |
| `conjecture_13_1`, `conjecture_15_1`, `conjecture_16_1`, `conjecture_18_1`, `conjecture_19_1` | equations #24, #26, #27, #29 and #30. Positive solutions, as in the paper |

In each conjecture the parameters that appear in the equation are positive, and the conclusion is that the solution has a finite limit.

**What is not in the file:** the stability of the equilibrium (Section 5 of [PROOF.md](../PROOF.md)), Conjecture 14.1 for starting values that may be 0, and, for β > 0, how many equilibria there are and which one a solution tends to.

**How to check it.** The file was compiled with Lean 4.33.1 and Mathlib v4.33.1. In a project with this version of Mathlib:

```sh
lake env lean RationalRecurrence.lean
```

It takes about half a minute and prints the lists of axioms. `check.sh` of the page does not run Lean.

The Lean proof was written by a Claude model (Anthropic). A second session compiled it again and compared the nine statements with the page images of the paper.
