# The Lean proof

[SquareOverPrevious.lean](SquareOverPrevious.lean) proves the theorem and both conjectures of the page in Lean 4 with Mathlib. It has no `sorry`, and it uses only the three standard axioms of Mathlib (`propext`, `Classical.choice`, `Quot.sound`). The last lines of the file print them.

In the file the sequence starts with `x 0`, `x 1`. These are the paper's $`x_{-1}`$ and $`x_0`$, so the paper's $`x_k`$ is `x (k + 1)`.

| name in the file | statement |
|---|---|
| `tendsto_equilibrium` | 0 < α < 1, positive starting values: the solution converges to 1/(1 − α) |
| `stable_equilibrium`, `globally_asymptotically_stable` | the equilibrium is stable (in the ε-δ sense), and together with the line above globally asymptotically stable |
| `conjecture_5_6` | 1/4 ≤ α < 1: every positive solution of (5.1) has a finite limit |
| `conjecture_5_7` | 0 < α < 1/4: the basin of attraction of 1/(1 − α) is the union of the sets S_k, k ≥ 2 |
| `basin_eq_iUnion` | the same for 0 < α ≤ 1/4 |
| `basin_eq_quadrant` | 0 < α < 1: the basin is the set of all pairs of positive numbers |
| `S_two` | the set S_2 of the file is the set displayed in Theorem 5.4 of the paper |
| `conjecture_5_7_nested_reading` | Conjecture 5.7, if S_k is defined by the condition on x_k alone |

**How the statements were read.**

- Conjecture 5.7 is printed without a range for α. The file takes 0 < α < 1/4 from Theorems 5.4 and 5.5, since the sets S_k are defined there.
- The paper writes "(x₋₁, x₀) ∈ I" in the definition of S_k and does not say in Section 5 what I is. The file takes all pairs of positive numbers, as in equation (5.1).
- The conjectures and the definitions of the sets were compared with the page images of the paper (pp. 180–182).

**What is not in the file:** the case α ≥ 1 (Lemma 5.3 of the paper), the remark that the printed sets S_k are not nested, the solution that climbs to 10¹¹⁶, and any rate of convergence.

**How to check it.** The file was compiled with Lean 4.33.1 and Mathlib v4.33.1. In a project with this version of Mathlib:

```sh
lake env lean SquareOverPrevious.lean
```

It takes a few seconds and prints the lists of axioms. `check.sh` of the page does not run Lean.

The Lean proof was written by a Claude model (Anthropic). Two other sessions compiled it again. One of them also compared the statements with the page images of the paper.
