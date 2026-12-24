# The Lean proof

[Allocation.lean](Allocation.lean) proves in Lean 4 with Mathlib the conjecture of Gavish and Katriel for distinct exposure indices, and the example with equal indices. The definitions are at the top of the file, the main statements in the sections "Main theorems" and "The tie example".

Source: N. Gavish, G. Katriel, *Optimal vaccination at high reproductive numbers: sharp transitions and counterintuitive allocations*, arXiv 2202.03909, Conjecture 1. This is about the equations of a model and no advice on vaccination.

## What is proved

No `sorry`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

| Theorem | Statement | Paper |
|---|---|---|
| `positiveSolution_unique`, `existsUnique_positiveSolution` | At most one solution with all z_j > 0, for every b > 0. Exactly one, for all large b and every allocation. | Lemma 2 |
| `exchange_strict` | Moving vaccine to a group with a lower index lowers the final size, under a condition on b. | Lemma 3 |
| `optimal_fills_by_levels`, `optimal_maximises_linear` | For all large b, and with equal indices allowed, every optimal allocation fills by levels and solves the linear problem. | Theorem 1 (i) |
| `optimal_iff_greedy` | If no level with two or more groups is partly filled, the asymptotic allocation is optimal, and no other one is. | Theorem 1 (ii) |
| `optimal_iff_greedy_of_injective`, `greedy_strictly_best_of_injective` | The same for distinct indices and every coverage. | Theorem 1 |
| `optimal_fillsByLevels_general`, `optimal_iff_greedy_general` | The same if the vaccine factor eps depends on the group. The order is that of eps_j e_j. | Section 5 |
| `greedyAllocation_fin` | The asymptotic allocation is the vector (3) of Gavish and Katriel, if the groups are numbered in strictly increasing order of the index. | Section 1 |
| `tie_equal_split_better`, `tie_corners_not_optimal` | The example with two equal groups that meet only each other: the equal split is strictly better for every b ≥ 36. | Proposition 4 |

In all these theorems the threshold for b comes before the coverage and the allocation, so it does not depend on them.

## Definitions

* `IsModel N D eps`: sizes N_j > 0, a matrix D with entries ≥ 0, indices e_j = (DN)_j > 0, and 0 < eps_j < 1.
* `IsPositiveSolution`: z solves the final size equations and all z_j > 0.
* `IsOptimalAllocation`: the allocation is feasible, it has a positive solution, and no positive solution of another feasible allocation has a smaller sum.
* `greedyAllocation`: each group gets what is left when all groups with a strictly lower index are full.

## Differences from the paper

* The matrix D is any matrix with entries ≥ 0. The form D_jk = σ_j η_k C_jk / N_k is a special case and is not written out.
* The statements are in terms of b = β/γ. That R0 is a fixed positive multiple of b is not formalised.
* The condition on b is a little stronger than condition (C) of the paper. The file only says that a threshold exists. In the example it is explicit.

## Not in the file

* Theorem 5 and Proposition 6 of the paper: the second-order term, and that the equal split is the only optimum.
* The weights w_j, and the remarks on the size of the threshold and on groups without exposure.
* The Lean statement of Google DeepMind was not compared. We know only its description.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes about 10 seconds, needs about 7 GB of memory, and ends with `LEAN CHECK PASSED`.
