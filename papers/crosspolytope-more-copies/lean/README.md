# The Lean proof

[MoreCopies.lean](MoreCopies.lean) proves in Lean 4 with Mathlib the main theorem of the paper for every d ≥ 3, and the values for 12 and 13 octahedra. All definitions are at the top of the file. It contains the file of the [companion paper](https://github.com/12fn/open-math-progress/tree/main/papers/covering-crosspolytope); the definitions are the same.

## What is proved

No `sorry`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
γ_m(K^d) is `coveringFunctional (unitCrossPolytope d) m`: the infimum of all λ > 0 for which at most m translates of λK^d cover K^d.

| Theorem | Statement |
|---|---|
| `coveringFunctional_two_mul_add_five` | γ_{2d+5}(K^d) = (2d−3)/(2d−1) for all d ≥ 3 |
| `isLeast_two_mul_add_six` | For all d ≥ 3, 2d+6 is the least m ≥ 1 with γ_m(K^d) < (2d−3)/(2d−1) |
| `coveringFunctional_two_mul_add_six_le` | γ_{2d+6}(K^d) ≤ (4d−7)/(4d−3) for all d ≥ 4 |
| `coveringFunctional_three_twelve_eq` | γ_12(K³) = 4/7 |
| `coveringFunctional_three_thirteen_eq` | γ_13(K³) = 5/9 |
| `not_colorable_H_five` | The graph H_d has no proper colouring with 5 colours, d ≥ 3 |
| `coveringFunctional_three_eleven`, `coveringFunctional_four_thirteen` | γ_11(K³) = 3/5 and γ_13(K⁴) = 5/7, by short proofs of their own |

## Differences from the paper

* **The two finite statements.** The Lean proof does not use the certificates of this repository and no SAT solver. It has its own search trees, with 1142 nodes for the first statement and about 49,000 for the second. Lean's kernel evaluates them with a checker that is proved correct in the file. So this is a second, separate check of the lower bound for 2d+5 copies.
* **No topology.** The proof counts modulo 2 on the faces of the cube, as in the companion paper, with one more step.
* **Dimension 3.** The weights and the centres are those of the paper. The largest weights 18 and 14 of one open copy are finite checks by the kernel, not the proof by cases of the paper.

## Not in the file

* The rule for adding copies, the link to covering codes and the bounds for 2d+k copies.
* The bounds for 14 to 18 copies in dimension 3.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes about 6 minutes, needs about 6.5 GB of memory, and ends with `LEAN CHECK PASSED`.
