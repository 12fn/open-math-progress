# Lean definitions against the paper

Lean 4.33.1 with Mathlib. The source is [arXiv:1109.5466](https://arxiv.org/abs/1109.5466). The definitions are in [Model.lean](Model.lean), the main theorem is in [Main.lean](Main.lean). The files `ValuesA1` to `ValuesA5` and `ValuesB1` to `ValuesB5` hold the exact values of the placements at the two parameter points, and `BestA` and `BestB` conclude which placement is optimal there.

| Paper | Lean | Comment |
|---|---|---|
| $`M`$ sensors, $`N`$ sites | `Fin M`, `Fin N` | |
| position vector $`(u_1,\ldots,u_M)`$ | `u : Fin M → Fin N` | site of each sensor |
| $`P_F`$, $`P_D`$ | reals `f`, `d` | the conjecture quantifies over $`0\le f<d\le1`$ |
| law of the readings, given the source's site | `prob f d u i y` | product over sensors: `d` or `1-d` at the source's site `i`, `f` or `1-f` elsewhere |
| decision rule | `δ : (Fin M → Bool) → Fin N` | deterministic; a randomised rule is an average of these and cannot do better |
| probability of error, uniform source | `errorProb` | $`\frac1N\sum_i\Pr(\delta(Y)\ne i\text{ given }X=i)`$ |
| optimal placement | `IsOptimal f d u` | some rule for `u` is at least as good as every placement with every rule |
| placement vector in $`\Lambda_M`$ | `occupancy u` | multiset of the $`N`$ site counts, zeros included; the paper sorts it |
| majorization | `Majorizes a b` | equal sums, and each sum of the $`k`$ largest entries of `b` is at most that of `a` |
| Conjecture 5.1 for $`(M,N)`$ | `Conjecture51 M N` | a set `O`, pairwise comparable, containing an optimal placement for every $`(f,d)`$ in range |

`O` ranges over all sets of multisets, not only partitions of $`M`$. That makes `Conjecture51` weaker, so its negation is at least as strong as the negation of the paper's statement.

## Theorems

* `not_conjecture51_nine (N) (hN : 9 ≤ N) : ¬ Conjecture51 9 N`, the main result.
* `exists_isOptimal`: optimal placements always exist, so the refutation is not vacuous.
* `conjecture51_one`: the conjecture holds for $`M=1`$, so the definition can be satisfied.

Axioms of all three: `propext`, `Classical.choice`, `Quot.sound`. `Main.lean` prints them. There is no `sorry`, no `native_decide` and no added axiom. Finite checks use `decide +kernel`.

## How to repeat it

`bash lean/run.sh` compiles the 14 files, compares the printed axioms with the list above, and replays the compiled files with `leanchecker`. It also changes one value by 1, and one optimal placement to another, and requires Lean to reject both. Set `FC` to a project with Lean 4.33.1 and a built Mathlib (we used the one tagged v4.33.1). The script writes only to a temporary folder.

## Not formalised

$`M\le8`$, all $`M\ge10`$, Proposition 3.2, sections 7 and 8 of [proof.md](../proof.md), [equal-sites.md](../equal-sites.md), and [discounts-and-large-numbers.md](../discounts-and-large-numbers.md).
