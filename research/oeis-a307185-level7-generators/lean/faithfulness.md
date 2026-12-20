# What the formal proof covers

Run `FC=~/lean/formal-conjectures bash lean/run.sh` from the task root. The script reads the FC toolchain and Mathlib package paths, builds [Table.lean](Table.lean) locally and checks [Count.lean](Count.lean) with two Lean threads. The large evaluations use `decide +kernel`. Neither Python nor network access is needed for this replay.

In the namespace `LevelSeven` the main statement is

```lean
theorem certificate : (∃ t, Valid t) ∧
    ∀ t, Valid t → answer t = [1,4,65,1993,91454,5539121,415513391]
```

This is a theorem about finite equations and coefficient extraction. The [paper proof](../proof.md) identifies this arithmetic with the graph count. In particular Lean does not define isomorphism of phylogenetic networks, prove the decomposition of the graphs, or verify the sink refinement. The [independent checker](../check.py) covers the refinement.

## Dictionary

The relevant source definition is [Gambette–Berry–Paul, §2.1, Definition 2.1](https://hal.science/lirmm-00371485/document). In the graph interpretation $n$ counts hybrid vertices. It gives the **level** for a generator because the whole graph is biconnected. For the intermediate unrestricted networks it counts hybrids across all components. The allowed indegrees, outdegrees, multiplicities and leaf labels enter through §§1, 4–6 of the paper proof. The equations are derived here and are not asserted to appear in the source.

| Lean | Meaning in [proof.md §8](../proof.md) |
|---|---|
| `Shape` | Multiplicities of cycles of lengths $(1,2,4,8)$, in that order. Longer or nondyadic cycles are unnecessary by the domain bound and the automorphism argument. |
| `size`, `len` | Total labels $\lvert x\rvert $ and total cycles $\ell(x)$. |
| `fac`, `aut`, `choose` | Factorial, $z_x$ and $\binom xy$. The latter is used for submultisets only. |
| `sumTo`, `shapes`, `sub` | Inclusive sum from 0, sum over types of weight at most a bound, sum over submultisets. The nested bounds successively budget for 8, 4, 2, then 1. |
| `Table`, `row` | $A(n,x)$ sums fixed counts over permutations of the $n$ hybrid labels at fixed ordinary leaf type $x$. The supplied witness is indexed first by $n$, then by the number of 8-, 4-, 2-, 1-cycles. Missing entries read as zero and all values on the domain must pass the equations. |
| `treeRhs` | Right side of the tree equation for $2t(x)$, zero at empty type. `half` divides each cycle length by two when all are even. |
| `oneCycle`, `outputs` | $E_i(y)$ and $E(s,x)$. `outputs` starts with fuel $\ell(s)$ and removes one chosen cycle at a time with `first` and `rest`. Hybrid cycles have length at most 4. |
| `attach`, `marked` | The argument $b+v+v+[2]\bigl(s-v\bigr)$ and sum $M$. Doubling only lengths up to 4 fits four coordinates. |
| `contribution` | $C(n,x,s)$. The factorial quotient is the count of ways to choose and permute marked hybrids with type $s$. |
| `scale`, `evenTerms`, `oddTerms`, `equation` | $2t(x)$ equals the tree right side at $n=0$. For $n>0$, (3) moves the empty selection to the explicit term $2^n A(n,x)$. |
| `restrictTo`, `rank`, `Valid` | Only $2n+\lvert x\rvert \le14$ is needed, and references in each equation have strictly lower rank $15n+\lvert x\rvert $. The paper proves this restriction never discards a needed value. Rank below 120 includes the full domain. |
| `productCoeff` | Coefficient in (4), using one positive degree $j$ for the first factor $p(z^d)$ and leaving degree $k-dj$ for the remaining factors. The remaining minimum degree is their total cycle weight. The list of earlier terms starts at degree 1 and reads as zero beyond its end. |
| `side`, `nextCount`, `counts`, `answer` | Even and odd sums of (4), division of their difference by $k!$, iteration in increasing degree, and evaluation through degree 7 on the restricted table. The coefficient at degree $k$ counts orbits by the averaging argument of §1. |

## Proof and mutation checks

* `sum_zero` and `shapes_zero` show that zero sums of errors imply each relevant equation holds. `check_sufficient` turns the finite evaluation into the universally quantified validity predicate.
* `unique` uses strong induction on the rank cutoff. The right sides and the nonleading terms agree by induction, and the leading coefficient is positive.
* `checked` and `result` evaluate the witness. `certificate` transfers the answer to any valid table. `exact_steps` checks the cross-multiplied final extraction in every degree 1 through 7.
* `damaged` adds one at $(7,\varnothing)$. `detects_mutation` shows the level-7 discrepancy sum is nonzero, and `mutation_invalid` proves that this altered table fails validity.

The data file can optionally be regenerated from the rational series by `lean/table.py`. Its contents are only a witness. Table generation has no role in the trust required for the kernel proof.
