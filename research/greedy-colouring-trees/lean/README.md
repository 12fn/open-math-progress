# The Lean proof

[GreedyColouringTrees.lean](GreedyColouringTrees.lean) proves in Lean 4 with Mathlib the **Theorem** of the page and its corollary: for every n ≥ 6 there is a tree with n vertices that has, on average over all orders, fewer vertices with the first two colours than the path with n vertices. Also proved are the formula (1) for the difference D(n) − D(n − 1), D(5) = 0, and the values for n = 7.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## The statement

Whoever wants to know what is proved has to read the statement of `exists_tree_lt_path` and the two definitions `greedy` and `total`. All three stand near the end of the file. Everything else in the statement is from Mathlib.

| In Lean | Meaning |
|---|---|
| `σ : Equiv.Perm (Fin n)` | An order of the vertices 0, …, n − 1. `σ v` is the arrival time of `v` |
| `greedy G σ v` | The colour of `v`: the smallest c ≥ 1 that no neighbour `u` with `σ u < σ v` has |
| `total G` | The number of vertices with colour 1 or 2, summed over all n! orders. This is n! E₂(G) |
| `SimpleGraph.pathGraph n` | The path 0 – 1 – … – (n − 1) |
| `G.IsTree` | G is connected and has no cycle |
| Conclusion | For every n ≥ 6 there is a tree `G` on `Fin n` with `total G < total (pathGraph n)` |

There is no probability in the statement. Division by n! gives the statement about expected values.

## The theorems

| Theorem | Statement |
|---|---|
| `exists_tree_lt_path` | For every n ≥ 6 some tree is below the path |
| `total_spider_lt` | For n = 6 and every n ≥ 8 the spider with legs 1, 2, n − 4 is below the path |
| `total_seven` | For n = 7 the totals are 32022 for the spider with legs 2, 2, 2 and 32172 for the path. Divided by 5040 these are 1779/280 and 383/60 |
| `D_five`, `D_step` | D(5) = 0, and formula (1) of the page for every n ≥ 6. Here `D n` is E₂ of the spider with legs 1, 2, n − 4 minus E₂ of the path |
| `spider_isTree`, `spider222_isTree` | The two graphs are trees |

## How the proof goes

It follows the page, with these differences.

* **Arrival times without measure theory** (`F`). For a function f of the order so far, `F S f` is the expected value of f at time t, if the vertices of S arrive at independent uniform times. It is defined as a polynomial: the sum over all subsets W of S of t^|W| (1 − t)^|S∖W| times the mean of f over the orders of W. At t = 1 it is the mean over all orders of S.
* **One derivative rule** (`F_deriv`). The derivative of `F S f` is the sum over v in S of the expected change of f if v arrives now. The independence of separated parts (`F_mul`) and the recursion (2) of the page (`Split.step`) follow from it by induction.
* **Orders are lists** with the last arrival first. The colour 3 stands for all colours from 3 on. `total_eq` goes back to permutations and to the real colours.
* **The sum over the long leg** (`sig2`, `sig3`, `sig4`) uses the full sum of u_i u_(N−i), which is 2^N u_N, and takes away the terms at the ends.
* **The sign** (`θ_pos`). For n ≥ 11 the step is at most 4/2ⁿ in absolute value, because n² 4ⁿ ≤ 16 n!. As −D(10) > 4/2¹⁰, it follows by induction that −D(n) ≥ 4/2ⁿ for all n ≥ 10. The page uses a geometric series instead.

## Not in the file

The limit of D(n), the table of the smallest trees up to 16 vertices, and the remarks in Section 6 of the page.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes less than a minute and ends with `LEAN CHECK PASSED`.
