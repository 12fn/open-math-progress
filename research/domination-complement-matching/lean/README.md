# The Lean proof

[DominationMatching.lean](DominationMatching.lean) proves in Lean 4 with Mathlib both inequalities of the page for every finite graph: (γ(G) − 1)(γ(G̅) − 1) ≤ μ(G) and 2(γ(G) − 1)(γ(G̅) − 1) ≤ n. It also proves equality in the first one for the 3 × 3 rook graph.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## The statement

Whoever wants to know what is proved has to read `domination_matching` and three definitions. All of them stand near the end of the file. Everything else in the statement is from Mathlib.

| In Lean | Meaning |
|---|---|
| `G : SimpleGraph V`, `[Fintype V]` | A graph with finitely many vertices. `Gᶜ` is its complement |
| `Dominates G D` | Every vertex is in `D` or has a neighbour in `D` |
| `dominationNumber G` | The smallest number of vertices in a set `D` with `Dominates G D` |
| `matchingNumber G` | The largest number of edges in a matching (`Subgraph.IsMatching` of Mathlib) |

The two numbers are defined with `sInf` and `sSup`. The theorems `dominationNumber_isLeast` and `matchingNumber_isGreatest` show that they are a true minimum and a true maximum. The subtraction is that of natural numbers, so 0 − 1 = 0. This matters only for the graph without vertices.

## The theorems

| Theorem | Statement |
|---|---|
| `domination_matching` | (γ(G) − 1)(γ(G̅) − 1) ≤ μ(G) |
| `domination_order` | 2(γ(G) − 1)(γ(G̅) − 1) ≤ n |
| `rook_equality` | The 3 × 3 rook graph has γ(G) = γ(G̅) = 3 and μ(G) = 4 |

## How the proof goes

It follows the page, with these differences.

* **Common neighbours** (`CN G k`): any set of at most k vertices has a common neighbour in G. The conditions (P) and (Q) of the page are `CN Gᶜ p` and `CN G q`.
* **Number of vertices** (`card_ge`). Only n ≥ 2pq is proved. For p, q ≥ 3 the Cauchy–Schwarz step is done with integers (`arith`). For p = 2 the theorem of Jaeger and Payan is not used. Instead the case of 11 vertices with q = 3 gets its own count.
* **Tutte–Berge** (`berge`). Mathlib has Tutte's theorem on perfect matchings. We join d = n − 2m further vertices to everything (`cone`) and use it there. This gives the set S if G has no matching with m edges.
* **The matching** (`main_aux`) is by contradiction, with the cases of Section 4 of the page.

## Not in the file

The bound n ≥ 2pq + 2 and the statement that no other graph with edges has equality.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes less than a minute and ends with `LEAN CHECK PASSED`.
