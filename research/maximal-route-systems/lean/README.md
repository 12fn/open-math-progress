# The Lean proof

[MaximalRouteSystems.lean](MaximalRouteSystems.lean) proves in Lean 4 with Mathlib that the conjecture is false: for every n ≥ 6 there is a connected graph with n vertices that is not bipartite and for which the set of all shortest paths is a maximal route system.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## The statement

Whoever wants to know what is proved has to read the statements of `conjecture_false` and `exists_counterexample` at the end of the file, and the four definitions at its beginning. Everything else in the statements is from Mathlib.

| In Lean | Meaning |
|---|---|
| `IsPathIn G p` | The list `p` is not empty, each vertex is adjacent to the next, and no vertex is repeated |
| `shortestPaths G` | S(G): the paths `p` such that no path with the same first and the same last vertex is shorter |
| `IsRouteSystem G R` | `R` is a set of paths of `G` with the Axioms I to V (`ax1` to `ax5`) of the paper. `α`, `β`, `γ`, `δ` are lists, which may be empty |
| `IsMaximalRouteSystem G R` | `R` is a route system, and every route system that contains `R` is equal to `R` |
| `G.Connected`, `G.IsBipartite` | From Mathlib. Bipartite means that two colours are enough |
| `conjecture_false` | It is **not** true that for all n and all connected graphs `G` on `Fin n`: S(G) is maximal if and only if `G` is bipartite |

## The theorems

| Theorem | Statement |
|---|---|
| `exists_counterexample` | Theorem 1 of the page: a counterexample with n vertices for every n ≥ 6 |
| `Good.maximal` | Theorem 2 of the page, the direction "if". `Good G f` says that `G` is complete multipartite and satisfies the condition (∗). `f v` is the part of the vertex `v`. The theorem also assumes that `G` is connected, which is automatic for two or more parts |
| `isRouteSystem_shortestPaths` | S(G) is a route system for every connected graph |
| `maximal_of_bipartite` | Theorem 3 of the paper: for a connected bipartite graph S(G) is maximal |
| `triangle_not_maximal` | For the triangle S(G) is not maximal |

The last two are known. They are here as a test of the definitions: "maximal" is neither always true nor always false.

## How the proof goes

It follows Section 2.1 of the page: `Good.step1` and `Good.step2` are Steps 1 and 2, and Step 3 is the part `four` in the proof of `Good.maximal`. The graph `K n` has the parts {0}, {1, 2} and {3, …, n − 1}.

## Not in the file

The direction "only if" of Theorem 2, Theorem 3 of the page on blocks, and the results for all small graphs.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes less than a minute and ends with `LEAN CHECK PASSED`.
