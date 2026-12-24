# The Lean proof

[SwitchingMaximal.lean](SwitchingMaximal.lean) proves in Lean 4 with Mathlib the two theorems of the page, except for the sentence that the example with seven vertices is the only one.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`. Some finite tables are checked by the Lean kernel (`decide +kernel`).

## The statement

Whoever wants to know what is proved has to read the three definitions at the beginning of the file and the statements of `orders`, `seven` and `many_deletions`.

| In Lean | Meaning |
|---|---|
| `switch G U` | The graph after switching the set `U`: `u` and `v` are adjacent if they are different and either both or none of these two statements is true: "they are adjacent in `G`", "they are on the same side of `U`" |
| `SMaximal G` | No graph `H` that is isomorphic to a switching of `G` has more edges than `G` |
| `del G v` | The graph G − v, as the induced subgraph on all vertices other than `v` |
| `G.induce Wᶜ` | The graph that is left when the set `W` is deleted |
| `W.ncard`, `H.edgeSet.ncard` | The number of elements of `W`, the number of edges of `H` |

`SMaximal` is defined with switching and with the number of edges. The criterion with cuts is a lemma (`smax_iff`). It is enough to look at graphs `H` with the same vertex type, because isomorphic graphs have the same number of edges.

## The theorems

| Theorem | Statement |
|---|---|
| `orders` | For n > 0: there is an s-maximal graph with n vertices such that `del G v` is s-maximal for no `v`, if and only if n = 7, n = 9, n = 11 or n ≥ 13 |
| `seven` | The complement of the 7-cycle (`cycleGraph 7` of Mathlib) is such a graph |
| `many_deletions` | For every k there is an s-maximal graph with 7ᵏ vertices such that, if a non-empty set `W` is deleted and an s-maximal graph is left, then 2 · 7ᵏ ≤ 49 · (number of elements of `W`) |

The number of vertices n = 0 is excluded in `orders`, because a graph without vertices has no vertex to delete.

## How the proof goes

It follows [PROOF.md](../PROOF.md).

* `edges_switch`, `smax_iff`, `smax_induce_iff`, `del_iff`: the criterion for G, for an induced subgraph and for G − v.
* `degree_bound`, `small_aux`, `small_orders`: Section 3, the orders without an example.
* `ext`, `cut_ext`, `smax_ext`: adding pairs, formula (4) and the estimate. `t b = 1` marks the vertices of class 0, and `s b` is the sign.
* `base1`, `table2`, `table16`: the finite tables, for all sets of vertices of the graphs with 7, 14 and 16 vertices.
* `odd_family`, `fourteen`, `K16`, `even_family`: the examples.
* `qq_nonneg`, `core`, `dichotomy`, `cut_lex`, `step`: Section 6. The identity with the weights 1, 2, 4, 4, 2, 1 is found by `linarith` in `core`.

## Not in the file

That the complement of the 7-cycle is the only example with seven vertices, and the numbers in the last paragraph of PROOF.md.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes about a minute and ends with `LEAN CHECK PASSED`.
