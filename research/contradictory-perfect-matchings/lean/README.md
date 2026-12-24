# The Lean proof

[ContradictoryPerfectMatchings.lean](ContradictoryPerfectMatchings.lean) proves in Lean 4 with Mathlib that the first conjecture of Little and Rendl is false. For every odd n ≥ 3 it treats the graph with the vertices w₁, w₂, u_1, …, u_n, v_1, …, v_n of Section 2 of [PROOF.md](../PROOF.md). For n = 5 this is the graph with 12 vertices and 20 edges.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## The statement

Whoever wants to know what is proved has to read the statements of `conjecture1_false`, `intractable_iff` and `card_of_intractable` at the end of the file, and these definitions. Everything else in the statements is from Mathlib.

| In Lean | Meaning |
|---|---|
| `IsPerfectMatching G M` | `M` is a set of edges of `G`, and every vertex is in exactly one of them |
| `IsOrientation G D` | `D x y` says that the edge xy goes from x to y. Every edge has exactly one direction |
| `Lists D M l` | `l` writes the edges of `M` in a row, each from tail to head: the k-th edge goes from `l (k, false)` to `l (k, true)`, and every vertex occurs once |
| `HasSign D l₀ M z` | The sign: `z` is the sign of the permutation that takes the row `l₀` to a row for `M`. This is the definition in the paper, where `l₀` is a row for the first 1-factor. Here `l₀` is any row of all vertices. Another `l₀` can only exchange the two signs, and this does not matter, because an intractable set has an even number of members |
| `IsPfaffian G` | For some orientation all perfect matchings have the same sign |
| `EvenCover S` | Property (a): every edge is in an even number of members of `S` |
| `Intractable G D l₀ S` | `S` is a set of perfect matchings with (a), and an odd number of members has a minus sign |
| `Vtx n`, `Arc n`, `NT n` | The vertices, the edges with one direction each, and the graph |
| `Conjecture1` | For every finite non-Pfaffian graph, every orientation and every `l₀`, the least size of an intractable set is 6 |

## The theorems

| Theorem | Statement |
|---|---|
| `conjecture1_false` | Conjecture 1 is false (by the graph with n = 5) |
| `intractable_iff` | For odd n ≥ 3, every orientation and every `l₀`: a set is intractable if and only if its members are exactly all perfect matchings |
| `card_of_intractable` | It has 2n members |
| `not_isPfaffian` | For odd n ≥ 3 the graph is not Pfaffian |
| `no_bound` | For every N there is a non-Pfaffian graph in which every intractable set has more than N members, and there is one |
| `evenCover_eq` | For every n ≥ 3, also even: a non-empty set of perfect matchings with (a) contains all of them |

Three facts of the theory are proved for every finite graph. They also test the definitions.

| Theorem | Statement |
|---|---|
| `HasSign.unique`, `exists_lists` | The sign does not depend on the order in which the edges are written, and every perfect matching has a sign |
| `intractable_change` | An intractable set for one orientation is intractable for every orientation |
| `not_isPfaffian_of_intractable` | A graph with an intractable set is not Pfaffian. This is the easy direction of the criterion of Little (1973) |

## How the proof goes

It follows Section 2 of the page. `isPerfectMatching_iff` finds all perfect matchings. The one difference is in the signs: no circuits are used. Exchanging v_i and v_{i+1} in a row for M_i gives a row for M_i′, if all edges at w₁ and w₂ are directed away from w₁ and w₂. One exchange changes the sign (`lists_swap`). The change to any other orientation is `intractable_change`.

## Not in the file

The second conjecture (on circuits), the graphs G(k, M) with M not empty, and the bounds 6 and 3 for all graphs.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes a few seconds and ends with `LEAN CHECK PASSED`.
