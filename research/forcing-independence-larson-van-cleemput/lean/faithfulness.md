# What the Lean theorems say

The reference is Larson and Van Cleemput, [*Forcing Independence*, 2013](https://hrcak.srce.hr/file/166555). See [the exact conjecture](../README.md) and [the paper proof](../proof.md). Project declarations below are in namespace `Forcing`.

## Definitions

| Paper | Lean | Interpretation |
|---|---|---|
| Graph | `[Fintype V]`, `G : SimpleGraph V` | Finite vertex type with symmetric, irreflexive adjacency. No connectivity hypothesis. |
| Independent set, §2 | `G.IsIndepSet (I : Set V)` | Pairwise nonadjacency of distinct vertices, via `SimpleGraph.isIndepSet_iff`. The type `Finset V` models finite subsets without repetition. On a finite type every set has such a representation. |
| Maximum independent set, §3 | `G.IsMaximumIndepSet I` | Independent, with cardinality at least that of every independent finset. |
| Independence number | `G.indepNum` | Mathlib's supremum of independence sizes. `maxCard` identifies it with the cardinality of every maximum set. |
| F forces I, §3, p. 470 | `Forces G F I` | I is maximum, F is included in I, and every maximum J containing F equals I. Independence of F follows by inclusion. |
| Graph forcing number | `number G` | Infimum in the natural numbers of cardinalities of F over all forcing pairs (F,I). This single minimum equals the paper's minimum over I of the minimum for I. A maximum exists, `selfForces` makes the set of candidate sizes nonempty, and `achieved` proves attainment. The empty F is allowed. |
| Anti-core empty, §4, p. 472 | `EmptyAntiCore G` | Each vertex belongs to some maximum independent set. |
| Well-covered, §7(2), pp. 474–475 | `WellCovered G` | For every finset S, inclusion-maximality of its underlying set among independent sets implies maximum cardinality. Mathlib's `Maximal` quantifies over all larger sets. |
| Failure of Conjecture 7.1 | `Counterexample G` | Conjunction of empty anti-core, equality of the two numbers, and failure of well-coveredness. |

## Proof map

* [Base.lean](Base.lean) defines the terms. `number_eq_iff_exchange` proves the equivalence between equality of the numbers and the ability to omit any prescribed single vertex of any maximum set while preserving all the others in a second maximum set. The graph number is defined before this characterization is proved.
* [Ten.lean](Ten.lean) uses `Fin 10` with the labels in the certificate. `part` numbers the six cliques from zero. Distinct vertices are adjacent precisely when the indices differ by at most one. `blocks` and `upper` inject an independent set into three blocks. `covers` checks independent triples through every vertex. `alternate` checks a fixed replacement map on vertices and `swaps` proves exchange. `blocked` proves inclusion-maximality of the pair {2,7} against arbitrary supersets. `Ten.alpha`, `Ten.counter`, `Ten.refutation`, `Ten.connected` and `Ten.maxDegree` establish the numerical independence number, the witness, the negation of the universal implication, connectivity and degree. The universal implication ranges over all finite types in `Type`, which already includes the concrete witness.
* [Bound.lean](Bound.lean) proves the general single-vertex replacements and their distinctness in `replaceOne` and `spares`. A `Bad` set is independent with no maximum extension. `Hole` also requires every one-vertex deletion to have a maximum extension, equivalent by downward closure to inclusion-minimality among bad sets. `obstruction` obtains it by minimizing cardinality. `priv` is the set of neighbors adjacent to exactly the specified member of S among the vertices of S. `Hole.four` and `Hole.bound` give the two main counts. `lower` and `atLeastTen` apply to arbitrary finite graphs. `degreeLower` and `subcubic` use the standard decidable adjacency instance for Mathlib's maximum degree, available classically for any such graph.
* [Family.lean](Family.lean) proves the converse by two operations. `expand` replaces each vertex by a clique, using a surjection onto the original vertices. An independent set projects injectively. A section through a prescribed independent set lets one lift exchanges without moving the retained vertices. `baseCase` expands only vertex 0, enlarging the first clique. `step` takes a disjoint sum with a complete graph on Bool. `Realized n k` quantifies over a graph with precisely those two parameters and the counterexample predicate. `spectrum` proves the necessary and sufficient inequalities for all natural n and k.

## Scope and replay

From the workspace root run `FC=~/lean/formal-conjectures ./lean/check.sh`. The runner uses the existing built package directories of FC read-only, resolves the local Lean 4.33.1 toolchain and compiles project modules in order. The finite tables use `decide +kernel`. [Audit.lean](Audit.lean) prints dependencies and conclusion types. The script checks the dependency lists against the requested allowlist and tries two false versions of the ten-vertex certificate. No Python search result, JSON file or external solver enters a Lean proof.

The complete ten-vertex list of maximum sets and its count, the count of smaller maximal sets, the edge count and the separate twelve-vertex scout control are checked by [check.py](../check.py) and justified in the paper proof. The Lean theorems do not need these extra enumerations.
