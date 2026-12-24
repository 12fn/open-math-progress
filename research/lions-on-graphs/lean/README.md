# The Lean proof

[LionsMoveTogether.lean](LionsMoveTogether.lean) proves in Lean 4 with Mathlib the **Theorem** of the page, for every k ≥ 2: the graph G_k on k + 3 vertices has a non-stacked clearing with k lions, but no polite clearing with k lions, not even with stacking. With k + 1 lions it has a polite clearing. So the converse of Theorem 3.6 of Bertschinger, Reddy and Mann is false.

No `sorry`, no `native_decide`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## The definitions

Whoever wants to know what is proved has to read these definitions, compare them with page 17:2 of the paper, and then read the statement of `nonStacked_but_not_polite`. The game is defined for every graph (`SimpleGraph V`). The lions are numbered from 0 to k − 1, and `pos t l` is the vertex of lion `l` at time `t`.

| In Lean | Meaning |
|---|---|
| `EdgeUsed p q u v` | In the step from the places `p` to the places `q` some lion walks along the edge uv, from u to v or from v to u |
| `Dirty G pos t v` | The vertex v is contaminated at time t. At time 0 these are the vertices without a lion. After a step v is dirty if no lion is on v **after** the step, and v was dirty before, or a neighbour u was dirty before and no lion used the edge uv |
| `IsClearing G pos T` | In each of the steps 1, …, T every lion stays or walks along an edge, and at time T no vertex is dirty |
| `Polite pos T` | In each of these steps at most one lion moves |
| `NonStacked pos T` | At each of the times 0, …, T no two lions are on the same vertex |
| `HasPoliteClearing G k`, `HasNonStackedClearing G k` | There are such walks of k lions, for some T. A polite clearing may be stacked, and in a non-stacked clearing many lions may move at once |
| `lionGraph k` | G_k on the vertices 0, …, k + 2: all edges except the three edges of the triangle 0 1 2 and the edge 3 4. On the page the vertices 0, 1, 2 are called 1, 2, 3, and 3, 4 are called x, y |

The paper says that contamination spreads along every edge to every adjacent vertex, "unless the edge is used by a lion or a lion occupies the adjacent vertex". All moves are at the same time, so we read "occupies" as: after the step. This agrees with Figure 1 of the paper, where a vertex that a lion leaves is contaminated again.

## The theorems

| Theorem | Statement |
|---|---|
| `nonStacked_but_not_polite` | **The Theorem**, for every k ≥ 2 |
| `converse_false` | For every k ≥ 2 it is false that every connected graph with at least k vertices and with a non-stacked clearing with k lions has a polite clearing with k lions |
| `no_polite_clearing` | A criterion for all finite graphs. Let G have at least k + 3 vertices, and suppose that there are no four different vertices a, x, b, y such that none of ax, xb, by is an edge. Then G has no polite clearing with k lions |

Small tests of the definitions:

| Theorem | Statement |
|---|---|
| `path_one_lion` | One lion clears every path, by walking from one end to the other |
| `path_recontamination` | On a path with three vertices the lion goes from the middle to an end. Then the middle is dirty again |
| `not_dirty_of_lion`, `clean_succ` | A vertex with a lion is clean. When everything is clean, it stays clean |
| `lionGraph_two` | G_2 is the complete bipartite graph K_{2,3} |
| `lionGraph_connected` | G_k is connected for k ≥ 2 |

## Where the proof differs from the page

The clearings are those of Section 2 of the page. The proof that no polite clearing exists is a different one, and it is shorter. It goes forwards, not backwards, and it does not need the states S, T, A, B. It shows (`two_dirty`): **at every time at least two vertices are dirty.**

* At the start at least three vertices have no lion, and they are dirty.
* Suppose that two different vertices a and b are dirty before a step, but at most one vertex is dirty after it. A dirty vertex stays dirty if no lion comes. So a lion comes to one of them, say to a, and no other lion moves.
* After the step at least three vertices have no lion, and at least two of them, x and y, are clean. Both were clean before the step, and they are different from a and b.
* No lion walks along an edge between b and x or y. So neither x nor y is joined to b.
* If x is joined to a, then the lion came from x. The same is true for y. So one of them, say x, is not joined to a.
* Now none of ax, xb, by is an edge. In G_k this is impossible: the missing edges are a triangle and one separate edge, and they contain no path with four vertices.

The criterion also applies to K_{2,3} with one more edge between two of the vertices 1, 2, 3, with two lions: there the missing edges are a path with three vertices and one separate edge. (This remark is by hand, not in the file.) This is the second graph with five vertices that the computation on the page finds.

## Not in the file

Theorem 3.6 of the paper itself, and the computation for all graphs with at most five vertices. In the polite clearing with k + 1 lions two lions share a vertex at two moments, as on the page.

## Check it yourself

```sh
FC=/path/to/project ./check.sh
```

`FC` is a Lean 4.33.1 project with a built Mathlib. The check takes less than a minute and ends with `LEAN CHECK PASSED`.
