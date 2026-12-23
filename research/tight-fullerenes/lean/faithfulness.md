# What the Lean theorem proves

Run from the page directory with `FC=~/lean/formal-conjectures systemd-run --user --scope -q -p MemoryMax=6G bash lean/run.sh`. This imports Mathlib using the prebuilt libraries and compiles the local module in a fresh directory below `lean/`. The final declarations print their axioms.

The reference is [Deza–Dutour, §§1, 3, 7](https://arxiv.org/pdf/math/0212352v2). The declaration in [Tight.lean](Tight.lean) is

```lean
theorem tight_fullerene (n : Nat) (even : Even n) (min : 20 ≤ n) (except : n ≠ 22) :
    TightAt n
```

This is the existence sentence on p. 29 in a dual combinatorial map encoding. All definitions are in [Sphere.lean](Sphere.lean). There is no claim of a Lean proof of the separate necessity result in §3 of [proof.md](../proof.md).

## Decoding the map

* `TightAt n` asks for a number of faces `V` and a map `r` with `Sphere r V n` and no `Railroad r V`. Indices below `V` label primal faces, hence dual vertices. Values of the map outside that range have no significance.
* `r i` lists the neighbors of dual vertex `i` in cyclic order. The fields `degrees` and `simple` say that there are five or six, all distinct, within range and different from `i`. The field `connected` says the closure of 0 under the neighbor relation contains every vertex. Equivalently take the predicate of being reachable from 0.
* `corners` zips this list with its one-step left rotation. The field `triangles` says that an oriented corner `(a,b)` at `i` gives a corner `(b,i)` at `a`. A second application gives `(i,a)` at `b`. These three occurrences give one oriented triangle with vertices `i,a,b`.
* To see why this encodes a triangulation, take one triangle per orbit of three corners just described. Its vertices are distinct. Each neighbor occurs with both a predecessor and a successor, giving precisely two triangles on its edge, with opposite orientations. In particular adjacency is symmetric. At any vertex the two neighbors of a given neighbor in the cyclic list are distinct. This prevents a triangle from also appearing in reverse, while uniqueness of the successor prevents two copies with the same orientation. The links are the single cycles given by the lists. Thus these are the faces of a connected closed simplicial surface.
* `Weight` is the sum of the list lengths. It counts twice the dual edges and three times the dual triangles. The fields `incidence` and `euler` enforce exactly `n` triangles and Euler characteristic `V - 3n/2 + n = 2`. The connected closed surface is therefore a sphere. The simplicial sphere gives a simple polyhedron by Steinitz and polarity. Its skeleton has `n` vertices, all trivalent, and has the face cycles used in the map. Conversely, orienting the dual of any such polyhedron gives the indicated data.
* The preceding topological and polytope interpretation is a **paper argument**. The kernel proves the full rotation-system statement, including connectivity, triangle consistency, size, Euler characteristic and absence of railroads. It does not formalize the classification of surfaces, Steinitz's theorem or polarity. The separate disc proof establishes the sphere property directly for this construction.

## Decoding tightness

`opposite` is false unless the list has length six. It then accepts exactly entries in positions (0,3), (1,4) or (2,5) in either order. These are the opposite edges of the primal hexagon, independently of start and orientation. `Railroad` uses an integer-indexed sequence of in-range faces of positive period, requiring this test on its two neighbors at **every** index. Every railroad in the paper gives such a sequence by repetition. Conversely the sequence traces a closed straight walk. In the graph on primal edges that joins opposite edges of each hexagon, it gives a non-backtracking closed walk, since after crossing a primal edge it uses its other incident face. This graph has maximum degree two, so its component is a circuit. Repetition of faces, including via different opposite pairs, is allowed.

## Proof structure

* `Valid` is a sufficient local condition. It adds adjacency to the next label, which supplies connectivity. It also requires `descent`, meaning that each opposite pair contains a pentagon or a strictly smaller label. `level` assigns a pentagon 0 and a hexagon its label plus 1. The proof `certify` extracts all sphere fields and uses `Nat.find` on the labels attained by a hypothetical railroad. At a least label, both neighbors are hexagons, contradicting descent. This proof does not need the period hypothesis.
* `R p` is the table in §2 of the proof with `p = n/2 + 1`. The reflected middle row is just a cyclic shift. `construction` proves validity and the incidence count for every eligible parameter. The cases `p = 11` and `13 ≤ p < 26` are checked by `small` with `decide +kernel`. For larger parameters the neighbor offsets suffice to separate the left end, middle and right end. The tactic `localCheck` unfolds the definitions and uses the proven row formulas, list simplification and linear arithmetic. The end lemmas split a bounded distance from a pole while leaving the order arbitrary. The incidence count uses induction in `prefixWeight` followed by the seven final rows.
* [Mutation.lean](Mutation.lean) proves acceptance at `p = 13` and rejection after swapping two neighbors at the first pole, also by `decide +kernel`. The independent Python route uses oriented triangles and tracks on primal edges.

