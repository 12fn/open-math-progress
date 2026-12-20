# Faithfulness of the Lean statement

The target is [Conjecture 2, p. 21](https://mdpi-res.com/d_attachment/mathematics/mathematics-10-00067/article_deploy/mathematics-10-00067.pdf#page=21) of Almalki and Kaemawichanurat, with definitions from Sections 1 and 2 of their paper. The formal statement is `Hex.ConjectureTwo` in [Conjecture.lean](Conjecture.lean). `Hex.refutation` proves its negation. `Hex.certificates` additionally includes the checks of all five coordinate representations.

## Graphs and geometry

* `Graph n` assigns each member of `Fin n` its list of neighbors. Membership is adjacency. Order and repetitions are immaterial. This representation allows a direct kernel calculation.
* In [Lattice.lean](Lattice.lean) a center is a pair of integers in a basis of equal unit lengths making an angle of 60 degrees. `neighbors` lists the six possible adjacent centers. `corners` returns the polygon in cyclic order in coordinates scaled by three. `sides` lists every side in both orientations.
* `treeOrder` starts with a nonempty list. Every center after the first must be new and have exactly one earlier neighbor. This encodes the cell tree by a growth order. `realizes` requires exactly $n$ distinct vertex coordinates and equality of their set with the set of all corners. It checks equality of the full directed edge sets, including the reverse of every side. Thus a realized graph is simple and undirected, and no isolated extra vertices or extra edges can enter via the list representation. The default coordinate for an out-of-range label is never used because of the length condition.
* `Catacondensed` requires the existence of these data. The correspondence with the paper's plane definition is proved mathematically in Sections 2 and 5 of [proof.md](../proof.md). A single tile starts the disk and each new tile shares just one edge. The new perimeter goes through all vertices. Conversely the bounded-face dual of such a system is a tree in the regular tiling and can be ordered by growth. This Euclidean and topological equivalence is outside Lean. For the counterexample only the forward construction is needed.

## Paper figures

The following lists describe how the center lists in [Lattice.lean](Lattice.lean) were chosen. Directions are numbered from 0 (east) counterclockwise in steps of 60 degrees. All start at $(0,0)$.

| Graph | Source and transcription |
|---|---|
| `hOne` | Figure 30(a), p. 20, reflected across the horizontal. Directions $0,1,0,0,0,1,0$. |
| `hTwo` | Figure 30(b), p. 20, same reflection. Directions $0,1,0,0,0,5,0$. |
| `bat` | §4.5, pp. 17–18, Figure 26 with $S(3)$ in place of $S(6)$. Four collinear centers, leaves in directions $2,4$ at the left end and $1,5$ at the right end. |
| `fork` | The new eight-cell system $K$. Directions $0,1,0,0,0$ followed by both possible terminal turns $1,5$ from the last center. |
| `exampleG` | The nine-cell chain. Directions $0,1,0,0,0,1,1,2$. |

Matching the drawings to the three coordinate lists is a human reading of the paper. Lean verifies the coordinates and adjacency data once the lists are supplied. The standalone Python checker independently reconstructs sides and compares the lists of neighbors in [Graphs.lean](Graphs.lean).

## Freeness and the two numbers

* `Induced H G` is existence of an injective vertex function from $G$ to $H$ preserving adjacency in **both** directions of implication. This is exactly isomorphism onto the subgraph induced by the image. `Contains` requires only edge preservation, so its negation for the nine-cell graph gives a stronger conclusion. The two rounds of pruning in [Exclusion.lean](Exclusion.lean) are justified by a theorem about injective edge maps. At equal order an induced embedding is invertible.
* `valid G i f` views a subset as a Boolean characteristic function. `Hex.interpretation` proves that every vertex is selected or has a selected neighbor and, when the flag is true, every selected vertex has only unselected neighbors. Every vertex subset of a finite graph has such a characteristic function. `weight` is the cardinality of the filtered vertex set. `exactNumber` requires both an attaining witness and a lower bound for every valid function. The two modes respectively formalize $\gamma$ and $i$. Both minima always exist on finite simple graphs, since a maximal independent set dominates. The formal conjecture quantifies over any two certified minima and asserts equality.
* The lower bounds in [Minimum.lean](Minimum.lean) use local inequalities on the assignment bits. They hold for every assignment satisfying the indicated subset of the vertex conditions. Each inequality charges the newly introduced vertices plus a potential on the shared edge. Substitution at the actual labels and transitivity cancel the intermediate potentials. Entries on unreachable states can be slack. No correctness assumption on a search algorithm is used. For [Fork.lean](Fork.lean) the first five bounds still apply, and two disjoint terminal hexagons contribute at least four in place of the constant five in the longer chain proof.
* `Hex.eight` gives the eight-cell induced exclusions and exact values. `Hex.counterexample` in [Result.lean](Result.lean) gives the nine-cell subgraph exclusions and exact values. The formal refutation uses the eight-cell system.

The small census, passage from plane systems to lattice data, general word calculation and infinite results are outside this formalization. To reproduce the Lean checks and axiom reports run `FC=~/lean/formal-conjectures ./scope lean/run` from the problem directory. The runner uses Mathlib from that checkout without building or writing there. The local toolchain file matches it.
