# How the Lean statement represents Question 7.3

The reference is [Brandenburg, Curtis, Giardino, Meroni and Padrol, v1](https://arxiv.org/pdf/2610.09939v1), especially §§1, 2.1, 2.3, 3 and 7.1. All names below are in the namespace `Cube`. The final theorem in [Result.lean](Result.lean) is

```lean
theorem question73 : Failure 2 ∧ Failure 3
```

## Objects quantified over

[Section.lean](Section.lean) defines `Ambient c` as $(\mathrm{Fin}\ 4\to\mathbb R)\times(\mathrm{Fin}\ c\to\mathbb R)$. This is the coordinate presentation of $\mathbb R^{4+c}$ in two blocks. The predicate `box c` imposes $0\le x_i\le 1$ on **every** coordinate, precisely the standard cube of §3.

`Section4 S` requires the ambient finrank to be $4+c$, an actual Mathlib affine subspace $H$ with direction of finrank four, $S=\mathrm{box}(c)\cap H$, and $\operatorname{aff}(S)=H$. It additionally requires a presentation of $S$ as the real convex hull of the range of a function on `Fin 11`. The finite hull meets the paper's definition of polytope. This extra witness restricts the existential counterexamples to a small subclass, which suffices to refute class reconstruction. Dimension can even be supplied in advance. The paper allows padding by interior constants in Theorem 7.2.

`Failure c` asserts existence of two such sections with `SameGraph` and with **no** order isomorphism of their face posets. The negation is of `Nonempty (Faces S ≃o Faces T)`. This rules out every face-lattice isomorphism, independently of which graph isomorphism one chose. It refutes the weaker, unlabeled requirement in §1, and thus also the labeled one.

## Identifying faces and the graph

[Geometry.lean](Geometry.lean) defines `Faces S` as the subsets exposed by a scalar affine function nonnegative on $S$, ordered by inclusion. The function must preserve $(1-t)x+ty$ for **all real** $t$ (`LinearOnLines`). This is the ordinary affine condition. Subtract the value at zero to get a function $g$ with $g(0)=0$. Taking $x=0$ gives homogeneity and then $t=1/2$ gives additivity by scaling the midpoint by 2. Conversely every affine function satisfies the condition. Constant zero and one cover the whole and empty faces. A nonconstant function gives the supporting hyperplane at level zero whenever the zero set meets $S$. Every proper nonempty face in §2.1 is of this form by choosing the supporting side, since a hyperplane with points of the polytope on both sides meets its relative interior.

[Incidence.lean](Incidence.lean) defines `PointFace` and `MaxFace` by the order alone. They mean atoms and coatoms. `Nodes` consists of the atoms. `Adj` requires two distinct atoms and a face whose atoms are exactly those two. `SameGraph` is a bijection of nodes preserving and reflecting this relation.

For the dictionary to the dimension-based graph of §2.1, every nonempty face of these finite hulls is the hull of its maximizing or minimizing vertices, by the argument in [proof.md](../proof.md). Each listed vertex is itself a singleton face, exposed by the sum of its tight slacks, which determine it uniquely. Thus the minimal nonempty faces are exactly the singletons, the zero-dimensional faces. A face containing exactly two such singletons is their segment, and a one-dimensional face has exactly two endpoints. This identifies the order definition with the vertex-edge graph. The number of coatoms already distinguishes posets without needing a rank convention for facets. The Python check also computes dimension three for each of the listed facets. These dictionary observations explain the chosen definitions. The Lean theorem uses the order descriptions directly.

## Proof structure and finite data

* [Geometry.lean](Geometry.lean) proves `Cover.faceHull` and `Cover.iso`. In a bounded inequality presentation, it suffices that every feasible point $x$ has a listed point $y$ satisfying the equalities tight at $x$. Unless $x=y$, prolong the ray from $y$ through $x$ up to a new equality. The finite support shrinks. This gives convex generation even on exposed faces. A point with fewest tight rows in a nonempty face has exactly the common tight rows, by the midpoint argument. Ray extension then proves that the face trace is closed under intersection of containing rows. Conversely any such trace is exposed using a sum of slacks. The order isomorphism is with `Cells R`, the closed sets of indices.
* [Incidence.lean](Incidence.lean) proves the graph and coatom tests on this finite representation. `Separates.index` identifies labels with all atoms, `Separates.adj` proves the pair test, and `FacetTest.index` identifies the specified row indices with all coatoms. The comparison uses cardinalities via `differentFacets`.
* [Finite.lean](Finite.lean) stores one natural number per label, with bit $u$ recording tight row $u$. Both columns use the common labeling of the first table of the proof. `sepP`, `sepQ`, `facP`, `facQ` and `graphCheck` check the finite conditions by `decide +kernel`. The two facet index types are `Fin 11` and `Fin 10`. The graph check covers every ordered pair. Counting 29 undirected edges is an additional Python calculation.
* [Example.lean](Example.lean) verifies the masks and feasibility at all listed **real** points by arithmetic and kernel decisions. `LP` and `LQ` are the twelve nonnegative slacks in the proof's row order, with positive factors clearing halves. [Coverage.lean](Coverage.lean) proves coverage by cases at $w=z$ and $x+z=1$, and supplies the two complete `Cover` proofs. Thus the tables are checked against the geometry.
* [Section.lean](Section.lean) proves full affine span in parameter space by ray extension at a strictly feasible point. It transports the hull, dimension and all the exposed faces along the injective affine charts. The inverse on the image projects to the first four coordinates. [Result.lean](Result.lean) builds the four explicit affine maps and proves the cube membership equivalences.

## Replay

From the project root, use `FC="$HOME/lean/formal-conjectures" ./lean/run` with the indicated built tree. The runner uses the pinned Lean toolchain and reads the compiled libraries directly. It elaborates every local module from source, in order. The final command in the theorem file reports dependencies of `Cube.question73`. The root [recheck](../recheck) compares this report with the requested three axioms and tests rejection of a bit flip using [mutate.py](mutate.py). Lean reads no JSON and uses no search code. The Python checker reads no Lean results.
