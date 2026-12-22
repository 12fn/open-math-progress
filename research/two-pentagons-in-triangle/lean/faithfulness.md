# Formal theorem and geometric meaning

The entry point is [Trig.lean](Trig.lean), in namespace `Pent`.

~~~lean
theorem pentagons_in_triangle :
    let q := 2*cos (π/15)
    IsGreatest {v | Possible v} ((3*q^3+11*q^2-11*q-38)/10)
~~~

`IsGreatest` includes membership, hence attainment. The set `Possible` in [Edges.lean](Edges.lean) is independent of the algebraic root, the certificate and the orientation reduction. It uses real numbers throughout. [Main.lean](Main.lean) also proves `sharp` for any root in the specified bracket and `solved` with a strict 20-place interval. [Trig.lean](Trig.lean) verifies the trigonometric root by the multiple-angle identities and strict monotonicity of the quartic.

## Reading the statement

* `Five` maps five cyclic indices to triples of reals. `inside` means that all three entries are nonnegative and sum to one. They are barycentric coordinates relative to three counterclockwise vertices of a unit equilateral triangle.
* `ex` and `ey` are the differences of the first two coordinates to the next vertex. `edgeLength` uses $`\sqrt{x^2+xy+y^2}`$, the Euclidean length in this basis. See [proof §1](../proof.md).
* `regular` asks for all five vertices inside, one strictly positive edge length, and `turns`. The latter says that each successive directed edge equals the previous edge rotated by $`72^\circ`$ counterclockwise. The matrix in `step` uses the positive radicals `C6` and `S6` from §1. The recurrence determines exactly the ordinary regular pentagon from an initial directed side. Every pentagon can be listed in this orientation.
* `Possible` quantifies over two independent such pentagons. It requires real coefficients $`a,b,c`$, not all equal, with $`au_0+bu_1+cu_2`$ on each vertex of the first at most the value on each vertex of the second. Every affine functional on the plane has this representation by its three values at the triangle vertices. This weak separation allows touching. The total is exactly the sum of the two first edge lengths.
* The external geometric dictionary is proved on paper in sections 1 and 3 of [proof.md](../proof.md). In particular the Lean definition uses separated vertex sets. The equivalence to disjoint interiors of the closed convex hulls, and the interpretation of the coordinate metric and turn as Euclidean ones, are mathematical arguments in that file. There is no additional Lean theorem using Mathlib's topological interior or a separate library predicate for regular polygons.

## Proof map

| Files | Contents |
|---|---|
| [Field](Field.lean), [Model](Model.lean) | `P` stores four integer coefficients. `Root.ev_mul` proves the reduction, and `Root.sound` proves a lower bound using integer enclosures for the first three powers of the root. `start` and `finish` give adjacent rows of the vertex table. `d`, `K` and `ev q side` are $`d,K,D`$. |
| [Check](Check.lean), [Rect](Rect.lean) | `pt` is eight times the projection at a grid endpoint. The comparison value $`R`$ is stored times 100, $`H_n`$ times 10000 and the weighted projection times 800. Thus `corner` represents $`10^6`$ times the slack in (2). `Root.corner_ok` proves this test sound. `Root.chord` uses $`(H_h-H_l)^2\le(4-q^2)((h-l)/8)^2`$. On subtracting the interpolated squares, the two quadratic corrections are these sides multiplied by $`\lambda(1-\lambda)`$. This proves the needed chord inequality directly. `Root.rect` interpolates first at fixed $`z`$ and then in $`z`$. |
| [Rows](Rows.lean), [Optimum](Optimum.lean) | `verified` checks the entire list by `decide +kernel`, with concatenation from 0 to 8. `Root.support` proves (1). `Root.upper` uses the budget and cost ordering. `Root.placeA` and `Root.placeB` test all witness vertices. `Root.attain` constructs the reduced optimizer. |
| [Vertices](Vertices.lean), [Equiv](Equiv.lean) | `Piece` allows arbitrary offset triples and real scales. `fits` checks actual vertices, the sector parameter and positive scale. `margins` deduces offset nonnegativity and the scale cap. `reduce` sorts the affine levels by cycling coordinates or swapping pieces and negating the separator. `sorted` handles the order of costs via reflection. `lift_packing` constructs the two offsets of §3. |
| [Edges](Edges.lean), [Sectors](Sectors.lean), [Main](Main.lean) | `Root.turns` and `Root.size` prove the coordinate table yields regular pentagons of the stated lengths. `exists_sector` and `cone` give the converse for any nonzero edge. `march` propagates equality to all vertices. `represent` and `equiv` transfer the result to the five-vertex statement. |

The Python checker and Lean use separate arithmetic implementations. The rectangle data are transcribed in [Rows.lean](Rows.lean). The Lean proof imports no Python output. The full verification command in [RESULT.md](../RESULT.md) checks that both lists agree with the proof, rebuilds the local Lean modules, prints the theorem dependencies and tests a corrupted copy of the Lean rows. The only axioms reported for the final theorem are `propext`, `Classical.choice` and `Quot.sound`.
