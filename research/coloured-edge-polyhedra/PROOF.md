# Five exceptions and a two-pattern repair

**Source (citation).** Ioana Browne and Mircea Draghicescu, [*Building Polyhedra from Polygons with Colored Edges*](https://archive.bridgesmathart.org/2015/bridges2015-455.pdf#page=4), Bridges 2015, pp. 455–458. Conjecture 3, p. 458, reads

> Any convex polyhedron with regular faces can be built with the set that has, for each polygon, a coloring with one R edge and a coloring with two adjacent R edges.

Use the abstract rule on p. 455. Give each undirected edge a single colour shared by both incident faces. Rotations and reflections preserve the patterns. Independent colour exchange on a face is a different physical convention discussed on p. 457. Faces here are the maximal facets of a convex three-dimensional polytope. Their edge lengths agree by adjacency and connectivity.

**Result.** Exactly the five types below fail. If every face must still have one or two reds, the least number of faces with two nonadjacent reds is 2, 8, 5, 2 and 2, in the order of the table. A complete set with two colourings per polygon still exists. On **octagons and decagons only**, replace the adjacent red pair by two reds separated by one blue edge. Keep the single red option everywhere. This changes the fewest possible polygon sizes and moves one red by just one position.

## The obstruction and its size (hand proof)

In a uniformly truncated cube the eight triangles from the old vertices touch only the six octagons. On each octagon the positions facing triangles alternate with those on old cube edges. Thus each octagon supplies at most one red incidence to the triangles, which require at least eight in total. This is a genuine regular-faced example. For a unit cube cut each old edge at distance $x=1/(2+\sqrt2)$ from each end. The new triangle sides $\sqrt2 x$ equal the retained lengths $1-2x$, and the octagons are equiangular.

The truncated dodecahedron has the same alternation with 20 triangles and 12 decagons. Here a corner cut has length $2x\sin54^\circ$ in a unit pentagon, so choose $x=1/(2+2\sin54^\circ)$. The three corner distances agree, the new triangles are equilateral and the old pentagons become equiangular regular decagons.

By the standard [Johnson constructions J68–J70](https://dmccooey.com/polyhedra/JohnsonPage4.html), glue a pentagonal cupola to one decagon, or to two non-neighbouring decagons in the para or meta positions. On the boundary of each removed decagon, five square bases face the original triangles and five triangular sides face the other decagons.

For clarity, the cupola has a regular decagon below a smaller parallel regular pentagon. Between them five squares alternate with five triangles. Each square has opposite edges on the two rims. Here is a check of the alignment. If the cupola triangles faced the original triangles they would be coplanar across the seam. Indeed let $n_1,n_2,n_3$ be outward unit normals at an old dodecahedral vertex. Their mutual dot product is $1/\sqrt5$ by the dual regular icosahedron (normalize the cyclic permutations of $(0,\pm1,\pm(1+\sqrt5)/2)$, taking adjacent vertices at distance 2). The outward truncation normal is parallel to their sum by symmetry. Its angle with the rim normal $n_1$ therefore has cosine $\sqrt{(1+2/\sqrt5)/3}$. For a unit-edge cupola the same cosine for the triangular side is the projection ratio of its altitude onto the rim plane. The top vertex projects radially inward from the rim edge midpoint, giving
```math
\frac{\tfrac12\cot18^\circ-\tfrac12\csc36^\circ}{\sqrt3/2}
=\frac{\cot36^\circ}{\sqrt3}=\sqrt{(1+2/\sqrt5)/3}.
```
Here $\cot^2 36^\circ=1+2/\sqrt5$ follows from $\cos36^\circ=(1+\sqrt5)/4$. Both outward normals tilt from $n_1$ toward the same outside of that rim edge. Equal normals would merge the two triangles, contrary to maximal facets. Hence the alternating square bases must meet the old triangles.

Each remaining decagon still has its original triangle slots alternating with other slots. On each cupola the top pentagon must receive a red from some square. That square cannot also have its opposite base red. Thus at most four of the five squares can supply red incidences to original triangles. This uses only the local structure, so both two-cupola positions obey the same bound.

| Solid | Original triangles | Upper bound on supply | Deficit |
|---|---:|---:|---:|
| Truncated cube | 8 | 6 | 2 |
| Truncated dodecahedron | 20 | 12 | 8 |
| J68, augmented truncated dodecahedron | 20 | 11 + 4 | 5 |
| J69, parabiaugmented truncated dodecahedron | 20 | 10 + 8 | 2 |
| J70, metabiaugmented truncated dodecahedron | 20 | 10 + 8 | 2 |

Even allowing two reds anywhere, each face violating adjacency can increase this upper bound by at most one. A large face can supply at most two, and a cupola can exceed four only by using opposite reds on a square. These faces are distinct. Hence, if every face still has one or two reds, the deficits are lower bounds on the number of faces with nonadjacent reds. Without that cap fewer faces can suffice. The certificates attain all five.

The cap matters. If a face may carry any number of reds, the referee's integer programs give the smaller minima 1, 2, 2, 1 and 1. For example, one octagon of the truncated cube can serve four triangles alone.

## All other types

**Classification (citation).** Use Norman W. Johnson, *Convex Polyhedra with Regular Faces*, Canad. J. Math. 18 (1966), 169–200, and Viktor A. Zalgaller's completeness theorem, *Convex Polyhedra with Regular Faces* (1967, English translation 1969). The [classification summary](https://mathworld.wolfram.com/JohnsonSolid.html) gives the two infinite families, five Platonic, thirteen Archimedean and 92 Johnson types. Reflection makes no difference here.

**Infinite families (hand proof).** Number the side squares of an $n$-prism from 0 around the belt. For even $n$ put red on the top rim at 0 and bottom rim at 1. For odd $n$ use the top rim at 0 and 1 and the bottom at 2. In either case pair the remaining even path of sides consecutively and put red on each pair's common edge. The path may be empty. Every side gets one red. The only cap with two reds occurs at odd $n$, where adjacency is unchanged. For an antiprism the $2n$ belt triangles alternate between the two rims. Choose the rim edges of two consecutive triangles and pair the remaining path as before. All unspecified edges are blue. Both rules work for every $n\ge3$.

**Finite list (exact computation with catalogue citation).** [faces.json](faces.json) lists the 2,833 faces of the 110 solids as cycles of vertex numbers. [check.py](check.py) checks that each list is a closed surface with Euler characteristic 2 and then checks the [red edge certificates](red.json) directly, with no search. For each face it takes the positions of the red edges, including the closing edge. It requires either one position or two at minimum cyclic distance one, changed to distance two for sizes 8 and 10 under the replacement. It checks two incidences per edge and rejects duplicate or nonexistent red edges.

| Catalogue | Original | Replacement |
|---|---:|---:|
| Platonic | 5 | 5 |
| Archimedean | 11 | 13 |
| Johnson | 89 | 92 |

For entries without octagons or decagons the same witness serves twice. The computation also counts the changed faces on the five exceptions. No claim of impossibility here uses a search.

**Where the face lists come from (citation and computation).** The names and the vertex numbering follow David I. McCooey's tables of the [Platonic](https://dmccooey.com/polyhedra/Platonic.html), [Archimedean](https://dmccooey.com/polyhedra/Archimedean.html) and [Johnson solids](https://dmccooey.com/polyhedra/Johnson.html). McCooey credits Loïs Mignard-Debise for gathering the Johnson coordinates. The AI solver's program read those decimal coordinates, joined the vertices at unit distance and traced the faces with integer determinants. The resulting cycles agreed with the incidences published there. The coordinates belong to that site and are not copied here.

**Independent reconstruction (floating-point geometry, exact comparison of the incidences).** The referee built the solids without that site: reflection groups for the Platonic and Archimedean solids, equation solving or explicit coordinates for the sporadic ones, cutting, and gluing for the rest ([audit/solids.py](audit/solids.py)). Gluing stopped at exactly 92 types that are not uniform, and all 110 face lists match those in faces.json one to one up to isomorphism ([audit/audit.py](audit/audit.py)). This agrees with the classification. It does not prove it.

## Minimality (hand proof using the certificates)

The authors seek pieces showing both colours. Even if arbitrary such patterns are allowed on triangles, every triangle still needs a red. Leaving the octagon rule fixed therefore cannot repair the truncated cube. Leaving the decagon rule fixed cannot repair the truncated dodecahedron. Both sizes must change. One substitution per size suffices as proved above. If all old patterns must remain available, adding these two is likewise minimal. Equivalently the least universal upper bound on the shorter cyclic distance of a red pair is two.

If monochromatic pieces are admitted, the question changes. Adding just the all-blue triangle also suffices, as checked by the five `blank` certificates together with the old positives. Zero additions fail. This variant drops the two-colour preference on p. 455.

The counterexamples concern the cyclic restriction. The authors’ Theorems 1 and 2 on colour counts stand unaffected. In particular Theorem 2 allows the two reds in arbitrary positions. The separate triangle-and-square conjecture on p. 456 holds for regular facets by the classification above.

## If faces may swap their two colours

On p. 457 the authors remark that flipping a piece can amount to exchanging the two colours. Under independent colour exchange a computation still finds three exceptions: the truncated cube, the truncated dodecahedron and J68. For J69 and J70 colourings exist. The impossible cases rest on a floating-point integer-programming solver ([audit/colour.py](audit/colour.py)). The truncated cube was also confirmed by complete enumeration ([audit/swap_cube.py](audit/swap_cube.py)). There is no hand proof of this paragraph.
