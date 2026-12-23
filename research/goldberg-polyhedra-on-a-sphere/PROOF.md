# Proofs: Goldberg polyhedra on a sphere

**Words.** G is the graph of a Goldberg polyhedron: its corners and edges. Three edges meet at each corner. T = m² + mn + n². The *small faces* are the 12 pentagons, 6 squares or 4 triangles; all other faces are hexagons. A *cut* is the set of edges between a set A of corners and the rest, where A and the rest are not empty. *Inscribed* means: convex, with flat faces, and with all corners on one sphere.

**The dual graph.** D has one point for each face of G, and joins two points if the faces share an edge. It can be drawn like this. Let L be the lattice of the centres of the hexagons in the usual hexagonal tiling, with neighbours at distance 1. Take an equilateral triangle with corners in L whose side is the vector (m, n), that is m steps in one direction and n steps in the direction turned by 60°. Its side has the length √T. Put a copy of this triangle with its lattice points on each face of the icosahedron, octahedron or tetrahedron with edge √T. The points of D are the lattice points on the surface, the edges of D are the unit edges of the lattice, which may be bent over an edge of the solid, and the faces of D are the unit triangles of the lattice. These correspond to the corners of G. A corner of the solid (we call it a *cone point*) has 5, 4 or 3 neighbours in D, every other point has 6. Two cone points have at least the distance √T.

## 1. The known theorem

**Theorem R** (Rivin; announced by Hodgson, Rivin and Smith 1992; quoted here, not read in the original). *Let G be the graph of a convex polyhedron. There is an inscribed polyhedron with the graph G if and only if there are numbers w(e), one for each edge, with*

1. *0 < w(e) < 1/2,*
2. *the sum of w over the edges at each corner is 1,*
3. *the sum of w over every other cut is larger than 1.*

*Given w, the polyhedron is unique up to the motions of hyperbolic space (reflections included), if the inside of the sphere is taken as Klein's model of this space.*

Here 2πw(e) is the outer angle between the planes of the two faces at e, measured in hyperbolic space. It is also the angle between the circles in which these planes cut the sphere.

Condition 3 is needed only for cuts that correspond to a simple closed path in D. Every other cut is a disjoint union of at least two of these, and its sum is then at least 2.

**Symmetry.** Let w be unchanged by a group Γ of symmetries of the graph G. Each g in Γ gives the same polyhedron with other names of the corners and the same w. By the uniqueness, g comes from a motion of hyperbolic space. It is the only one, because a motion that fixes four points of the sphere not in one plane is the identity. So Γ acts as a finite group of motions, and such a group has a fixed point. Move this point to the centre of the ball. Planes stay planes and the sphere stays the sphere, and now all motions in Γ are ordinary rotations about the centre, reflections in planes through it, or products of these.

## 2. The dual graph is a proper graph

**Lemma 1.** *For T ≥ 3, D has no loops and no double edges.* So D is a simple triangulation of the sphere, and G is the graph of a convex polyhedron. (This is well known. We include a proof.)

*Proof for the icosahedron and the octahedron.* Take a unit edge PQ of the lattice and unfold the faces of the solid that it crosses. *It meets the inside of at most two faces.* If it met three in a row, they would have a common corner c, and the edge would cross the whole middle face near c. So the angle PcQ would be more than 60°. The points P and Q are lattice points different from c, so |cP| ≥ 1 and |cQ| ≥ 1, and then |PQ|² > |cP|² + |cQ|² − |cP||cQ| ≥ 1, a contradiction. So every edge is a straight segment in the unfolded rhombus of two adjacent faces. In particular it is not a loop, and it is determined by its ends and the rhombus.

Let two different edges join P and Q.

- If P and Q lie in a common face, their straight distance is at least 1. A path of length 1 between them is then this straight segment, so the two edges are equal.
- Now let P and Q lie in no common face. Then the edges cross different edges of the solid. Let the first go from the face F to the face F′.
  - *P lies inside the face F.* Then both edges start in F, and Q lies in two different neighbours of F. Two neighbours of F have only one point in common, and it is a corner of F. So Q is in F, a contradiction. The same holds with P and Q exchanged.
  - *P is a cone point.* The union of the closed faces at P does not have Q in it. So the path has at least the length √T·√3/2 ≥ 3/2, a contradiction. The same holds for Q.
  - *P lies inside an edge E₁ of the solid, and Q inside an edge E₂.* E₁ is a side of F and E₂ is a side of F′. Let E be the common side of F and F′. It is different from E₁ and from E₂, because there is no common face. If E, E₁, E₂ have a common corner c, then the angle PcQ is 120° and |PQ| ≥ √3. Otherwise E₁ and E₂ are opposite sides of the rhombus, and their distance is √T·√3/2 ≥ 3/2. Both are contradictions. ∎

*Proof for the tetrahedron.* See Section 4. ∎

## 3. Icosahedral and octahedral types

**Lemma 2.** *Let D be a simple triangulation of the sphere in which every point has 4, 5 or 6 neighbours, and no face has three corners with 4 neighbours. Then every closed path of length 3 in D is a face.*

*Proof.* Let abc be a closed path of length 3 with points on both sides. For each of its corners, count the neighbours in the closed inner side (path included) as "in" and in the closed outer side as "out". Then in + out − 2 ≤ 6. All these numbers are at least 3: if a has no neighbour strictly inside, then the face inside at the edge ab is abc, and nothing is inside.

Among all such paths and their sides, take one with the smallest number of points inside.

*All "in" numbers are at least 4.* Suppose a has only one neighbour x inside. Then abx and acx are faces, so xbc is a closed path. If it is a face, x has 3 neighbours, which is not allowed. If not, it has fewer points inside, against the choice.

*Claim: there is no closed path abc with points outside and all three "in" numbers at least 4.* We use induction on the number of points outside. The "out" numbers are 3 or 4.

(i) *All three are 4.* The outer faces at the edges ab, bc, ca have third corners r, p, q. The outer neighbours of a are exactly r and q, those of b are r and p, those of c are p and q. So p, q, r are different, and any two of them are joined. If pqr is a face, then p has the neighbours b, c, q, r only, and in the same way q and r have 4 neighbours. Such a face is excluded. If pqr is not a face, it is a path with fewer points outside, and p, q, r have the "in" number 4 for it. This is impossible by induction.

(ii) *One of them, say at a, is 3.* The only outer neighbour x of a is joined to b and c. If xbc is a face, x has 3 neighbours, which is not allowed. If not, look at the path xbc. For it the "in" numbers of b and c have grown by 1 and are at least 5, so their "out" numbers are 3. So b has only one neighbour y outside xbc, and c has only one. The outer face at the edge bc has a third corner that is a neighbour of both, so both are y. Then bxy, bcy and cxy are faces, and y has 3 neighbours, which is not allowed. ∎

The condition on the faces is needed: two octahedra glued along a face have 9 corners with 4 or 6 neighbours, and a closed path of length 3 between them.

**Theorem 1.** *Every icosahedral and every octahedral Goldberg type (m, n) has an inscribed polyhedron with all symmetries of its graph.*

*Proof.* For T = 1 these are the regular dodecahedron and the cube. Let T ≥ 3. Two cone points have distance √T > 1, so they are not neighbours. By Lemmas 1 and 2 every closed path of length 3 in D is a face. So every cut that is not the cut at one corner and corresponds to a simple closed path has at least 4 edges. Put w = 1/3 for every edge. Condition 1 is clear, the sum at each corner is 3 · 1/3 = 1, and every other cut has at least the sum 4/3. Use Theorem R. The numbers w are unchanged by all symmetries of the graph. ∎

The same proof works for every polyhedron with only pentagons and hexagons and three edges at each corner.

**Theorem 2.** *For every icosahedral or octahedral type with T = 3 or T ≥ 7 there are infinitely many inscribed polyhedra with all rotations of the solid, no two of them similar. For T = 1 and T = 4 there is only one, up to size and reflection.*

*Proof.* Let Γ be the group of the rotations of the solid, of order N = 60 or 24. G has NT/3 corners and NT/2 edges. A rotation that maps a corner of G to itself has its axis through the middle of a face of the solid. This middle is a lattice point if m ≡ n mod 3, that is if T is divisible by 3. Otherwise it is the middle of a unit triangle, so N/3 corners of G lie on these axes, and T ≡ 1 mod 3. A rotation that maps an edge to itself is a half-turn about the middle of an edge of the solid, that is, about the point (m, n)/2. This is the middle of a unit edge if and only if m and n are not both even, that is if T is odd; then there are N/2 such edges. By counting, the number of classes under Γ is

| | corners | edges |
|---|---|---|
| T divisible by 3 | T/3 | |
| T ≡ 1 mod 3 | (T + 2)/3 | |
| T odd | | (T + 1)/2 |
| T even | | T/2 |

Numbers w that are unchanged by Γ are one unknown for each class of edges. Condition 2 is one linear equation for each class of corners. So the solutions form a space of dimension at least (edge classes) − (corner classes), and w = 1/3 is one of them. The other conditions are strict inequalities, so they hold near w = 1/3. For T > 4 the difference is at least T/2 − (T + 2)/3 = (T − 4)/6 > 0, and for T = 3 it is 2 − 1 = 1. Different w give polyhedra that are not similar, up to the finitely many ways to rename the corners.

For T = 1 there is one class of edges, so w = 1/3. For T = 4 there are two classes of corners: the N/3 corners on the axes, whose three edges form one class, and the N corners of the small faces, with two edges at the small face and one edge of the other class. So 3w₂ = 1 and 2w₁ + w₂ = 1, and w = 1/3 is the only solution. A polyhedron with all these rotations has weights that are unchanged by them, so by Theorem R it is this one up to a motion of hyperbolic space. The motion carries the group of the rotations of one polyhedron to that of the other. Both groups fix only the centre of the ball, so the motion fixes the centre and is an ordinary rotation or reflection, or a product of these. ∎

The number of free parameters is at least the difference in the proof, for example 1 for T = 7 and 2 for T = 9 and T = 12.

**Addition: with the mirrors.** *If n = 0 or m = n, the graph also has the reflections of the solid. With all these symmetries there are still infinitely many inscribed polyhedra, no two of them similar, except for T = 1 and T = 4.*

*Proof.* Let Γ′ be the group of all rotations and reflections of the solid, of order 2N. As before it is enough that Γ′ has more classes of edges than classes of corners. Let E and V be the numbers of classes of edges and corners under Γ, from the table. A class under Γ′ is one class under Γ or the union of two. It is one class exactly if some element of Γ′ that is not a rotation maps a member x of the class to itself. Such an element keeps the middle of x in its place, so it is a reflection, and the middle of x lies on a mirror. On the other hand, if the middle of x lies on a mirror, the reflection maps x to itself, because different edges have different middles, and so have different unit triangles. Let e and v be the numbers of the classes of edges and corners with the middle on a mirror. Then the numbers of classes under Γ′ are (E + e)/2 and (V + v)/2.

The mirrors cut each face of the solid into 6 equal triangles. Every class with the middle on a mirror has exactly one middle on the boundary of one such triangle. This boundary consists of half an edge of the solid and of two pieces which together are as long as one median of the face, and which carry the same points as a median. So we count on half an edge and on one median, and count the middle of the edge, where both meet, only once.

*n = 0.* The half edge has the length m/2 and runs along unit edges. It contains no middle of a unit triangle, and the middles of unit edges at the distances 1/2, 3/2, … ≤ m/2 from the cone point. The median has the length m√3/2 and is perpendicular to unit edges. It contains the middles of unit edges at the odd multiples of √3/2, and between two neighbouring multiples of √3/2 exactly one middle of a unit triangle. So v = m. If m is even, e = m/2 + m/2 = m. If m is odd, e = (m + 1)/2 + (m + 1)/2 − 1 = m, because the middle of the edge was counted twice. So the difference under Γ′ is (E − V)/2.

*m = n.* Now the half edge has the length m√3/2 and is perpendicular to unit edges, and the median has the length 3m/2 and runs along unit edges. So v = m. If m is even, e = m/2 + 3m/2 = 2m. If m is odd, e = (m + 1)/2 + (3m + 1)/2 − 1 = 2m. So the difference under Γ′ is (E − V + m)/2.

By the proof of Theorem 2, E − V > 0 for T = 3 and T > 4. So both differences are positive for these types. For T = 1 and T = 4 the only solution of Theorem 2 has all symmetries. ∎

For example, the type (8,0) has 20 classes of edges and 15 classes of corners under Γ′. These are the numbers of unique edges and vertices in the paper of Liu, Lee, Rezaee Javan and Xie.

## 4. Tetrahedral types: closed paths of length 3, and the type (2,0)

Let Λ be the lattice generated by the vectors (m, n) and the same vector turned by 60°. Rolling a tetrahedron with edge √T over the plane shows: its surface is the plane, where points are identified that go into each other under the half-turns x → 2μ − x about the points μ of Λ and the shifts x → x + 2λ with λ in Λ. These motions map L to itself. The points of Λ are the four cone points.

**Lemma 3.** *Let T ≥ 3. Then D has no loops and no double edges. The closed paths of length 3 in D are the faces and, for each of the four cone points, the path through its three neighbours.*

*Proof.* A closed walk of length k in D is a walk of k unit steps in L from x to g(x), where g is one of the motions. If g is a shift that is not the identity, then |x − g(x)| ≥ 2√T > 3, so k > 3. If g is the identity, the walk is closed in L. If g is the half-turn about μ, the sum of the steps is 2(μ − x), an element of 2L. The unit steps are ±u₁, ±u₂, ±u₃ with u₁ + u₂ + u₃ = 0, and u₁, u₂, u₃ are the three nonzero elements of L/2L.

*k = 1.* One step is not in 2L, and it is not closed in L. So there are no loops.

*k = 2.* If the walk is closed in L, it goes forth and back on one edge. If g is a half-turn, the two steps e, e′ are equal up to sign. If e′ = −e, the walk goes back on the same edge. If e′ = e, then x + e = μ, and the second edge is the image of the first one under the half-turn, so it is the same edge of D. So there are no double edges.

*k = 3.* If the walk is closed in L, it goes round a unit triangle. Let g be the half-turn about μ. The sum of the three steps is in 2L, so they are ±u₁, ±u₂, ±u₃ in some order. If all signs are the same, the sum is 0, so x = μ, and the walk goes round a unit triangle. Otherwise the sum is ±2uᵢ for one i, so x is a neighbour of μ. We may start the walk at each of its three points, and g is still the half-turn about μ. So either it is a unit triangle, or all three points are neighbours of μ. A cone point has only three neighbours in D. ∎

The path through the three neighbours of a cone point μ is not a face. It corresponds to the cut formed by the three edges of G that leave the triangle at μ. We call it a *triangle cut*.

**A direct inequality.** The next lemma is one half of condition 3 for triangle cuts. We prove it by hand, so that Theorem 3 does not depend on a theorem that we have not read.

For an inscribed polyhedron let 2πw(e) be the outer angle at e between the circles of the two faces. *The sum of w at a corner v is 1*: project the sphere from v to a plane. The projection keeps angles between circles. The circles of the faces at v become lines, and all other corners lie on one side of each of them. So the lines bound a convex polygon, its corners are the images of the neighbours of v, and the outer angle at the image of u is 2πw(vu). The outer angles of a convex polygon have the sum 2π.

**Lemma 4.** *Let xyz be a triangular face of an inscribed polyhedron that is not a tetrahedron, with three edges at each of the corners x, y, z. Let xx′, yy′, zz′ be the three edges that leave the face. Then w(xx′) > w(yz), and w(xx′) + w(yy′) + w(zz′) > 1.*

*Proof.* Project from x. The three faces at x become the sides of the triangle x′yz, with the inner angle π − 2πw(xx′) at x′. All other corners lie in this triangle. Let K be the circle of the other face at the edge yz. This face does not have x as a corner, so one side of its plane contains x and all other corners, and after the projection the disc bounded by K has no corner inside. The point x′ is not on K. Otherwise x′ is a corner of this face K, and it is a corner of the face through x and y. These two faces share the edge yy′, and no other corner than y and y′, so x′ = y′. In the same way x′ = z′, and the polyhedron is the tetrahedron xyzx′. So x′ lies outside the disc.

The inner angle of the polyhedron at the edge yz is the angle at y of the region above the line yz and outside the disc. It is π − 2πw(yz), so the disc takes the angle 2πw(yz) above the line. By the theorem on the inscribed angle, the segment yz is seen from the points of K above the line under the angle π − 2πw(yz), and from points above the line outside the disc under a smaller angle. So π − 2πw(xx′) < π − 2πw(yz). This is the first inequality.

Let S be the sum of w over the sides of the triangle xyz and C the sum over the three edges that leave it. The sums at x, y, z give C + 2S = 3. The first inequality for x, y and z gives C > S. So 3C > C + 2S = 3. ∎

**Theorem 3.** *No polyhedron with the graph of the chamfered tetrahedron, type (2,0), is inscribed, symmetric or not.*

*Proof.* The polyhedron has 16 corners: 12 on the four triangles, and 4 others. Each of the 4 others has one edge to each of three triangles. (In the picture of the dual graph, the side of the large triangle is 2. It is divided into 4 unit triangles. The three at its corners belong to corners of G on small faces, the middle one to one of the 4 others.) So the same 12 edges are the edges at the 4 other corners and the edges that leave the 4 triangles. Counted at the 4 corners, their weights have the sum 4. Counted at the 4 triangles, each triangle gives more than 1 by Lemma 4, so the sum is more than 4. ∎

## 5. All other tetrahedral types

**Theorem 4.** *Every tetrahedral Goldberg type except (2,0) has an inscribed polyhedron with all symmetries of its graph.*

*Proof.* T = 1 is the regular tetrahedron and T = 3 the truncated tetrahedron with regular faces, one of the Archimedean solids. The next value is T = 4, the type (2,0). Let T ≥ 7.

w = 1/3 is not allowed, because a triangle cut would have the sum exactly 1. We change it a little. *We look for numbers d(e) with the sum 0 at each corner and a positive sum over each triangle cut.*

Let xyz be the triangle at the cone point μ, and xx′ one of the edges that leave it. The three hexagons that touch the triangle have an outer boundary W. It is a closed walk of 9 edges through x′. Indeed, in the plane the six hexagons round the hexagon of μ have an outer boundary of 18 edges, and the half-turn about μ identifies opposite points. *No corner on W belongs to a small triangle.* A corner on W is a unit triangle of L that does not have the corner μ, but has a corner at distance 1 from μ. So all its corners have a distance at most 2 from μ. The other points of Λ have at least the distance √T ≥ √7 > 2.

Start with d = 0 and make these changes:

- add 2 at the edge xx′, −1 at xy, +1 at yz, −1 at zx;
- walk once round W from x′ and add −1, +1, −1, …, −1 to its 9 edges in turn.

The sum at x is 2 − 1 − 1 = 0, at y it is −1 + 1 = 0, at z it is 1 − 1 = 0. Each time the walk W passes through a corner, it adds −1 + 1 = 0. At x′, where it starts and ends, it adds −2, and the edge xx′ adds 2. So all sums at corners are 0. The sum over the triangle cut of μ is 2, because the edges of W have no end on a small triangle. For the same reason the sum over the other three triangle cuts is 0.

Add up these numbers for the four cone points. Now every triangle cut has the sum 2. Take the mean over all symmetries of the graph; the symmetries only permute the triangle cuts, so these sums stay 2.

Put w = 1/3 + εd with a small ε > 0. Conditions 1 and 2 hold. Triangle cuts have the sum 1 + 2ε > 1. By Lemma 3 every other cut that is not at a single corner and corresponds to a simple closed path has at least 4 edges. Its sum is near 4/3 or larger, so it is larger than 1 if ε is small. Use Theorem R. ∎

## 6. The type (2,1) by hand, with two edge lengths

This section uses no quoted theorem on inscribed polyhedra. It gives the polyhedra of type (2,1) with w = 1/3, and explains why they have only two different edge lengths.

**Theorem 5.** *Let k = 5 (icosahedral) or k = 4 (octahedral). There is an inscribed polyhedron of type (2,1) with all rotations of the solid, in which the edges of the pentagons (squares) have one length t and all other edges have one length s. All hexagons are congruent, and each has a mirror line.*

*Proof.* In type (2,1) every hexagon has exactly one side in common with a small face: the cone points have distance √7 > 2, so no hexagon touches two small faces, and 12 · 5 = 60 and 6 · 4 = 24 are the numbers of the hexagons. So we look for hexagons on the unit sphere, with great circle arcs as sides, that have five sides σ and one side τ, and whose corners lie on a circle. Let ρ < 90° be the radius of this circle on the sphere, and let the sides σ be seen from its centre under the angle 2η, so τ is seen under 2η′ with

```math
\eta'=180^\circ-5\eta .
```

*First condition:* the angle between two sides σ is 120°. The triangles from the centre then have the angles 60°, 60° at the sides σ, and the rules for right-angled spherical triangles give

```math
\cos\eta=\tfrac{\sqrt3}{2}\cos\tfrac{\sigma}{2},\qquad \cos\rho=\frac{\cot\eta}{\sqrt3}.\qquad(1)
```

The triangle over the side τ has the angle φ at its two other corners, and

```math
\cot\varphi=\cos\rho\,\tan\eta',\qquad \sin\tfrac{\tau}{2}=\sin\rho\,\sin\eta'.\qquad(2)
```

So the hexagon has the angle 60° + φ at the ends of τ. The regular k-gon with the side τ has the angles 2ψ with

```math
\sin\psi=\frac{\cos(180^\circ/k)}{\cos(\tau/2)}.\qquad(3)
```

*Second condition:* two hexagons and a small face fit together at a corner, 2(60° + φ) + 2ψ = 360°, or

```math
\varphi+\psi=120^\circ.\qquad(4)
```

By (1)–(3) both φ and ψ are continuous functions of η for 30° ≤ η ≤ 36°. Here (3) has a solution, because sin(τ/2) ≤ sin η′ ≤ 1/2 and so cos(τ/2) ≥ √3/2 > cos(180°/k). For η = 30° we have ρ = 0, τ = 0, φ = 60°, and ψ = 90° − 180°/k = 54° or 45°. So φ + ψ < 120°. For η = 36° we have η′ = 0, τ = 0, φ = 90° and the same ψ. So φ + ψ = 144° or 135°. Hence (4) holds for some η between 30° and 36°.

Now glue the hexagons and small faces by the plan of the type (2,1), with the side τ of each hexagon at the small face. At a corner on no small face three hexagons meet, and none of the three edges is τ. So the angles are 3 · 120° = 360°. At the other corners the sum is 360° by (4). So we get a closed surface which looks like the unit sphere near every point. It is closed and simply connected, so it is the unit sphere. The corners of each face lie on a circle, so in space they lie in a plane. The rotations of the solid permute the faces, map τ-edges to τ-edges, and so act on the surface by motions of the sphere.

*Convex.* All the angles η, η′, 180°/k are between 0° and 90°, so each spherical face has the centre of its circle inside. Let two faces f, g share an edge. The centres of their circles lie on different sides of this edge, so the other corners of g lie outside the circle of f, and the other way round. So the flat faces make a convex angle at every edge. Let h be the function on space that is linear on the cone over each flat face and equal to 1 on the faces. It is convex across each wall between two cones, so it is convex, and the polyhedron is the convex set h ≤ 1. ∎

*This is the polyhedron with w = 1/3.* At a corner on no small face, three circles of the same radius ρ meet at angles that are equal, so the three edges have w = 1/3. Each corner of a small face has one edge to such a corner. So its two other edges have weights with the sum 2/3. All edges of the small face are equivalent under the rotations, so they have w = 1/3 too.

*Numbers.* For k = 5: η = 30.93169°, s = 2 sin(σ/2) = 0.275314949, t = 2 sin(τ/2) = 0.229250781. For k = 4: η = 32.59396°, s = 0.462908551, t = 0.251678293. For k = 3 we have φ + ψ = 90° at η = 30° and exactly 120° at η = 36°, where t = 0. For the tetrahedral type nothing can be found in between: a polyhedron with w = 1/3 has triangle cuts with the sum exactly 1, against Lemma 4.

## 7. How the program finds the corners

[goldberg.py](goldberg.py) uses the well-known method of circle patterns. Project the sphere from one corner of the polyhedron. The circles of the three faces there become lines, all other faces have circles in the plane. Two neighbouring circles v, u with the radii r(v), r(u) meet at the outer angle θ = 2πw. Seen from the centre of v, half of their common chord has the angle

```math
\varphi_{vu}=\arctan\frac{\sin\theta}{r(v)/r(u)-\cos\theta}\in(0,\pi),
```

and φ = π − θ if u is a line. The equations "the sum of all φ at v is π" are solved for the numbers log r(v) with Newton's method. Then the circles are laid out one after the other and projected back to the sphere. Last, the sphere is moved by a map that keeps circles, such that the mean of all corners is the centre. This makes the symmetries ordinary rotations.

The program uses floating point numbers and proves nothing by itself. Its results are tested in [check.py](check.py) from the coordinates alone.

## 8. A second way to the existence: the theorem of Dillencourt and Smith

**Theorem DS** (Dillencourt and Smith 1995; quoted here from a survey, not read in the original). *A polyhedron with three edges at each corner can be inscribed (perhaps after a change of its shape, not of its graph) if and only if its graph is bipartite with a 4-connected dual graph, or is 1-supertough: if any k ≥ 2 corners are deleted, fewer than k connected pieces remain.*

*Octahedral types, T ≥ 3.* All faces have 4 or 6 sides, so the graph is bipartite. By Lemma 2 the dual triangulation has no closed path of length 3 with points on both sides, so it is 4-connected.

*Icosahedral types, and all graphs with pentagons and hexagons.* Delete a set S of k ≥ 2 corners, and let c pieces remain. Each piece is joined to S by at least 3 edges, and S has at most 3k edges. So c ≤ k. If c = k, each piece is joined to S by exactly 3 edges and no edge joins two corners of S. By Lemma 2 such a cut has a single corner on one side, and this side is the piece, because S has k ≥ 2 corners. So the graph is bipartite, but it has pentagons, a contradiction. So c < k.

The cuts of 3 edges in these graphs were studied by Došlić (2003), who proved more for pentagons and hexagons: two parts that both contain a closed path cannot be separated by fewer than 5 edges. By its abstract the paper also treats polyhedra with only k-gons and hexagons, so squares and triangles too. (Quoted, not read.)

So the existence of the icosahedral ones follows in a few lines from theorems of 1995 and 2003. The symmetric form follows with the uniqueness in Theorem R: take the weights of any inscribed polyhedron with this graph and replace them by their mean over all symmetries. Conditions 1–3 remain true.
