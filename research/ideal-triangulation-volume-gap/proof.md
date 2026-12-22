# A volume deficit of at least 0.078 and certified bounds for knot exteriors

Write $`c(M)`$ for the least number of tetrahedra in an ideal triangulation of the interior of a compact 3-manifold with torus boundary. We use generalised triangulations, with paired triangular facets and possibly repeated incidences. No geometric condition is imposed on competitors. [Burton, §2.1 and Theorem 3.5](https://arxiv.org/pdf/1405.2695) allows internal vertices and proves that a minimal triangulation of a cusped finite-volume hyperbolic 3-manifold has none. Thus it suffices in lower bounds to consider all-ideal minimisers. The argument also applies if internal vertices are excluded by definition.

**Table theorem.** For each row of `knots.tsv` the exterior of the indicated KnotInfo PD code has a complete hyperbolic structure with volume strictly between `V_lo` and `V_hi`. Its complexity lies in the closed integer interval from `lower` to `upper`. The latter is realised by a positive triangulation with the given isomorphism signature. In particular every row of `exact.tsv` has the stated minimum among all competitors. The proof uses no census completeness assumption.

## 1. A universal obstruction

Let
```math
\Lambda(x)=-\int_0^x\log(2\sin t)\,dt,\quad
v=3\Lambda(\pi/3),\quad
\delta=v-\Lambda(2\pi/5)-2\Lambda(3\pi/10).
```
For every connected orientable cusped complete hyperbolic 3-manifold of finite volume $`V`$,
```math
c(M)v-V\quad\in\quad\{0\}\ \cup\ [5\delta/2,\infty).
```
In particular, for integer $`n`$, if $`0<nv-V<5\delta/2`$ then $`c(M)\ge n+1`$. Indeed $`5\delta/2<v`$ by §4, so the ordinary bound first gives $`c(M)\ge n`$.

The ordinary bound $`c(M)\ge V/v`$ is due to Thurston, see [Jaco–Rubinstein–Spreer–Tillmann, (1.1)](https://arxiv.org/abs/1808.02836). Equality characterises the tetrahedral manifolds of [Fominykh et al.](https://arxiv.org/abs/1502.00383).

### Signed straightening

Take a minimal triangulation with $`m`$ tetrahedra. Use the complete holonomy to send each lifted ideal vertex to the centre at infinity of its lifted cusp. The signed straight tetrahedron volumes $`V_i`$ sum to $`V`$, taking zero for coincident endpoints or coplanarity. This is the complete-holonomy case of [Francaviglia, Definition 4.3 and Theorems 4.9–4.10](https://arxiv.org/pdf/math/0305275). An inessential edge can have equal endpoints at infinity. There is no need to construct a map on such a straight edge.

Here are details giving a direct justification. The oriented volume of four points of closed hyperbolic space (including the sphere at infinity) is an alternating cocycle, invariant under orientation-preserving isometries. For finite points the five-point identity is Stokes on an affine 4-simplex in the Klein model pulled back from dimension three. Contract all five points by a common radial factor $`r<1`$ and pass to $`r\uparrow1`$. For a nonsingular tetrahedron the volume integral over its original Euclidean convex hull has density $`r^3/(1-r^2|x|^2)^2`$, so monotone convergence applies. Singular tuples remain singular. This proves the identity even with repetitions.

Barycentrically subdivide in the abstract tetrahedra, retaining their ideal corners. In the cover, give each new finite vertex an equivariant image in hyperbolic space, for instance its actual position. Each small tetrahedron has only one ideal corner. Straighten compatibly using barycentric sums in the future cone of Minkowski space followed by projectivisation, with unit timelike vectors at finite vertices and an equivariant future null vector at each ideal corner (choose one horosphere per cusp and lift). This maps a nonsingular small tetrahedron once onto its straight image, with the appropriate sign. It gives a proper degree-one map on the open manifold. Indeed, near a given lifted corner the images run uniformly into arbitrarily deep horoballs there, by the timelike-plus-null formula, using finitely many small simplices modulo the cusp group. The original identification with the hyperbolic manifold has the same end behaviour, since nested corner neighbourhoods are cusp neighbourhoods. Lifts are matched using that end. The pointwise geodesic homotopy is therefore proper by convexity of horoballs. Integration of compactly supported volume cutoffs by degree, then exhaustion (finitely many finite-volume images), gives the signed sum on the subdivision.

Now change each new vertex label to the ideal image of a chosen corner of its carrier simplex. Choose locally once for each face of the quotient, including edges and tetrahedra, and lift. No face has a nontrivial self-identification on its interior. Ideal labels stay fixed. The sum is unchanged by the cocycle identity applied to the triangulated prisms between old and new labels. Order subdivision vertices by carrier dimension so side prisms cancel across paired faces, using equivariance. This is an identity of labelled tuples only. In each tetrahedron of the abstract triangulation the corner-choice map on the subdivision is face-preserving and homotopic as a map of pairs to the identity by affine interpolation. Its relative degree is one, so the signed multiplicity of the full corner tuple is one. All repeated tuples contribute zero, even when distinct formal corners have the same ideal image. This proves the asserted formula.

### The small-deficit regime

The Milnor formula gives the positive ideal volume
$`\Lambda(a)+\Lambda(b)+\Lambda(c)`$ for positive angles summing to $`\pi`$ (see [Futer–Guéritaud, §5](https://arxiv.org/pdf/1004.0440)). The maximum is $`v`$. Indeed for fixed $`a`$ differentiation in $`b`$ gives $`\log(\sin c/\sin b)`$, positive for $`b<c`$ and negative for $`b>c`$, since $`b+c<\pi`$. Thus the least possible deficit at angle $`a`$ is
```math
F(a)=v-\Lambda(a)-2\Lambda((\pi-a)/2),\qquad
F'(a)=\log(2\sin(a/2)),\quad F''(a)=\tfrac12\cot(a/2).
```
Its minimum is zero at $`a_0=\pi/3`$. Hence $`D_i=v-V_i\ge0`$, with sum $`mv-V`$. If that sum is less than $`5\delta/2<v`$, every straight tetrahedron is positive. In particular all edge endpoints are distinct within each lifted tetrahedron.

Around a lifted edge, the third ideal vertices of successive faces determine successive rays normal to the geodesic, for instance by putting the ordered endpoints at $`0,\infty`$ and reading arguments. Orient the circuit consistently. Positivity makes each turn the interior dihedral angle in the same direction. The circuit closes in the cover (a small transverse disk about an interior point), so the sum is a positive multiple of $`2\pi`$. This uses occurrences, even if several belong to one tetrahedron.

For many rows of the table (method `delta`) one can already stop at the simpler threshold $`\delta`$. Below it every angle is less than $`2\pi/5`$, hence every edge has degree at least six. We prove the stronger estimate next.

The extremal estimate for one tetrahedron with a prescribed angle is not new. The same function, its derivatives and its concavity appear in [Abrosimov and Ogarko, §2, Theorem 2](https://zenodo.org/records/25244572). The case of five different tetrahedra around an edge, each with angle $`2\pi/5`$, is the maximal ideal pentagonal bipyramid of [Adams, Theorem 2.1](https://arxiv.org/abs/1511.02372). What we need in addition is a bound that still holds when one tetrahedron meets the edge several times.

### Charging all incidences of a short circuit

Use units $`u=\pi/15`$ for angles, so the regular angle is 5. For tetrahedron $`i`$, let $`P_i`$ be the sum of the positive parts of the three deviations from 5, one per opposite pair. Then
```math
D_i\ge F(a_0+uP_i)\ge \delta+s(P_i-1),\qquad
s=u F'(a_0+u)\ge\delta>0.
```
If only one deviation is positive, use that angle. If two are positive, the remaining angle is $`a_0-uP_i`$. Since $`F''`$ decreases and $`F'(a_0)=0`$, integration twice gives $`F(a_0-x)\ge F(a_0+x)`$ for $`0\le x<a_0`$. The all-zero case is immediate. The second inequality is the tangent bound at $`P=1`$, and evaluating that tangent at zero gives $`s\ge\delta`$.

Fix an edge. Let $`k_i`$ be its multiplicity in tetrahedron $`i`$, and $`X_i`$ the sum of the deviations over these occurrences. Then $`X_i\le k_i P_i`$ and $`X_i\le2P_i`$, since each angle type occurs twice. Consequently
```math
s X_i+(\delta-s) k_i\le 2D_i .
```
For $`k_i\le1`$ the left side is bounded by $`k_i D_i`$ using the first inequality. For $`k_i\ge2`$ use the second and $`\delta-s\le0`$. At degree $`d=\sum k_i\le5`$ the circuit implies $`\sum X_i\ge30-5d`$, so
```math
2\sum D_i\ge30s+(\delta-6s)d\ge5\delta,
```
a contradiction. Thus every degree is at least six.

### Equality case

There are $`m`$ edges. Indeed coning off the torus boundary of the compact core of Euler characteristic zero gives Euler characteristic equal to the cusp count, with that many vertices, $`2m`$ faces and $`m`$ tetrahedra. The degree sum is $`6m`$, so all degrees are six. Use regular ideal tetrahedra with the very same face pairings. Choose identical sufficiently small equilateral horospherical sections at every corner. Face isometries match them, so there is no translation along an edge after a circuit, and the angle is $`2\pi`$. The cusp tori are tiled by flat triangles without cone singularities. The attached ends are complete horocusps and the remainder compact. Mostow–Prasad rigidity yields $`V=mv`$. This proves the obstruction.

### Strengthening the obstruction to 0.078

We now prove the following stronger theorem, with a finite part verified by `gapcheck.py` and `local.py`. This part is independent of the knot table.

**Theorem.** In the same generality,
```math
mv-V=0\quad\text{or}\quad mv-V\ge 39/500.
```

Suppose $`0<mv-V<39/500`$. Every straight tetrahedron is positive as above. In fact **every** edge has total angle exactly $`2\pi`$. There are $`m`$ edges, the sum over them is $`2\pi m`$, and each gets at least $`2\pi`$. Call an edge short if its degree is at most five. At least one edge is short by the equality case.

Apply the charging argument above to the **union** of all short edges. The two incidence inequalities remain true, since a union uses at most both occurrences of any opposite pair. For $`l`$ short edges with total degree $`d\le5l`$ the result is
```math
2\sum_i D_i\ \ge\ 30ls+(\delta-6s)d\ \ge\ 5l\delta .
```
Since $`5\delta>39/500`$, there is just one short edge. If its degree were at most four the same right side before the second inequality would be at least $`6s+4\delta\ge10\delta`$. Thus there is one edge of degree five, one of degree seven by total degree, and all others have degree six. Write $`E_5,E_7`$ for the exceptional edges. If the five occurrences of $`E_5`$ are in different tetrahedra, the single-incidence inequality with $`D_i`$ instead of $`2D_i`$ gives $`\sum D_i\ge5\delta`$, again impossible. This last case also follows from the theorem of Adams cited above.

#### Supporting inequalities

We give the verification argument in detail so the finite result can be reproduced without a census or a manifold recogniser. Use radians in the remainder of this argument. For a triple of weights $`w`$, let
```math
K(w)=\sup_{a+b+c=\pi,\ a,b,c>0}
\left[\sum_{j=1}^3(\Lambda(a_j)+w_j(a_j-\pi/3))-v\right],
\qquad (a_1,a_2,a_3)=(a,b,c).
```
This is invariant under permutation and simultaneous translation of the weights. It is zero for constant weights. In every other evaluation we check that the exponentials of the weights are sides of a strict Euclidean triangle. Its angles realise the supremum. Indeed the sine law gives stationarity, and the Hessian of the negative volume in coordinates $`a,b`$ has diagonal $`\cot a+\cot c,\cot b+\cot c`$ and off-diagonal $`\cot c`$. The first diagonal entry is positive by the sine addition formula and the determinant is one by angle addition. This proves strict concavity of the maximand. The checker evaluates the cosine law and the formula above by Arb balls, using §3 for $`\Lambda`$.

Assign a real number $`y_e`$ to each edge, zero except on selected edges. In a tetrahedron put the sum of the two edge weights on each opposite pair, obtaining $`w_i`$. Then
```math
\sum_i D_i\ge (y_{E_5}-y_{E_7})\pi/3-\sum_i K(w_i).
```
Indeed summing the weighted deviations gives precisely the first term by the exact circuit angles. We use two kinds of rational witnesses in `supports.json`.

* In a partial configuration we can use just $`p,-q`$ on $`E_5,E_7`$, with $`q\ge0`$, specified in hundredths. A pair with counts $`(a,b)`$ has weight $`ap-bq`$. The key lists these pairs sorted within each tetrahedron and the triples sorted across tetrahedra, using two digits per pair. All occurrences of $`E_5`$ have already been included. For each occurrence of $`E_7`$ outside the configuration we allow a cost $`K(-2q,0,0)/2+10^{-30}`$ if $`q>0`$ and zero otherwise. This is sufficient by testing all nonzero triples of multiplicities from $`\{0,1,2\}^3`$, including occurrences lying in a common tetrahedron.
* Once both exceptional edges have full circuits, one can also weight any closed degree-six circuits. The key is the array of counts per tetrahedron and opposite pair and per closed circuit, ordering the circuits by degree then least local occurrence. The weights are signed millionths. No selected edge has an outside incidence. The verifier constructs the keys from the gluings and checks the inequality strictly above $`39/500`$. It never needs optimal multipliers.

#### Exhaustion of local possibilities

All tetrahedra are labelled compatibly with the manifold orientation, so face maps extended by missing vertices are odd. Partial gluings need only be necessary conditions for a completion. A local edge occurrence is a tetrahedron index and an unordered pair of vertices. Across its two incident facets it has two neighbours, counting multiplicities. Hence each component in a partial table is a path with two free ends (possibly a single occurrence) or a closed circuit. A circuit cannot grow in any completion. `pieces` finds these components. There is no assumption that an edge meets a tetrahedron only once.

1. **Trace the five occurrences.** Write each encountered tetrahedron in formal order $`(A,B,L,R)`$, where $`AB`$ is the ordered central edge and the next face crossed is $`ABR`$. It meets $`ABL`$ of the next occurrence in matching order. The formal orders have the same parity throughout, because this transition exchanges the two ring positions and the actual face map is odd. Take them even, choosing the initial order accordingly. The transverse circuit returns to the original ordered edge and initial side since there is no edge reversal in a manifold. In `stars`, a new tetrahedron can thus always have the next index and identity order. For an old one try all even orders, without reusing the local edge. Require consistency with previously paired faces, never pair a facet with itself, and close to the starting order after five steps. This exhausts the possibilities including cases where a face gluing was already forced. The case of five distinct tetrahedra was handled above.
2. **Mark the long edge.** In `assignments`, mark every possible union of remaining pieces as incidences of $`E_7`$ in the current tetrahedra. Its size is at most seven. Every length-seven piece is forced, no closed length-six piece can be marked, and larger pieces or smaller closed circuits are impossible. Try the two-weight inequality. When that fails to finish the case, `boundary` enumerates all remaining facet pairings internal to these initial $`n`$ tetrahedra. At each first free face, either leave it for the outside or match it with another free face by any odd permutation preserving the marks. In this enumeration a face left for the outside must eventually meet a tetrahedron of index at least $`n`$. Check closed lengths. Every open piece must still have room for an outside occurrence, including in the total of seven marked occurrences. Each marked occurrence outside can receive at most two exposed face incidences. These restrictions can only discard impossible configurations.
3. **Complete the long circuit.** Every case reaching `complete` has at least two marks, which is checked. Follow all pieces touching marks, rejecting growth to an unmarked occurrence of an initial tetrahedron, total length over seven or closure at the wrong length. Other pieces disjoint from the marks and different from $`E_5`$ cannot have length over six, since even a length-seven path could no longer merge with the two marks. A closed one must have length six. For an open marked piece, choose an exposed end and pair its facet. The routine `attach` tries every still possible old facet with all odd maps and a single choice of a fresh tetrahedron with a fixed odd map. Relabelling the fresh tetrahedron by an even permutation accounts for every other new choice. It forbids further initial-to-initial matchings, already decided in step 2. Recompute components, including any extra mergers across this facet. Continue until the marked circuit is closed. Each step extends a marked piece or joins ends, so there is no infinite branch. Retry the two-weight test.
4. **Extend at other edges.** In `finish` the two exceptional circuits are complete. All other circuits must have length six and all paths length at most six. Check for a certificate using all closed circuits. If none, choose a longest path and try every attachment just as in step 3. The depth guard is a failure of the verifier, never a successful leaf. A closed table without a bound also fails. Thus induction on the finite checked tree rules out every completion. A choice of the next path or end needs no branching, since its actual neighbour is among the choices in any completion.

The successful run starts from 141 five-step records, uses 224 distinct supports and visits 18,306 nodes in step 4. These are traversal counts, without quotienting by symmetry. The checker requires exactly these three numbers, so a search that skips part of the enumeration is rejected. The verifier tests all supports used and requires no unused entries. This contradicts the assumed small positive deficit and proves the strengthened theorem. ∎

## 2. The topological certificates

The checker reads all selected names, PD arrays and upper endpoints from the [KnotInfo package](https://pypi.org/project/database-knotinfo/2026.12.16/). The name is defined here by that diagram. To check the projection, pair equal arc labels. Following a paired half-edge by the opposite position has two cycles, the two orientations of one component. Thus the diagram graph is connected. Following by the next position instead counts the faces of its oriented rotation surface. This gives the crossing count plus two, hence Euler characteristic two using twice as many edges as crossings. The projection is on a sphere. In the program, a facet is indexed by the missing vertex. Its gluing permutation sends the missing vertex to the other missing vertex.

### From a diagram

Use the standard four-term octahedral triangulation of a diagram, as in [Kim–Kim–Yoon, §3.1, Figures 2–5](https://arxiv.org/pdf/1612.02928). This construction gives the knot complement minus two points. Restore the two points as ordinary vertices. To specify precisely the version used in `topology.diagram`, the crossing octahedron has a central axis joining the over and under points on the knot. The four equatorial positions alternate between the north and south poles after identification. Subdivide along the axis. Each sector between consecutive half-edges gives one tetrahedron with orders

```math
(\text{north},\text{south},\text{knot endpoint on first ray},\text{knot endpoint on next ray}).
```

Here a ray uses the axis endpoint on its strand. Around a crossing, on crossing an under-ray the two sectors meet in the triangle on the axis and the north pole (the face above the underpass), and at an over-ray they meet on the axis and the south pole. These are exactly the twisted-octahedron identifications, with the upper edge from the over point to north identified across the two under-rays, and the lower one from the under point to south across the over-rays. The two outer triangles incident to a ray form the leaf for that segment. Along a segment, identify these triangles on matching sides of the diagram, preserving the poles. In counterclockwise order the sector starting at one end's ray matches the sector ending at the other end's ray. This description works also for over-to-over and under-to-under segments.

Explicitly, number PD positions $`0,1,2,3`$ starting with the incoming lower strand. Use tetrahedron $`4c+j`$ at crossing $`c`$ from ray $`j`$ to ray $`j+1`$ modulo four. Across ray $`j`$ glue opposite vertex $`1-(j\bmod 2)`$ to the preceding sector. Across a segment glue opposite 3 in the starting sector to opposite 2 in the corresponding ending sector at the other end, in both directions along the segment. All permutations exchange 2 and 3 and fix 0 and 1. This is the four-term construction written as a face table. Even a global reflection of the projection convention would preserve the unoriented exterior and the two distinguished peripheral slopes.

### What a move certifies

The certificates are in `certificates.jsonl.xz`, one JSON object per line. The field `start` is an explicit relabelling of this table. Each entry of `moves` gives a type, an ordered star and replacement words. Except in type B, a star lists distinct old tetrahedra each with a permutation $`p`$ giving local indices of the formal vertices
```math
(A,B,R_j,R_{j+1}),\qquad j\pmod d.
```
The checker follows the gluing opposite $`R_j`$ and requires it to give the subsequent tetrahedron with precisely the indicated common labels. Thus this is the full cyclic star of $`AB`$. Work in the abstract balls below **before** imposing any further identifications on their boundary. A ball replacement agreeing on its triangulated boundary induces a homeomorphism on the quotient even with boundary identifications, by extension of the boundary homeomorphism over the ball. All ideal corners on that boundary are respected.

* **B.** A 2–3 move. Here two distinct tetrahedra are given in formal orders (0,1,2,3) and (0,1,2,4) with common face (0,1,2) glued in that order. Replace them by the three tetrahedra joining edge (3,4) to the sides of this triangle. As for the next two moves, inner faces and the unchanged boundary are matched by labels.
* **3.** Replace the three tetrahedra in a triangular bipyramid by the two cones on the equatorial triangle.
* **F.** Retriangulate an octahedron around either of its other diagonals. In both these moves the replacement words label local vertices by $`0,1`$ for $`A,B`$ and $`2+j`$ for $`R_j`$. The checker tests the list of vertex sets, glues common inner faces, and matches outer faces by label.
* **C.** The two C moves each remove an internal pole $`p`$ along an edge to the knot vertex. The checker tracks the two actual pole orbits. No tetrahedron contains $`p`$ twice. Thus the whole star of $`p`$, with its opposite faces left free, is the cone on its link sphere $`S`$. In $`S`$ let $`x`$ be the vertex representing the chosen edge. Its triangle fan is a disk with simple boundary, since the checked cyclic star has distinct tetrahedra and the edges from $`p`$ to the ring positions are pairwise distinct. None is the central edge, whose full star was checked. Let $`B'`$ be the complementary closed disk of $`S`$. Replace $`p*S`$ by $`x*B'`$, with the same boundary $`B'\cup x*\partial B'`$. In indices this keeps the cones on triangles of $`B'`$, replacing their apex by $`x`$, and deletes the fan tetrahedra, passing straight across each by exchanging the two edge ends. Any remaining pole is tracked by a surviving occurrence, also through a pillow deletion. Only C and 2 are allowed until both poles have gone.
* **2.** This deletes a degree-two pillow. Here is why the extra test in `pillow` suffices. Use two copies of the formal tetrahedron $`ABCD`$. They share $`ABC,ABD`$ and have separate opposite edges $`CD`$. For one copy the checker requires the full star of its $`CD`$ to have degree at least three, all tetrahedra distinct and the other copy absent. Take this star as the join of $`CD`$ to a polygonal circle with consecutive positions $`A,B`$. Attach the other tetrahedron along the boundary disk $`ABC\cup ABD`$, obtaining a ball. Deleting the two copies leaves the join of $`CD`$ to the complementary closed polygonal path from $`B`$ to $`A`$, also a ball. The two exposed triangles at the path ends replace the other copy's two outside triangles by the label identity. This is exactly the pairing of corresponding outer faces across the pillow. The degree and distinctness tests refer to the pre-quotient model and allow other identifications on the boundary.

For the two deletion types `move` composes old pairings across the deleted pairs. Surviving tetrahedra retain relative order and new ones follow. No tests of numerical isometry enter. The endpoint has one ideal vertex. The final field `iso` relabels the result to the decoded undecorated signature. For clarity, in the short first-generation format used here the initial base-64 digit is the count, followed by triples of two-bit facet actions (low bits first). Traverse unpaired facets in lexicographic order. Action 1 creates the next tetrahedron by identity, action 2 uses a destination and lexicographic permutation index, stored as successive blocks of destinations then indices. Checking the gluing table after this relabelling is sufficient. No uniqueness property of the signature is needed.

### Peripheral identification

Use the meridian bounding a normal disk of the original knot and the preferred longitude given by the primitive kernel of boundary-to-exterior homology, both as unoriented slopes. Give the output the marking transported by the above marked exterior homeomorphism, including the final relabelling. This specifies a marking even though a bare signature contains none. To implement the homeomorphisms, identify the common boundary of each abstract ball and extend over its interior by coning after subdivision. Any two extensions are isotopic rel boundary by the Alexander trick. Deleted poles are ordinary points, and no ideal point is in the interior of a replaced ball. Consequently truncation gives the corresponding map of compact exteriors up to collar isotopy, and meridional filling with the transported slope restores the original pair. In fact any identification with this knot exterior preserves the meridian slope by the knot complement theorem of [Gordon–Luecke](https://doi.org/10.2307/1990979) (no nonmeridional $`S^3`$ surgery on a nontrivial knot). The longitude follows by homology. This identifies the peripheral pair without assuming any default basis on a software import of an undecorated signature.

## 3. Certifying the metric and volume

Here $`N`$ is the final tetrahedron count. Work with a column $`y`$ of $`3N`$ angles divided by $`\pi`$. Local edge $`ab`$ uses slot $`(a\mathbin{\mathrm{xor}} b)-1`$ numbered from zero. These are the three opposite pairs. Impose sum 1 in each tetrahedron and sum 2 around every edge, tracing edge orbits from the actual gluing table. Count every local edge in its orbit. Exact rational row reduction gives
```math
y=b+Bx
```
with the free coordinates $`x`$ included unchanged. The verifier checks the affine identities and full dimension against the rank. Rational row reduction is unchanged over the reals.

At $`\theta=\pi y`$ with $`0<\theta_j<\pi`$, define
```math
H(x)=B^t\log(2\sin\theta),\qquad
J(x)=B^t\operatorname{diag}(\pi\cot\theta)B.
```
Scalar functions on vectors act componentwise. These are the volume gradient up to the factor $`-\pi`$, and the derivative of $`H`$, respectively. The point sought has $`H=0`$.

**Why this proves completeness.** This is the Casson–Rivin criterion, [Futer–Guéritaud, Theorem 1.2](https://arxiv.org/pdf/1004.0440). Directly, $`H=0`$ puts the log vector in the row space of the linear constraints. Exponentiating, there are positive factors $`C_T,L_e`$ per tetrahedron and global edge such that in tetrahedron $`T`$
```math
\sin\theta_{ij}=C_T L_{ij}L_{kl},
\qquad\{i,j,k,l\}=\{0,1,2,3\},
```
absorbing the factor 2 into $`C_T`$. Use positive ideal tetrahedra with those angles (a Euclidean link triangle determines the ideal shape). At corner $`i`$, choose the side of its link triangle in face $`ikl`$ to have length proportional to
```math
L_{kl}/(L_{ik}L_{il}).
```
This works by the sine law, since dividing the three sines by $`C_T\prod_{j\ne i} L_{ij}`$ gives precisely these ratios. Use one common sufficiently small multiplier throughout. The lengths agree across every face, so the face isometries match the chosen horospheres. Edge holonomy has no axial shift, and its angle is exactly $`2\pi`$. The link triangles give compact nonsingular Euclidean tori, and the ends are complete products with the exponentially scaled flat metric. This yields the complete finite-volume hyperbolic metric on the certified exterior, with volume the sum of the Lobachevsky terms.

**Existence test.** `metrics.py` uses FLINT rational matrices and Arb real and complex balls at 180 bits. The integers in `angles` approximate $`10^{14}y`$ and serve only to choose the initial point. The free entries give a dyadic midpoint, and two approximate Newton steps give a new dyadic centre $`x_0`$. Set $`r=2^{-100}`$ and use the closed sup-norm box $`Q=x_0+[-r,r]^{N+1}`$. Let $`A`$ be the dyadic midpoint of a computed inverse at the centre. No accuracy of this approximation is assumed. The verifier requires strict interior angles over $`Q`$ and proves
```math
\|AH(x_0)\|_\infty<r/2,\qquad
\sup_{x\in Q}\|I-AJ(x)\|_\infty<1/2
```
by row sums of absolute interval bounds. Hence $`x\mapsto x-AH(x)`$ contracts the box into itself, by integrating the derivative along segments. Its fixed point solves $`H=0`$ since the second test implies $`AJ(x_0)`$ invertible, hence $`A`$ invertible. This proves existence and the enclosure independently of any search procedure.

Lastly
```math
\Lambda(t)=\tfrac12\operatorname{Im}\operatorname{Li}_2(e^{2it})
\qquad(0<t<\pi).
```
Indeed differentiation gives $`-\log|1-e^{2it}|`$, and the imaginary part tends to zero at zero by absolute convergence of the dilogarithm series on the circle. The principal branch is regular along this open arc. Arb encloses this expression on every angle ball, including the fixed arguments defining $`v,\delta`$. Strict comparisons use the entire balls.

## 4. Certified inequalities and conclusion

The verifier checks that $`v,\delta,5\delta/2`$ lie strictly above $`1.014941606409,0.017586915011,0.043967287528`$, respectively, by less than $`10^{-12}`$. Each row uses the same outward precision for $`V`$ and for the deficit $`g=nv-V`$, where $`n`$ is the value in `Thurston`. The strict verification $`0<g<v`$ gives $`n=\lceil V/v\rceil`$. Thus $`c\ge n`$. If $`g`$ is below the indicated threshold $`\delta,5\delta/2`$ or $`39/500`$, the corresponding theorem excludes $`n`$, proving $`c\ge n+1`$. Otherwise `lower` records just $`n`$. All comparisons are on the full balls. No inference of attainability is made from a large deficit. Section 2 gives the opposite bound and §3 proves the geometric and volume claims. Comparing the integers proves the table theorem. ∎

## 5. The other direction and auxiliary examples

The signature `kLvALAQkcffegijihjjqlpqcctgwlm` defines a one-cusped orientable manifold of complexity ten with
```math
0.088166988190<10v-V<0.088166988191.
```
Thus no universal lower bound on **positive** deficits can exceed this example's actual deficit. The manifold is not new: it is o10_150682 in the ten-tetrahedron census of [Li](https://arxiv.org/abs/2512.02142). We give the signature as the definition, so no census identification or minimality assertion from a database is required.

For this and the auxiliary examples in `family.json`, `example.py` checks the following. Decode the face pairing. Test connectedness and propagate orientation signs, reversing the sign across an even gluing permutation and preserving it across an odd one. Check that there is one vertex orbit. Follow each ordered edge around its circuit and check that its ends do not exchange. The space off the vertex is consequently a manifold. Indeed interior face points have two sides, and the transverse link of an edge is a circle of sectors with no reversal. The vertex link is then a connected orientable closed surface. It has $`4m`$ triangles, $`6m`$ sides after pairing, and two vertices per global edge, since the ends are distinct in the link. There are $`m`$ edges, with degrees five and seven once each and six otherwise, checked by tracing the orbits. Thus the link has Euler characteristic zero and is a torus. Section 3 now applies exactly as before. In every instance the computed deficit lies strictly between zero and $`v`$, so Thurston's bound gives minimality. For each size $`6,12,18,24,30`$ two different deficits are verified, strictly bracketing those of the following size when present. Their separations decrease by more than a factor 25 at each step. This proves only the finite assertions about these pairs.
