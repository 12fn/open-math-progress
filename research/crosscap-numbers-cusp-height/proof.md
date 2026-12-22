# Crosscap numbers of 22 knots from the height of the cusp

## 1. Statement

For a knot $`K`$ in $`S^3`$ let $`C(K)`$ be the least first Betti number $`b_1`$ of a compact connected nonorientable surface embedded in $`S^3`$ with boundary $`K`$. This is the crosscap number. We work in the tame category. Knot names refer to the planar diagram (PD) codes of Livingston and Moore's [KnotInfo](https://knotinfo.org/), as packaged in `database_knotinfo` 2026.12.16. The statements do not change under mirror images.

**Theorem.** $`C(K)=3`$ for 12n_113, and $`C(K)=4`$ for the 21 knots 11n_179, 12n_140, 12n_201, 12n_206, 12n_227, 12n_266, 12n_364, 12n_365, 12n_669, 12n_671, 12n_682, 12n_698, 12n_766, 12n_771, 12n_781, 12n_788, 12n_819, 12n_847, 12n_865, 12n_882 and 12n_883. The lower bounds hold for every connected spanning surface, orientable or not. For each knot listed in `ranges.csv`, the number in the column `cusp_bound` is likewise a lower bound for $`b_1`$ of every connected spanning surface.

The proof has three parts. Section 2 bounds the shape of the cusp of a hyperbolic knot by $`b_1`$ of any spanning surface. Sections 3 and 4 explain how interval arithmetic certifies the shape. Section 6 gives explicit surfaces. Section 5 gives a second proof for 11n_179 and 12n_669 that uses only integer arithmetic and no topology software.

## 2. A height inequality for spanning surfaces

Let $`N`$ be a complete orientable finite-volume hyperbolic three-manifold with one torus end, $`C`$ an embedded open horocusp, $`T`$ its intrinsic boundary torus, $`X`$ the compact core obtained by truncation. In our applications the closed cusp embeds as well. Fix a translation basis $`m,l`$ on $`T`$ and put
```math
 H=\frac{\operatorname{area}(T)}{|m|}.
```
The signed $`l`$ coefficient of a boundary loop is defined up to sign if we forget orientation. Modulo two, summing it makes sense without orienting the surface. Every class $`am+bl`$ has Euclidean length at least $`|b|H`$ by orthogonal projection.

**Lemma 1.** If a compact connected surface $`F`$ maps by pairs to $`(X,T)`$ and the total $`l`$ coefficient is odd, then
```math
 H\le 6(-\chi(F)).
```

*Reduction.* The peripheral group $`P`$ injects as the lattice stabilizing a lift of the cusp. Its nonidentity elements are parabolic with unique fixed point the center at infinity of that lift. Any deck transformation fixing the center must preserve the lift, since horoballs there are nested and distinct lifts have disjoint interiors. Thus $`P`$ is malnormal. Also if $`g^2\in P`$ is nontrivial then $`g`$ fixes its unique fixed point, so $`g\in P`$.

Minimize $`-\chi`$ among connected compact pair maps with odd total, allowing any number of boundary circles. A disk has trivial boundary class by injection. The boundary of a Möbius band represents a square up to inversion and conjugation, so it is zero or even in $`P`$ by the preceding observation (join the core to the boundary by a path). The two ends of an annulus represent conjugates up to inversion after choosing paths in $`T`$. Both are trivial or malnormality makes the conjugator peripheral, so the classes cancel modulo two. Closed surfaces cannot qualify. Thus all candidates have negative Euler characteristic, and the minimum exists. Denote a minimizer by $`S`$. Any null peripheral loop among its boundary circles caps off in $`T`$, improving $`\chi`$ by one and preserving oddness. Hence all ends are nontrivial.

A simple closed curve in the interior with null image that does not bound a disk can be compressed. For a one-sided curve cut along it, obtaining a connected surface with one new boundary mapping twice around the image. Cap by a mapped disk. This increases $`\chi`$ by one. For a two-sided curve cap both copies after cutting, gaining two. The old boundary classes are unchanged. In the separating case retain a component with odd total. The other component has $`\chi\le 1`$, since a sphere would have come from a disk on one side. This accounts also for a discarded disk or projective plane. Thus the retained component strictly improves $`\chi`$ in every case.

Likewise no embedded proper arc in $`S`$ which does not cut off a disk with a boundary interval can map to a path homotopic rel endpoints into $`T`$. Such a homotopy could be extended over $`S`$ fixing the boundary by the homotopy extension property. Cut along the arc. Its two copies cancel as chains modulo two in $`T`$, even when they lie on the same resulting circle. Euler characteristic increases by one, regardless of any twist. If disconnected, each piece has boundary and neither is a disk by the arc condition. Discarding the piece with even total therefore costs no positive Euler characteristic. This again contradicts minimality.

Here is the relation to the definitions in [Agol, *Bounds on exceptional Dehn filling*, pp. 432–433 and Theorem 5.1, p. 437](https://arxiv.org/pdf/math/9906183#page=2). Replace each boundary circle by an infinite radial collar mapped properly into the end. The resulting surface $`S^\circ`$ has punctures and no boundary. The loop test above gives incompressibility. For the line test, a proper simple line has tails tending to punctures. In the puncture compactification it closes to a simple arc or to a simple circle through one puncture. This follows by properness and compactness, since each tail eventually lies in a single punctured disk. By the planar Schönflies theorem (local straightening of arcs) one can truncate at small topological disks about the ends, meeting each incident branch in a single radial segment in disk coordinates. These disks can be chosen inside the collars. The resulting arc in the compact surface cannot cut off a disk if the line does not bound a proper half-plane, since reattaching the end sector to such a disk gives that half-plane. Changing these truncation circles back to the original ones just adds or removes annuli mapped in the cusp. This preserves the pair-map condition and the cost, so the same minimality argument applies.

If Agol's proper half-plane map exists, take a sufficiently large half-disk in its domain. Outside it the image is in the cusp by properness and compactness of $`X`$. The semicircle replaces the long boundary segment by a cusp path rel endpoints. The extra tails already lie in the cusp, so after retracting $`N`$ to $`X`$ the compact arc maps rel endpoints into $`T`$ up to homotopy, impossible. Even a proper surjective reparametrization of the line has opposite ends and gives the same conclusion by contraction of backtracking on the line. Thus the map is essential in the sense used there.

*Length estimate.* Agol's bound is $`\sum_i l_C(p_i)\le 6|\chi|`$. See also [Lackenby, *Word hyperbolic Dehn surgery*, Lemma 3.3](https://arxiv.org/abs/math/9808120), and [Stephan Burton and Efstratia Kalfagianni, *Geometric estimates from spanning surfaces*, Theorem 2.4](https://arxiv.org/abs/1608.05035), who state it for hyperbolic knot complements and credit both. We give the argument in the precise form needed here, counting full translation lengths of powers and allowing a nonorientable domain and a cusp meeting itself.

Triangulate the punctured surface by essential ideal arcs. One construction uses the usual single-vertex polygon of a closed surface of positive genus, with that vertex the first puncture. Triangulate by diagonals, then insert additional punctures by subdividing triangles. For the projective plane there are at least two punctures. In its digon place the second puncture inside and join it to both corners before any further subdivision. An edge cutting off an unpunctured disk would give a triangulated monogon with no interior vertices, impossible by the disk Euler formula. For the sphere start with the double triangle on three punctures. Edges with distinct ends are automatically essential.

In the universal cover assign to each ideal vertex the center of the horoball of the cusp lift determined by its lifted end, equivariantly for the induced representation. Adjacent vertices have different centers. Otherwise the lifted connecting arc could be moved rel truncated endpoints into their common horoball by simple connectivity, giving the forbidden arc homotopy. Span each triple by its ideal triangle in hyperbolic three-space and glue the abstract hyperbolic triangles along their edges by identification of image points. This prescription is equivariant, defines a surface of the given topological type, and gives a length-nonincreasing developed map. Indeed the side identifications respect endpoints, and each triangle maps isometrically. Deep inside each assigned horoball the incident triangles are vertical strips in coordinates at infinity. Consecutive strips agree in height along their common edge. The end generator acts on hyperbolic three-space by a parabolic translation, so intrinsically one circuit gives an ordinary complete cusp of width the sum of the strip widths. Taking the same sufficiently deep level at every end gives disjoint embedded cusp neighborhoods with compact complement, hence a complete finite-area metric. This construction uses only the end assignments, with the original monodromy, so needs no injectivity on the full surface group.

Write $`d>0`$ for the common depth below the specified cusp size. The intrinsic circumference at each end is at least $`e^{-d}`$ times its translation length at $`T`$, by the triangle inequality on the developed broken horocycle. Enlarge the intrinsic horoballs in the hyperbolic plane by distance $`d`$. Their interiors remain pairwise disjoint. Indeed if there were overlap, take first contact at time $`t<d`$ between distinct lifts, including lifts of the same end. Such a first pair exists because up to deck transformations the initial horocycles have compact fundamental intervals and only finitely many lifted horocycles meet a bounded neighborhood of these intervals (by local finiteness of lifts of the embedded compact curves). The line joining the two ideal centers through tangency projects to a simple proper arc. Its open halves lie in the disjoint open enlarged cusps and have strictly monotone depth. In the same cusp their radial rays are distinct, since a deck identification matching the rays would match their depth-zero contact points and fix the tangency point, impossible for a nonidentity deck transformation. The contact point itself cannot project into either open cusp. The arc is essential, as its lifted ends are distinct. But its contact point maps into both assigned horoballs at depth at least $`d-t>0`$ by the length bound on the map applied from the initial horocycles. Hence the assigned horoballs coincide. As for triangulation edges this contradicts the original arc test (the lifted end labels are the original ones).

At time $`d`$ the sum of the enlarged cusp areas equals the sum of their circumferences and dominates the translation lengths. By the hyperbolic surface horoball density theorem of Böröczky (see [Purcell, *Hyperbolic Knot Theory*, Theorem 8.45](https://users.monash.edu/~jpurcell/book/Ch08_Essential.pdf)) it is at most $`3/\pi`$ times the area of the surface. One can pass to the orientation double cover, doubling both areas, and take a limit from smaller cusps for boundary contacts. Gauss–Bonnet gives the bound $`6(-\chi(S))`$. At least one end has odd coefficient and therefore length at least $`H`$. Minimality gives $`-\chi(S)\le-\chi(F)`$, proving the lemma.

**Proposition 2.** Suppose a homomorphism from a knot group to $`\pi_1 N`$ sends a based meridian to $`\pm m`$ and a parallel going once around the knot to $`am\pm l`$. Every embedded spanning surface, trimmed along the knot, has boundary going once around, and thus differs from that parallel up to sign by a meridian multiple. Compose its fundamental group map with the homomorphism. The result is realized by a map to $`X`$ since the surface retracts to a graph. The boundary loop is freely homotopic into $`T`$ with odd coefficient, so use a collar to realize a pair map. Thus every such surface satisfies
```math
 6(b_1-1)\ge H.
```
In particular $`H>12`$ suffices. The homomorphism does not have to be faithful. For a hyperbolic knot $`K`$ one can take $`N=S^3\setminus K`$ and the identity. The certificates give a strict lower bound $`L/10^6<H`$ with an integer $`L`$, and then

```math
 b_1\ge 2+\lfloor L/6000000\rfloor .
```

This uses the strict inequality, so it also holds when $`L`$ is a multiple of 6000000.

**What is standard here.** For an essential spanning surface the inequality follows at once from published results: [Kazuhiro Ichihara, Lemmas 2.1 and 2.3](https://arxiv.org/abs/2507.09986) states both the area formula for intersection numbers and the length bound. The step added here is the reduction from an arbitrary spanning surface to an essential mapped surface with odd total $`l`$ coefficient. It uses only standard surgery arguments.

## 3. Certified heights

Each knot has a certificate made of integers only. In the table, $`L/10^6<H\le H_{\max}<U/10^6`$, where $`H`$ is the height at the certified cusp and $`H_{\max}`$ is the height at the maximal embedded cusp. In the last column, S gives the mask of a state surface (§6.1). N gives the number of tetrahedra in a compact triangulation, the total number of normal disks and the index of the meridian edge (§6.2).

|knot|L|U|surface|
|---|---:|---:|:---|
|11n_179|12084981|12084984|S 0|
|12n_669|12468744|12468748|S 799|
|12n_113|8956836|8956838|N 25,49,1|
|12n_140|12653534|12653537|N 36,67,3|
|12n_201|12720224|12720228|N 34,37,13|
|12n_206|12302134|12302137|N 35,55,3|
|12n_227|12302134|12302137|N 37,213,0|
|12n_266|12480655|12480659|N 35,56,3|
|12n_364|12179342|12179346|N 36,72,4|
|12n_365|12179342|12179346|N 36,53,18|
|12n_671|12138607|12138610|S 3951|
|12n_682|12138607|12138610|S 3055|
|12n_698|12231199|12231202|S 831|
|12n_766|12239126|12239129|N 34,62,7|
|12n_771|12057861|12057864|N 35,63,10|
|12n_781|12259293|12259297|N 35,76,12|
|12n_788|12388629|12388632|S 0|
|12n_819|12135435|12135438|N 35,69,14|
|12n_847|12228293|12228297|S 975|
|12n_865|12395100|12395104|S 0|
|12n_882|12143643|12143647|S 0|
|12n_883|12509250|12509253|N 34,68,2|

By Proposition 2, 12n_113 has $`b_1\ge 2+1=3`$ and every other knot in the table has $`b_1\ge 2+2=4`$.

The cusp certificates for the 20 knots other than 11n_179 and 12n_669 are single files in `geometry/`. All others, including those two, are in the archives `geometry/*.tar.xz`. The surfaces are in `upper/`, and those of 11n_179 and 12n_669 are the field `mask` of the files in `two-knots/`.

## 4. How the certificates prove the heights

### 4.1 Identifying the knot exterior, and what is trusted

The topological certificates are **replay certificates**. We rely on the specified library implementations of diagram exteriors and topology-preserving moves. The checker shares no code with the search programs in `discovery/`. It never accepts an approximate isometry, recognition by volume or agreement of invariants.

In `check.py` construct a Spherogram link from the actual PD, check planarity and recover the identical cyclic quadruples after shifting labels by one. Use SnapPy's link exterior construction with its diagram peripheral curves. This is the triangulated complement of the link projection with a meridian encircling the strand and a parallel on its boundary. The simplification and optional `canonize` change the triangulation carrying the peripheral curves. Floating point can affect which moves are chosen. The only property used is that these retriangulations preserve the marked exterior. We neither need nor assert a canonical decomposition. The seed and move option specify the replay. Compare every adjacent tetrahedron index and face permutation to `faces`, with the very same labels. This identifies the certified complex by the identity on the resulting simplices. Pull both integer peripheral chains from that same object. In SnapPy's oriented representation rows $`4i`$ and $`4i+2`$ give meridian and longitude, respectively, with entries $`4v+f`$ the signed crossings on cusp triangle $`(i,v)`$ across face $`f`$. The other sheets vanish. Check conservation, zeros on absent sides and antisymmetry across seams. A global sign reversal of either chain is harmless. This proves meridian matching by construction, without choosing a shortest slope. The chains are also checked to give a lattice basis below. For every knot in the main table, and every open range in `ranges.csv`, there is a second safeguard. Since $`H>6`$, any slope independent of this primitive first vector has length greater than six. The six theorem of Agol and Lackenby excludes such a slope giving $`S^3`$.

The second triangulation used for some upper bounds need only be an exterior of the same PD. It is constructed by Regina's diagram complement, truncation of ideal vertices and combinatorial simplification. Its meridian is checked by filling below. These two constructions may differ by reflection, which preserves the assertions. The checks depend on the correctness of these library operations. We do not supply a library-free record of the moves.

### 4.2 Hyperbolic equations

All indices start at zero. Face $`f`$ is opposite $`f`$. A record $`[j,p]`$ pairs it by $`p`$ to face $`p(f)`$ of tetrahedron $`j`$. Inverse tests and odd permutations give consistent oriented gluings. The checker follows ordered edges through both containing faces, rejects any identification to its reverse, and counts $`n`$ edge classes for $`n`$ tetrahedra. The incident sectors form cycles. The connected link traversal below gives one vertex, whose closed orientable link has $`4n`$ triangles, $`6n`$ edges and $`2n`$ vertices (the two ends of each edge class), hence is a torus.

Use upper half-space. For the edge pairs represented by 01, 02, 03 in order set
```math
 Z=(z,1/(1-z),1-1/z),\qquad \operatorname{Im}z>0.
```
The index of edge $`va`$ is $`(v\mathbin{\mathrm{xor}} a)-1`$. In even order $`(v,a,b,c)`$ put the vertices at $`\infty,0,1,Z_{va}`$. Cyclically changing the first finite vertex sends the ratio to $`1/(1-Z_{va})`$, and opposite edges have the same parameter, so these chart prescriptions agree. Around a vertical edge the ratio from one incident third vertex to the next is the edge parameter in the positive direction. Impose product one on all but the last edge. The omitted equation follows since the product of the three parameters is $`-1`$ and each occurs twice per tetrahedron. Each edge angle is then a positive multiple of $`2\pi`$, with sum $`2\pi n`$, hence each is $`2\pi`$. There is no residual shift or branching.

Develop link triangles $`X_{iv}`$ in the complex plane by breadth first traversal from $`(0,0)`$ in increasing face order. Take $`a`$ smallest in the normalization above. Match points across each tree side by direct similarity. On returning to a triangle, the matching similarity from its stored chart to the continued chart is the holonomy around the associated tree loop. For `loop` impose equality of directed shared side vectors (the last complex equation), and check nonzero difference of corresponding point positions. The resulting similarity is a nonzero translation. The torus has abelian holonomy and only translations among direct similarities commute with it. Thus every transition is a translation. The induced flat metric is complete by compactness and develops universally onto the plane. High horizontal levels now glue to a complete finite-volume torus end, with compact remainder. This proves completeness and finite volume and identifies the universal cover with hyperbolic space by the space form theorem.

A seam from $`(i,v)`$ to $`(j,p(v))`$ has translation $`X_{iv}(a)-X_{j,p(v)}(p(a))`$ for either remaining label $`a`$. Sum these against the signed crossings of each chain, using each paired side once. This sums the changes of chart around the loop, since within-chart displacements telescope after accounting for the seams. Write $`m,l`$ for the periods, $`[x,y]=\operatorname{Im}(\bar x y)`$, $`A=|[m,l]|`$. If $`A_0`$ is the total area of the link triangles, $`A/A_0`$ is the lattice index. The check $`0<A<2A_0`$ proves $`A=A_0`$.

### 4.3 Interval proof that a solution exists

`centers` contains integer complex pairs scaled by $`10^{64}`$. Use the exact dyadic midpoint of the 352-bit Acb enclosure of each quotient as the center $`c_i`$. Take the product of closed complex **disks** of radius $`r=2^{-166}`$, enclosed componentwise in rectangles. Arb real and Acb complex ball arithmetic provides outward enclosures. Each Jet stores value at center, value on box and sparse complex derivative on box. The rules for sums, products and inverses are the usual ones, including $`d(1/u)=-du/u^2`$ with exclusion of zero. Thus the residual vector $`F`$ of products minus one and one side difference is holomorphic near the disks. Positivity is checked throughout.

Let $`J`$ enclose its derivative and let $`B`$ be the exact midpoint matrix of the computed inverse of the midpoint of $`J`$. Any invertible guess for $`B`$ would do. For each row the verifier proves
```math
 |(BF(c))_i|+r\sum_j\sup |(BJ-I)_{ij}| < r 
```
using interval upper bounds. Integrating the derivative proves $`z-BF(z)`$ maps the disks strictly inside themselves and is a contraction in maximum complex modulus. Also $`\|I-BF'(c)\|<1`$ implies $`B`$ is nonsingular. The fixed point is therefore a simultaneous zero. All subsequent interval statements apply to it. No floating-point tolerance is used for an equality.

### 4.4 Horoballs, and both bounds on the height

Let $`h=`$ `level` divided by $`10^{10}`$ in the unscaled charts. For each link triangle $`(a,b,c)`$ check $`D=[b-a,c-a]>0`$. Its opposite hyperbolic face lies on the hemisphere of radius $`|(a-b)(b-c)(c-a)|/(2D)`$. The verifier proves either that this is below $`h`$, or that the triangle is obtuse and its longest side has length below $`2h`$. In the latter case the circumcenter lies outside across the longest side and the nearest point of the closed triangle is that side's midpoint. Hence even there the maximum hemisphere height over the triangle is half that side's length. In either case the entire vertical corner from $`h`$ upwards lies above the opposite face.

For $`v\ne w`$ in the same tetrahedron put $`X=X_{iv},Y=X_{iw},x=X(w),y=Y(v)`$. The change from the $`w`$ chart to the $`v`$ chart is
```math
z\mapsto x+P/(z-y),\qquad P=(X(j)-x)(Y(j)-y)
```
for either other label $`j`$, by the three specified images and the oriented shape. By inversion the $`w`$ horoball maps to a ball of diameter $`|P|/h`$. The check $`|P|<h^2`$ for every pair separates the corners. Since adjacent incident faces match, and the corners never reach opposite faces, this constructs an embedded closed cusp. Its height is $`A/(|m|h)`$ and the lower endpoint follows by strict comparison.

Conversely, the two vertex horoballs are distinct lifts, so at any admissible level $`h'`$ they have disjoint interiors in the whole universal cover. They already touch when $`(h')^2=|P|`$. Hence $`H_{\max}\le A/(|m|\sqrt{|P|})`$. The verifier exhibits at least one pair with $`A^2<(U/10^6)^2|m|^2|P|`$. This upper argument requires no assertion that the first contact must occur along a triangulation edge. For `pairs.py` use the same proof with level $`A/(|m|L')`$ for a specified positive rational $`L'`$ and a specified upper endpoint $`U'`$. Strict corner inequalities allow a small further enlargement, giving strictness at $`L'`$.

## 5. A second proof for 11n_179 and 12n_669, with integers only

Here `check_two_knots.py` uses the Python standard library and nothing else. It does not have to recognize a triangulation as the knot exterior. We construct an auxiliary hyperbolic manifold by gluing tetrahedra and a homomorphism *out of* the knot group into its fundamental group, and prove directly that the homomorphism has the property needed in Proposition 2.

Each file in `two-knots/` contains integers only. The manifold comes from `faces`, `centers`, `m`, `l` and `height`. The fields `m` and `l` are two directed transitions between cusp triangles, and `height` is a **coordinate level in thousandths**. This level $`h`$ is not the height $`H`$. The result is as follows.

| knot | tetrahedra | transition for $`m`$ | transition for $`l`$ | $`h`$ | proved interval for $`H`$ | coefficient of the parallel |
|---|---:|---|---|---:|---|---:|
| 11n_179 | 16 | (5,1,3) | (8,0,3) | 1.469 | (12.002, 12.004) | −1 |
| 12n_669 | 17 | (3,0,1) | (5,2,3) | 1.360 | (12.408, 12.411) | +1 |

The cusps here are slightly smaller than the maximal ones, so the heights are a little below those in §3. Both exceed 12, so Proposition 2 gives $`b_1\ge4`$ again.

These are the PD codes from [KnotInfo](https://knotinfo.org/homelinks/database_download.php), first 11n_179, then 12n_669. The ends at a crossing are in cyclic order, with the first and third entries on the lower strand. Reversing the planar convention only reflects the problem.

```
(6,2,7,1) (3,10,4,11) (14,8,15,7) (11,19,12,18) (22,16,1,15)
(16,22,17,21) (17,13,18,12) (8,14,9,13) (5,20,6,21)
(9,2,10,3) (19,4,20,5)

(1,7,2,6) (3,8,4,9) (5,11,6,10) (7,16,8,17) (9,19,10,18)
(24,12,1,11) (22,14,23,13) (20,16,21,15) (17,3,18,2)
(19,4,20,5) (14,22,15,21) (12,24,13,23)
```

### 5.1 Face and shape conventions

In tetrahedron $`i`$ the entry at face $`f`$ opposite vertex $`f`$ is $`[j,p]`$, pairing to face $`p(f)`$ of tetrahedron $`j`$ by the indicated permutation of vertex labels. Indices start at 0. The checker verifies inverse pairings without a face paired to itself, connectedness, and consistent orientations $`o_j=-\operatorname{sgn}(p)o_i`$ with $`o_0=1`$. It tracks the endpoints of an ordered local edge through both incident faces, verifying no edge is reversed and counting exactly $`n`$ edge classes for $`n`$ tetrahedra. The local sectors at each edge therefore form a cycle with ordinary edge neighborhood. The vertex link triangles are connected by the traversal below, so there is one ideal vertex. Their glued sides form a closed orientable surface with $`4n`$ triangles, $`6n`$ sides and $`2n`$ vertices (one per edge end). Thus the link is a torus.

Assign to the opposite edge pairs represented by 01, 02, 03 respectively
```math
 z_i,\quad 1/(1-z_i),\quad 1-1/z_i
```
with the last two interchanged for $`o_i=-1`$. All $`z_i`$ have positive imaginary part. In the upper half-space chart at vertex $`v`$, list the other labels $`a,b,c`$ in an order making $`(v,a,b,c)`$ have sign $`o_i`$. Normalize $`v,a,b,c`$ to $`\infty,0,1,Z_{va}`$ where $`Z_{va}`$ is the parameter of edge $`va`$. These normalizations agree by direct change of cross ratio. In particular moving the first finite vertex cyclically from 0 to 1 changes the shape to $`1/(1-Z_{va})`$, and opposite edges have the same parameter. At infinity, each edge parameter is the complex ratio of consecutive side vectors emanating from its link vertex in the positive angular direction, recording the dihedral angle and relative scale.

Glue faces by ideal triangle isometries. For each edge require the product of incident parameters with multiplicity to be 1. Indeed, in a development with the edge vertical these successive complex ratios take the third vertices of incident faces once around the axis, taking reciprocals throughout if the reverse direction is chosen. The checker imposes product minus 1 on all but the last class. The product over all classes is identically 1 because each tetrahedron contributes $`(-1)^2`$. All angles are positive, so each edge angle sum is a positive multiple of $`2\pi`$. The total is $`2\pi n`$, hence every sum is $`2\pi`$. This proves nonsingular hyperbolic gluing along the edges.

Develop one copy of each link triangle in the complex plane. Start at $`(0,0)`$ in normalized coordinates, with $`a`$ the smallest available label. Traverse the link in breadth-first order, considering faces in increasing order. A transition $`(i,v,f)`$ leads to $`(j,p(v))`$ for $`f\ne v`$. Place a new triangle by the unique direct similarity matching its two shared points with those of the current triangle, i.e. the points labelled by the two vertices other than $`v,f`$. Consistent orientations put the interiors on opposite sides. Write $`X_{iv}`$ for each placed triple. Across an already placed adjacency the transition from the stored destination to its continued position is a similarity representing the holonomy of the associated tree loop.

At the specified $`m`$ transition require equality of the two directed shared side vectors. Their difference is the final complex equation. Thus this similarity is translation by the difference $`m`$ of the two positions of a matched point, certified nonzero. The link has a nonsingular similarity structure by the edge conditions. Its holonomy is abelian since the link is a torus. Every direct similarity commuting with a nonzero translation is a translation. In particular the other specified transition gives a translation $`l`$ by the same difference rule. It follows that the link metric is Euclidean, complete by compactness, and its universal development is the Euclidean plane. The translations form a lattice of covolume the sum $`A_0`$ of the triangle areas.

In these charts all incident face changes around an ideal vertex, expressed with that vertex at infinity, preserve levels, since they are translations. Indeed the full continued tetrahedron agrees with the placed one up to the matching similarity at infinity, determined by two finite vertices. At sufficiently high levels the corners thus fit into the usual complete torus cusp, with metric $`(|dz|^2+dt^2)/t^2`$ in coordinates $`(z,t)`$ modulo the lattice. The rest is compact. This proves completeness of the hyperbolic manifold and finite volume. By the complete simply connected space form theorem the universal cover is hyperbolic three-space. In particular the cusp lattice embeds in the deck group. Any two charts $`X_{iv}`$ developed with the same initial frame as above are placements of lifted tetrahedra in this one universal cover.

### 5.2 Existence of a simultaneous root

Each center has real and imaginary numerators divided by $`10^{80}`$. Let $`B_0`$ be the product of closed squares of coordinate radius $`r=10^{-65}`$ about these complex centers $`z^0`$. Let $`F`$ consist of the $`n-1`$ edge residuals and the shared side vector difference just described. They are holomorphic on a neighborhood of the box, since every division is checked for nonzero denominator there.

Class `I` stores closed intervals on the grid $`1/Q`$ with $`Q=10^{105}`$. Addition and negation are exact. Products use min and max of the four endpoint products, rounded out by integer floor and ceiling division. Reciprocal of a positive interval uses the reversed endpoints rounded out. Class `C` implements complex arithmetic in rectangles, including inversion by conjugation divided by squared norm, requiring its lower bound positive. Even for squaring, ordinary interval multiplication encloses the answer. The triple in `Jet` tracks $`F(z^0)`$, $`F(B_0)`$, and bounds on each complex derivative throughout $`B_0`$, by the sum, product and reciprocal rules, with missing derivatives zero.

`root` starts with enclosures of $`[F'(B_0)\mid F(z^0)]`$. It swaps rows, scales by the inverse of a fixed nonzero complex midpoint, and subtracts fixed midpoint multiples of other rows. A midpoint is rounded down to a single grid point in each coordinate. For pivot inversion it suffices that the interval encloses the true inverse of that point. Thus for a single invertible matrix $`B`$ the final entries enclose $`[BF'(B_0)\mid BF(z^0)]`$. With $`|x+iy|_*=\max(|x|,|y|)`$ on inputs, multiplication by $`a+ib`$ has operator norm $`|a|+|b|`$, bounded on a rectangle by `mag()/Q`. The last strict test in every row proves
```math
 |(BF(z^0))_i|_*+
 r\sum_j \sup_{B_0}\big\|(I-BF')_{ij}\big\|_{\rm op}<r .
```
Integration along radial segments shows that $`z\mapsto z-BF(z)`$ takes the box into itself, and the derivative term gives a uniform contraction in the maximum coordinate norm. Its fixed point is a root since $`B`$ is invertible. Subsequent bounds use the whole box and the exact geometric consequences of the equations at that root. No floating-point residual is accepted as an equality.

### 5.3 Size and embedding

Write $`[x,y]=\operatorname{Im}(\bar x y)`$. The check $`0<A=[m,l]<2A_0`$ proves that $`m,l`$ form a lattice basis since $`A/A_0`$ is a positive integer. The program uses twice the area of each positively oriented triangle $`(a,b,c)`$, namely $`D=[b-a,c-a]`$. It verifies for every such triangle
```math
 |(a-b)(b-c)(c-a)|^2 < 4D^2 h^2.
```
Thus the circumradius is less than $`h`$. In upper half-space the opposite face lies on the hemisphere with this radius. Consequently the level-$`h`$ corner extends over the whole link triangle, bounded laterally by vertical planes, and misses the opposite face.

For two distinct vertices $`v,w`$ of tetrahedron $`i`$, put $`X=X_{iv}`$, $`Y=X_{iw}`$, $`x=X(w)`$, $`y=Y(v)`$. The direct change from the $`w`$ chart to the $`v`$ chart has boundary formula
```math
 G(z)= x+\frac{D_{ivw}}{z-y},\qquad
 D_{ivw}=(X(j)-x)(Y(j)-y)
```
for either remaining label $`j`$. It interchanges the required finite points and infinity and matches the third point, hence matches the whole tetrahedron by its oriented shape. Importantly, **this is a deck transformation**. Both placements come by continuing the very same initial tetrahedron frame along paths of incident faces, and the two lifts of tetrahedron $`i`$ are related by a deck transformation respecting all labels. This observation will also certify the diagram images.

The horoball above $`h`$ in the $`w`$ chart has Euclidean diameter $`|D_{ivw}|/h`$ after this change, by upper half-space inversion. The checker verifies $`|D_{ivw}|^2<h^4`$ for every pair. Thus all corners in a tetrahedron are disjoint. Together with the opposite face checks and the matching on incident faces, this realizes the whole embedded cusp down to $`h`$. Its torus has lengths scaled by $`1/h`$, giving
```math
 H^2=\frac{A^2}{|m|^2 h^2}.
```
The checker proves the table bounds by squaring. It also checks $`|m|>1`$ in unscaled coordinates, so every nonzero lattice translation has modulus greater than 1 here, by $`hH>1`$ for nonzero $`l`$ coefficient. The program also checks $`hH>1`$ directly.

### 5.4 From the diagrams to the marked cusps

Use one Wirtinger generator per arc between underpasses. The index of label $`t`$ is the number of under-incoming labels strictly less than $`t`$, modulo the crossing count. At an underpass from arc $`a`$ to arc $`a+1`$ with overarc $`b`$ let $`s=+1`$ if the overstrand runs from the second to the fourth PD position, and $`-1`$ otherwise. Use meridians $`M_a`$ with the convention
```math
 M_{a+1}=M_b^s M_a M_b^{-s}.
```
Following the knot from a chosen starting arc, put $`P_a=M_b^s`$ and multiply these successive factors **on the left**, starting with the identity, to obtain $`W`$. Then $`W`$ represents a parallel up to inversion and a power of the starting meridian.

To explain the convention, in the usual right-conjugation presentation the next generator is $`Q_a^{-1} M_a Q_a`$ with $`Q_a`$ a signed overpass meridian, and the parallel is read by multiplying the signed overpass meridians in traversal order on the right. These are the Wirtinger presentation and peripheral word, see [Eisermann, *Homological characterization of the unknot*, §1.3, Theorem 13](https://pnp.mathematik.uni-stuttgart.de/igt/eiserm/publications/chartriv.pdf) or [Burde and Zieschang, *Knots*, §3B](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/burdzies.pdf#page=51). The word comes from a nearby push-off with paths to a basepoint above the diagram. Each passage under an overarc changes the path by one signed overarc loop and transports the local meridian by conjugation. A framing correction only multiplies by a power of the starting meridian. The two possible signs are distinguished by the two directions of the overstrand because the first PD entry is always under-incoming. Reversing all meridian choices if necessary lets the right-conjugation formula use exponent $`-s`$ (inverting generators reverses the exponents for the same conjugators). Thus in our displayed convention the rightward product of the $`Q_a=P_a^{-1}`$ for the push-off is $`W^{-1}`$. Only absolute winding is needed.

### 5.5 The proposed images are deck transformations

The certificate lists three arc indices in `seed`. Assign the first the translation $`u=\pm m`$, with the sign from the field `sign`. For each other seed take the tuple $`(i,v,w,k)`$ from `charts`. Postcompose the chart change $`G`$ of §5.3 by translation by $`km`$, replacing $`x`$ there with $`x'=x+km`$. Conjugate translation by $`u`$ by this composite, so it fixes $`x'`$. Its determinant-one matrix is
```math
 \begin{pmatrix} 1+x'r & -(x')^2r \\ r & 1-x'r\end{pmatrix},
 \qquad r=u/D_{ivw}.
```
This follows by multiplying the matrices of the fractional linear maps. Every factor is a deck transformation. Assign remaining arcs by the displayed Wirtinger formula or its inverse whenever the overarc and one underarc are known. The checker verifies that this succeeds and then checks **every** relation, including those used to assign images.

### 5.6 A discrete test for equality

For a determinant-one matrix with entries $`a,b,c,d`$ representing a deck transformation, if $`c\ne 0`$ then the image of the horoball above $`h`$ has Euclidean diameter $`1/(h|c|^2)`$. This follows by writing its action as $`a/c-1/(c^2(z+d/c))`$. Its center at infinity differs from the original one, so embeddedness forces $`|c|\ge 1/h`$. If $`c=0`$, the transformation stabilizes the cusp lift and is a translation in the certified lattice. Hence $`a=d=\pm1`$, and its translation has modulus $`|b|`$.

For the matrix of each proposed conjugate times the inverse of the next generator the interval tests give $`2h|c|<1`$ and $`|b|<1`$. Therefore it represents the identity, by the preceding dichotomy and the lattice bound in §5.3. This proves the relations exactly in $`\mathrm{PSL}_2(\mathbb C)`$ and defines the required group homomorphism.

The product $`W`$ centralizes the starting translation by the now proved relations, hence fixes infinity and is a cusp translation. Read its vector $`t`$ as the upper right entry divided by the lower right entry. Its $`l`$ coefficient $`[m,t]/[m,l]`$ is an integer. The checker places it strictly between $`-2`$ and 0 for the first knot and strictly between 0 and 2 for the second. Thus it is $`-1`$ and $`+1`$ respectively. This completes the peripheral verification.

## 6. Upper bounds

All 22 upper bounds were known (see [PRIOR_WORK.md](PRIOR_WORK.md)). We give explicit surfaces so that the proof does not depend on the tables.

### 6.1 State surfaces

Nine knots are treated this way: 11n_179, 12n_669, 12n_671, 12n_682, 12n_698, 12n_788, 12n_847, 12n_865 and 12n_882.

A PD tuple $`(a,b,c,d)`$ is in cyclic order with the first strand under. Number crossings from zero. Bit zero at position $`i`$ of `mask` joins $`ab,cd`$ and bit one joins $`ad,bc`$. These pairs on arc labels form a union of cycles. `check_upper.py` counts components by merging sets and verifies traversal in increasing cyclic order. It tests that some smoothing joins two incoming ends. Cap the planar state circles by disjoint disks above the diagram (outer disks higher, with vertical collars). Put half-twisted bands below the plane in disjoint crossing boxes with twists recovering the PD crossings. This constructs an embedded spanning surface, connected by connectedness of the diagram. An orientation would induce one of the two boundary orientations. The two ends joined at a band foot would then be one incoming and one outgoing, a contradiction. Retraction to the disk and band graph gives $`b_1=1+n-\#\text{circles}`$. For the eight states on 12-crossing diagrams this is $`13-9=4`$, and for 11n_179 it is $`12-8=4`$.

For example, the state circles of 11n_179 (mask 0) and 12n_669 (mask 799) are

```
0      (1 7 15) (2 6 21 17 13 9) (3 10) (4 11 19) (5 20)
       (8 14) (12 18) (16 22)
799    (1 6 11) (2 7 17) (3 9 18) (4 8 16 20) (5 10 19)
       (12 24) (13 23) (14 22) (15 21)
```

The Lean files check the state circles of all nine knots, the pair of incoming ends and the count of circles. They do not check anything about geometry.

### 6.2 Normal surfaces

The other thirteen knots have records that prescribe actual embedded surfaces by standard normal coordinates, using the normal surface approach of [Benjamin Burton and Melih Ozlen](https://arxiv.org/abs/1107.2382). Use Regina 7.3.1.1 with default random seed reset, construct the PD link complement, call `idealToFinite` and `intelligentSimplify`, keeping the resulting tetrahedron ordering. This yields a valid oriented-manifold triangulation with one vertex and two boundary triangles. `sig` checks its isomorphism signature. The coordinates refer to the replay order, not to any numbering recovered from the signature.

In tetrahedron $`i`$ take entries $`7i`$ through $`7i+3`$ of `coords` as counts of triangles about vertices 0 through 3. Entry $`7i+3+j`$ for $`1\le j\le3`$ counts quadrilaterals separating edge $`0j`$ and its opposite. All are nonnegative integers. At most one quad type occurs per tetrahedron. These disks can be placed in disjoint parallel layers, triangle stacks near vertices and the single quad stack between the two opposite edges. In face $`f`$, the number of arcs cutting off vertex $`a`$ equals the triangle count at $`a`$ plus the quad count of type $`a\mathbin{\mathrm{xor}} f`$. Compare these numbers across every face pairing, transporting the cut-off vertex. This allows all arcs to be glued in order, giving an embedded proper normal surface. Indeed along each edge the ordered sets of intersection points agree through every sector, and at each such point the sectors form a disk or boundary half-disk. This is also an explicit reconstruction prescription without choices affecting normal isotopy.

After these checks Regina computes connectivity, orientability, number of boundary curves, Euler characteristic and weight on edge `mer` directly on the surface. It is connected, nonorientable, has one boundary and Euler characteristic $`-2`$ for 12n_113 and $`-3`$ otherwise. The weight on that boundary edge is exactly one.

In a one-vertex two-triangle torus each edge is a primitive slope meeting the other two slopes once (cut the torus to the two-triangle parallelogram). Fill with cuts zero at `mer` and one at both other edges. Regina checks this filling is $`S^3`$ by sphere recognition. Since the knot is nontrivial by its certified hyperbolic structure, the Gordon–Luecke surgery theorem makes this edge a meridian. A boundary circle meeting it once has algebraic intersection of absolute value one. In meridian-longitude coordinates it is therefore $`(p,1)`$ up to sign. Isotope it to that linear curve and extend to the core of $`D^2\times S^1`$ by the embedded annulus $`(r,t)\mapsto (r e^{ipt},e^{it})`$. This yields a nonorientable spanning surface of unchanged Euler characteristic. Thus $`C(K)\le 3`$ for 12n_113 and $`C(K)\le4`$ for the other twelve knots.

## 7. Conclusion

A connected spanning surface of 12n_113 has $`b_1\ge3`$, and one of any other knot in the theorem has $`b_1\ge4`$, by §3. The surfaces of §6 are nonorientable and attain these values. This proves the theorem. The proof says nothing about surfaces in the four-ball.

## 8. The comparison tables

The file `ranges.csv` covers the 573 knots whose crosscap number is given as a range in KnotInfo 2026.12.16. `known.csv` covers the 2,397 hyperbolic knots there with a single value of the crosscap number. The seven knots 3_1, 5_1, 7_1, 8_19, 9_1, 10_124 and 11a_367 have a value and are torus knots, so they are left out. In both cases `tables.py` checks the certificate of every knot again, computes the bound of Proposition 2, and compares it with the CSV file. It also checks that the certified upper end of $`H_{\max}`$ gives the same integer, so a larger cusp could not improve any bound. As a separate consistency test, it checks that KnotInfo's decimal value of $`2V/|m|`$ lies between our two bounds. This proves nothing about the geometry, since that value is numerical. For each range whose upper end is attained, the program also checks the surface of §6.

The remaining upper bounds and all genera in the tables are quoted from KnotInfo. Let $`u`$ be the known upper bound for the crosscap number and $`g`$ the genus. A knot with a bound above $`\min(u,2g)`$ would contradict the inequality or the quoted data. There is no such knot.

**Alternating knots with 13 crossings.** This is a consistency test only. KnotInfo leaves the crosscap number blank for all 13-crossing knots, so we compute it, by a known method. For a nontrivial alternating knot some nonorientable state surface of an alternating diagram realizes the crosscap number, by [Adams and Kindred, as stated by Kindred, Corollary 2.4](https://arxiv.org/pdf/1905.11367#page=6). A coherent smoothing at every crossing gives the orientable Seifert surface, and every other state is nonorientable by the argument of §6.1. `states.cpp` runs through every mask except the coherent one. It starts with 26 labels, merges each smoothing pair and decreases the component count when the two roots differ. The crosscap number is the minimum of 14 minus the final count. `alternating.py` checks that the labels alternate between over and under. The knot 13a_4878 is the torus knot $`T(2,13)`$, with crosscap number 1, and is left out of the hyperbolic test. Each of the other 4,877 has its own certificate, and the results are in `alternating.csv`. The complete table of these crosscap numbers was published earlier by [Bahena, Kindred and Parsley](https://arxiv.org/abs/2512.09887), and it is not a result of this work.
