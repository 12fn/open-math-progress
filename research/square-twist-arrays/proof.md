# Flat layer orders for square-twist arrays

## 1. Statement and scope

In [Hull, Coloring connections with counting mountain-valley assignments, §3.1](https://arxiv.org/pdf/1601.02727#page=4), the twist is a quarter turn. Figure 2 uses a checkerboard of mirror images, with two straight parallel crease segments between neighbors, and both lines of each exterior pleat going to the rectangular boundary. With center-to-corner radius 1, the small squares are diamonds with axial vertices, the pleat width is 1, the depicted center pitch is 4 in both directions, and the boundary lies 2 beyond the outer centers. For instance at the upper left the east tip sends rays east and north. Reflect across each successive bisector to get the other twists. There is no length prescription in the text. We distinguish the drawing from the entire nondegenerate family of this type.

**Theorem 1.** For all positive integers m,n the pattern in that drawing, continued to m rows and n columns, has exactly
```math
2^{2mn+m+n}
```
globally flat-foldable MV assignments. More generally, let the centers have arbitrary horizontal and vertical spacings greater than 2, constant down each column gap or along each row gap, and arbitrary four margins greater than 1 measured from the outer centers. Every locally valid assignment folds if and only if every center spacing is at least 3. If some spacing is less than 3 there is a two-twist obstruction. All these dimensions scale with the radius.

These parameter ranges describe straight aligned paired pleats on the mirror grid. At an edge the separation of the two crease lines equals the diamond radius at both ends, so all radii agree. The aligned reflected endpoints force row and column alignment. The shortest segment between neighbors has length pitch minus 2. Equality to zero would merge vertices and change Hull's graph. Likewise margin 1 changes the boundary incidence. Arbitrary larger margins are included. Straight cuts shortening exterior rays while retaining the whole twists are also possible by restriction from a larger pattern.

A global folding here means a continuous piecewise isometry with all specified bends fully folded and a consistent noncrossing layer order. No rigid folding motion is asserted. We prove a more general theorem to expose the geometry behind the spacing threshold.

### Guide to the proof

Sections 2–5 suffice for Theorem 1. The key is to order the layers separately over the small rectangles of the **image** grid. The rectangle covering its own grid box receives a pair of layers near a side. The outer layer of that pair can receive a further pair near a corner. A fixed order for these insertions survives deletion of turning layers, even when two insertions come from opposite sides. Section 6 uses an incidence argument for constant chirality, [the appendix](mixed.md) treats mixtures, and §7 counts the first failing family. [Verification notes](verification.md) describe the independent checks.

## 2. Geometry and local assignments

Use unit pleat width. Let $`k>0`$ be the run along a pleat across its sloping end, and put
```math
a=(k+1)/2,\qquad b=(1-k)/2.
```
The central square has vertices $`E=(a,b)`$, $`N=(-b,a)`$, $`W=(-a,-b)`$, $`S=(b,-a)`$ relative to its center. E sends rays east and north, and the other rays are given by quarter turns. Thus the east pleat spans $`-a\le y\le b`$ and ends at the segment SE. Its acute angle is $`\theta=\arctan(1/k)`$ and the central square will turn clockwise through $`2\theta`$ relative to the surrounding translated rectangles. This follows also from the reflection formula below. Take reflected copies at alternate sites. The nondegenerate aligned array has pitches $`d>2a`$ and margins $`M>a`$. Hull's pattern has $`k=1`$. In units of square side the pleat width is $`\sin\theta`$. Uniformly rescaling gives any absolute width.

**Theorem 2.** For $`k\ge1`$ in this mirror family all local assignments fold exactly when all pitches satisfy $`d\ge2a+1`$. For $`0<k<1`$ even a single twist with sufficiently long arms can fail.

The faces are central squares D, rectangles Q in the spaces between twists (including boundary spaces), and pleat faces P, one per neighbor link or outgoing boundary pleat. Each P is a trapezoid in the mirror family. For example the northeast rectangle at the reference twist begins at (a,b), the southeast rectangle at $`(b,-a)`$ going east and south. The corners and strips fill the original plane locally by these formulas, and agree on the midlines between centers by reflection. This also describes the rectangular truncations. Faces are convex.

Develop the sheet with the rectangles face up. Translate each corner rectangle inwards by 1 in each coordinate relative to the signs of its quadrant, using its twist's original and developed centers as origins. Thus NE uses $`(-1,-1)`$, SE uses $`(-1,1)`$. The developed centers have pitches $`s=d-2`$. On the east P use
```math
(x,y)\longmapsto (x-1,-k-y).
```
These maps agree on the two rays by substitution and are reflections of one another there. E maps to $`(-b,-a)`$, S to $`(-a,b)`$. The rotation of the square taking E to $`(-b,-a)`$ takes S to $`(-a,b)`$ as well, since these pairs are related by quarter turns. Its cosine and sine are $`(k^2-1)/(k^2+1)`$ and $`-2k/(k^2+1)`$. On the common edge it agrees with P, with opposite orientation. Rotate and mirror these formulas everywhere. They agree between centers since a translation by d followed by the opposite unit shift agrees with a translation by s and the original shift $`(d-1=s+1)`$. This checks the maps on whole common rectangles and pleats. All folded positions are forced up to a plane isometry by reflection along the connected face graph.

For a pleat e write A for the rectangle incident along its longer side (SE for the east pleat), B for the other rectangle (NE), $`P_e`$ for the trapezoid. At either end D is incident along the bevel. Hull’s argument at 45° works at $`\theta`$ because the sectors are $`\theta`$, $`\pi/2`$, $`\pi-\theta`$, $`\pi/2`$ in cyclic order up to reversal. By Big-Little-Big the two rays bounding $`\theta`$ have opposite MV signs. By Maekawa the pair bounding $`\pi-\theta`$ have equal signs. Thus the bevel has the sign of the B side, opposite to that of the A side. The following single-vertex orders show local sufficiency.

At E take $`P=P_e`$ and let R be the north pleat. Measured from the positive horizontal, the sectors of P,B,D,R are respectively $`[0,\pi-\theta]`$, $`[0,\pi/2]`$, $`[\pi/2-\theta,\pi-\theta]`$, $`[\pi/2-\theta,\pi/2]`$. With layers listed from bottom to top, use P,B,R,D or P,D,R,B, or their reversals, restricted to each angular interval. In the common overlap R lies between B and D, and P is extreme. At the two interior rays R meets its immediate neighbor, and at the outside rays only the joining faces are present. This realizes all four local choices because the two pleats have opposite face orientation to B and D. All vertices are equivalent under rigid motions and reflections.

Fix the convention that at a valley the face-down sheet goes above the face-up sheet (reverse all orders for the opposite convention). Then the two choices for e are exactly
```math
A<P_e<B,\quad P_e<D\text{ at both bevels},                 \tag{+}
```
or all inequalities reversed (−), with only the existing bevel used at the boundary. The rule says which sheet goes above at a crease. It does not require disjoint faces to be comparable. Every crease belongs to one such group, so the independent binary choices give $`m(n-1)+n(m-1)+2m+2n=2mn+m+n`$ bits. This is Hull's count in [Theorem 3.5](https://arxiv.org/pdf/1601.02727#page=4), where the connected pieces of the origami line graph play the part of the pleats. For the single twist the count of 16 is already given by [Greenberg, Gong, Magleby and Howell (2011), Figs. 6–8](https://ms.copernicus.org/articles/2/217/2011/ms-2-217-2011.pdf#page=7).

## 3. The layer criterion and a decomposition of the folded image

We use the full facewise conditions, as in [Akitaya, Demaine and Ku, §3, Theorem 1](https://erikdemaine.org/papers/FlatFolder_OSME2024/paper.pdf#page=6). Specify a strict total order over each open region. Across every open segment of the arrangement the order of continuing sheets must agree. On each side, a pair turning back together along the segment must enclose no continuing sheet (taco-tortilla), and two pairs turning back to the same side must not alternate (taco-taco). Pairs turning to opposite sides impose no mutual constraint. These checks suffice here. Indeed two open convex faces overlap in a convex open set, where the comparison propagates along a path crossing one segment at a time, avoiding the finitely many vertices. Hence comparisons are well defined and antisymmetric, and on every common triple they are transitive. The checks also cover artificial cuts by treating a through sheet as one face. This is exactly the convex-face criterion, including the consistency of through layers. In particular one must check positive-length coincidences but no extra order is imposed on isolated contacts. Equivalently the checks around any vertex apply in cyclic order to a sufficiently small linking circle. At the spacing threshold the distinction between nesting and alternation will matter.

Assume $`k\ge1`$ and put $`h=k-1=-2b`$. At first extend the outer arms to infinity. This is only a convenience for constructing orders on a finite sheet. End cuts simply delete layers outside the sheet, which preserves all of the checks. In particular one may perform the construction with arbitrarily large outer margins and then restrict. Write
```math
L=s-h=d-2a
```
for the length of each corresponding gap. Assume all finite $`L\ge1`$.

In each coordinate separate the developed center lines by placing a band of width h centered at each line. Between these bands are intervals of lengths L, the two exterior ones unbounded. The products of two gap intervals will be called **boxes**. The other products are h by h central squares and h by L corridors (absent at $`h=0`$). These are subdivisions of the image plane only. Each box carries its own rectangle Q, called its owner. The following gives the full list of covering faces. All descriptions of regions and inequalities are for generic points, with boundaries handled separately.

* Each rectangle Q covers its box. It extends at each finite end in just one coordinate by $`h+1=k`$, thus across the adjacent corridor and one unit into the next box. For instance NE begins at $`(h/2,-a)`$, SE at $`(-a,-h/2)`$ with the latter going south. A box with a horizontally extended owner has vertically extended neighbors and conversely. At an unbounded end there is no neighboring box, crease or extra test.
* A box with owner A receives layers across the available sides **parallel** to the direction of extension of A. Across such a side the neighboring owner B extends into A. Write e for the corresponding pleat. At distance $`0<t<1`$ into A from the side, include $`P_e,B`$. Near either finite endpoint of that side, let u denote distance along the side from that end. Also include $`P_f,D`$ if

  ```math
  ku+t<1, \tag{1}
  ```

  where f is the perpendicular pleat along that end of B's box, directed from B to its neighbor in the sense “long side to short side”. D is the square of that twist. Both ends and both receiving sides are tested independently.
* A corridor has one rectangle owner B extending across it. It also receives a pair $`P_f,D`$ from each finite end, with f as above. For the corridor between A and B measure r from the A end of its width toward B, $`0<r<h`$. The test is $`ku<1+r`$. Thus the reach at the A side is 1/k and at the B side it is 1.
* An h by h central square carries D alone.

Here is a coordinate verification that includes the corners. Work at the reference twist. For the SE box put $`x=h/2+u`$, $`y=-h/2-t`$. The east P is the strip $`-a<y<-h/2`$ bounded at the left by
```math
x=-a+k(-h/2-y).
```
This left limit varies from $`-a`$ to h/2. Consequently the whole length of the receiving side in the box has P for $`0<t<1`$. The north P lies in $`h/2<x<a`$ above the line
```math
y=-a+k(x-h/2).
```
In the SE box this is exactly (1), also the part occupied by D, whose other three half-plane conditions are automatic there. In the corridor above, the same line gives $`ku<1+r`$. The remaining part of the east P to the left of the box is accounted for by rotating this north-pleat calculation. More explicitly the part with $`x<h/2`$ lies in the corridor immediately west of the SE box and then the SW box, as far as $`x=-a`$. The four sides of D are rotations of the displayed north line with D on the upper side there. For example with $`x=h/2+u`$ and $`-h/2\le y\le h/2`$ the east side condition for D is $`y\ge-a+ku`$. The other three bounds are $`y\le a+k(x+h/2)`$, $`x\ge-a+k(-h/2-y)`$, and $`x\le a+k(h/2-y)`$, all automatic there for $`0\le u\le1`$. For the SE box these same three bounds hold on the test triangle, since $`0\le t\le1`$ and $`x\ge h/2`$. Substituting the vertices of the central h by h square shows it is contained in D. The four vertices of D lie in $`[-a,a]^2`$. Rotation, reflection and the matching right-end formulas account for the entire trapezoid of every pleat. Since the reach beyond a band is at most one and each gap is at least one, no part extends across another whole gap into its far neighbor. This proves the list also when two or more of the tests succeed. Unbounded ends simply have no end test.

## 4. An order for every size, including equality

At each rectangle X fix once and for all a priority order of the at most two pleats with long side on X. The following insertion rule uses the same priorities every time X occurs.

* Start with X. An attachment on e consists of $`P_e`$ followed by an ordered group containing a distinguished layer Y. Put this entire attachment above X for +, below X for −, with $`P_e`$ on the end nearer to X. The group keeps its own bottom-to-top order even when placed below X. On the same side put attachments in order of priority going away from X. Omit absent attachments.
* In a box start with A. For each receiving side that contributes, use its e attachment with $`Y=B`$. Construct the group on B by the very same rule with the contributing f attachments, each having $`Y=D`$ alone. In a corridor start directly with B and use these latter attachments. In a central square take D alone.

Thus for example for positive e the entire group on B is above $`P_e`$, including D whenever it occurs there. In a secondary attachment on f, $`Y=D`$ is on the short-side layer's side of $`P_f`$, as required by (+). The output is a total order since each listed face occurs exactly once. The rule is always applied with long exterior arms. On a shorter sheet the order is the restriction of this one, since the owner of an exterior box may itself be cut away there. Removing arbitrary whole attachments leaves the rule for those remaining.

For instance the complete five-layer table at the pictured spacing is as follows. Here e comes from the side and f from its endpoint. Each sequence reads from bottom to top.

| e | f | Stack |
|---|---|---|
| + | + | A, $`P_e`$, B, $`P_f`$, D |
| + | − | A, $`P_e`$, D, $`P_f`$, B |
| − | + | B, $`P_f`$, D, $`P_e`$, A |
| − | − | D, $`P_f`$, B, $`P_e`$, A |

Deleting the bevel pair $`P_f,D`$ recovers the forced pleat triple. Deleting $`A,P_e`$ leaves the triple ordered by f. These are the two ways a five-layer stack is used at an interface.

We check all open segments, using the notation of §3. Statements about what meets the segment refer to one-sided limits at a generic point.

1. Inside boxes or corridors a sloping test boundary adds or removes just the consecutive pair $`P_f,D`$, joined at its bevel. At $`t=1`$ the group on B has no end contributions, so the short-side turn $`P_e,B`$ is consecutive. These operations leave all through orders unchanged. If several tests change together, each disappearing pair of these types is a disjoint consecutive pair on its own side. In particular this covers coincident sloping segments.
2. At the A side of a corridor $`(t=r=0)`$, the through layers are B with its end attachments for $`ku<1`$, in identical order. The long-side turn $`A,P_e`$ disappears from the box. If the gap normal to this side exceeds 1 it is consecutive. If the gap equals 1, the opposite attachment also disappears there as a short-side turn $`P_{e'},B'`$, with no end contributions. It is consecutive and either outside or nested inside the long-side turn. No through layer lies inside either turn.
3. At the B side $`(r=h)`$, the corridor has B and the pairs $`P_f,D`$ for $`u<1`$. In B's box the f attachment now consists of $`P_f`$ and the group on the next rectangle C. At this edge for $`u<1`$ that group consists of C with one attachment $`P_g,D`$, where g is the next pleat around the twist. Indeed (1) for that box reads k times distance from this edge plus u less than 1. The other end of f is at distance at least 1, so cannot contribute there. The turn $`C,P_g`$ is consecutive. Deleting it leaves precisely $`P_f,D`$ in the same order relative to B and to every other such pair as in the corridor. This argument applies simultaneously at both ends when the reaches overlap. For example at the upper side of the reference east corridor, f is north, C is NW and g is west at the left endpoint.
4. On a corridor end adjacent to a central square $`(u=0)`$, only B and the near pair $`P_f,D`$ occur in the corridor, since the other reach is strictly less than 1 for $`0<r<h`$. The consecutive long-side turn $`B,P_f`$ leaves D alone.
5. At $`h=0`$ the two sides in steps 2 and 3 coincide. Their common through list is exactly B with its f pairs for $`u<1`$. The turns of step 2 are on one side, those of step 3 on the other. Thus the same checks apply directly, including when a normal gap equals 1.

These cases exhaust the subdivision and image edges. They verify all turns with the prescribed polarities, through consistency, and noninterleaving. The construction gives global flat folds for every word of signs. At Hull’s depicted pitch 4 the gaps L are 2. Each box therefore receives at most one primary and one secondary attachment at any generic point. Nothing at four-cell corners requires choosing another order.

## 5. Sharpness and an exhaustive two-twist obstruction

Suppose $`k\ge1`$ and a horizontal pitch has $`0<L<1`$. Orient axes by reflection so the upper rectangle B between those two twists starts at $`x=h/2`$ and ends at $`x=s-h/2`$. (The same argument works below or after a quarter turn.) Just above $`y=h/2`$ in a nonempty open horizontal strip, B spans that whole interval. The two upward pleats U,V have B on their long sides. In coordinates $`z=x-h/2`$ they cover respectively
```math
(0,1),\qquad (L-1,L).
```
Indeed at $`y=h/2`$ the north bevel reaches $`x=a`$, and the opposite end of each pleat is beyond this height by a positive gap or a positive boundary surplus. Choose the strip sufficiently short. Their long-side creases are at $`z=0`$ and $`z=L`$.

Give both pleats sign +. On their common open interval all six orders of B,U,V are exhausted as follows. Four violate $`B<U`$ or $`B<V`$. In B,U,V the continuing U is between B and V at $`z=L`$. In B,V,U the continuing V is between B and U at $`z=0`$. Neither is permitted. The same holds with all orders reversed. Convexity ensures these comparisons cannot change inside the common strip. Other layers, even coincident additional folds, cannot repair either violation because the offending sheet passes through the crease in its interior. This proof projects *every* possible global order onto three layers and does not assume orders can be extended to one total stack of the whole sheet.

For specificity take one row of two unit diamonds at (0,0),(5/2,0), the reference twist on the left and its mirror on the right. Use margin 2 on all four sides, so the sheet is $`[-2,9/2]\times[-2,2]`$. Use + on **all seven pleats**, i.e. valleys along the long sides and mountains on short sides and bevels with our convention. The local argument in §2 verifies the assignment. Here $`L=1/2`$. No one-twist example in this mirror family at $`k\ge1`$ can fail, by §4 with no finite gaps. Thus two is smallest by number of twists, with no failure at all for the dimensions depicted by Hull. The six-order proof and the separate computation concern the free-spacing family, not a failure at pitch 4.

In fact in each row with such a horizontal gap the two corresponding upward or downward pleat bits must differ. Select disjoint pairs of columns with short gaps, and every other row to avoid reusing vertical pleats. For q selected column pairs this gives $`q\lceil m/2\rceil`$ independent restrictions, so the global fraction is at most $`2^{-q\lceil m/2\rceil}`$. In particular if all horizontal pitches are short, take $`q=\lfloor n/2\rfloor`$. Interchange rows and columns for the vertical version. A [sharper count](short-pitches.md) uses every distinct shared rectangle.

Finally suppose $`0<k<1`$. Take a single twist with all margins 3. Since $`b>0`$ all four Q contain the developed origin in their interiors, by the NE and SE formulas and symmetry. For the pleats it suffices by rotation to note that the east strip contains $`y=0`$ and its left limit there is $`-a+kb=-(1+k^2)/2<0`$. Give each pleat the sign forcing $`A<P<B`$. This forces $`SE<NE<NW<SW<SE`$. It is locally valid by §2 but has no transitive order at the origin. This is the cyclic obstruction discussed by [Witham](PRIOR_WORK.md). Thus the universal assertion already fails immediately beyond $`\theta=45^\circ`$ in the direction of increasing $`\theta`$. This counterexample needs room for the stated overlaps and makes no claim about every shorter cut.

## 6. Constant chirality and other regular twists

The same-chirality case has parallelograms in place of trapezoids. The layer order below uses a different decomposition. It also handles triangular and hexagonal twists. Here are precise patterns and parameter ranges.

**Theorem 3.** In the construction below let (n,r) be (4,4), (3,6) or (6,3). Take any positive side lengths $`\ell`$ and c for the regular n-gons and r-gons. Let the acute angle of the connecting parallelograms be $`\theta`$. If
```math
0<\theta\le \tfrac12\min(\alpha,\beta),\qquad
\alpha=\pi-2\pi/n,\quad \beta=\pi-2\pi/r,
\tag{2}
```
every locally valid choice of the pleat signs folds, for the whole periodic pattern with arbitrary, even nonperiodic, signs. This gives finite folds by restriction. The bounds 45° and 30° are sharp for an assertion uniform in both lengths. [Witham](PRIOR_WORK.md) already gives the cyclic obstructions for a square and a triangle. For a hexagon alone that argument gives 60°. Here both kinds of polygon must fit together. The secondary polygons rotate by $`2\theta`$, with pleat width c $`\sin\theta`$ and length $`\ell`$.

### 6.1. The pattern

Begin with the regular tiling by n-gons of side $`\ell`$, so r meet at a vertex. Call the polygons Q, and write z for a center in the complex plane. Centers across a side differ by $`L\nu`$ where $`L=\ell\cot(\pi/n)`$ and $`\nu`$ is the unit outward normal. Move each center to
```math
[1+(c/L)(\sin\theta-i\cos\theta)]z
```
and keep the local polygon offsets fixed. Insert a parallelogram P connecting corresponding sides across each old edge. Around each old vertex the translated copies of that vertex form a regular r-gon D of side c because their differences are the center differences multiplied by $`(c/L)(\sin\theta-i\cos\theta)`$. This is the unfolded sheet. On an edge traversed counterclockwise with Q on the left, tangent $`\tau=i\nu`$, the displacement across the parallelogram is
```math
c(\sin\theta\,\nu-\cos\theta\,\tau).
```
Thus the corner of P at the beginning of this edge is obtuse. Each vertex has the four sectors $`\alpha`$, $`\theta`$, $`\beta`$, $`\pi-\theta`$ in cyclic order up to reversal, with $`\alpha+\beta=\pi`$.

This construction tiles the plane, including for very unequal lengths. A reference cell complex is obtained by using $`c=L`$ and $`\theta=\pi/2`$ for the sheet. Equivalently take the old tiling doubled, keep a concentric half-scale polygon in each tile and join corresponding sides across old edges by rectangles. The gaps around the old vertices are the regular polygons on the corresponding half-scale corners. To see the partition inside a doubled tile, project each inner side perpendicularly out to the corresponding outer side. The strips have disjoint interiors (each is in its own center-to-side sector), and the corner pieces are bounded by two half-strips and the two outer edges. Around a vertex these pieces join along radial segments to give the stated gap. Map this reference plane face by face to the new positions, affinely on the parallelograms and by direct similarities on all regular faces. The maps match on each edge. All faces preserve orientation, and the sectors at each vertex fill exactly one turn. Hence this is a local homeomorphism. It differs from an orientation-preserving similarity by a bounded amount by periodicity. It is therefore proper and one-to-one onto the plane. For instance the winding number of the image of a large circle about any fixed image point is one by the bounded straight-line homotopy to the similarity, and each preimage contributes +1. This establishes the planar pattern without assuming no remote overlap.

Now change the center formula to
```math
[1+(c/L)(-\sin\theta-i\cos\theta)]z.
```
Keep Q's orientation fixed again. The changed transverse displacement is exactly reflection of P across the Q edge. The corresponding vertex differences for D are multiplied relative to the unfolded sheet by
```math
\frac{-\sin\theta-i\cos\theta}{\sin\theta-i\cos\theta}
=e^{-2i\theta}.
```
Thus the maps glue and every crease is fully bent. The new multiplier of z is nonzero because $`\cos\theta>0`$. Again the developed map differs by a bounded amount from a direct similarity. At every generic point p the finite numbers of covering faces satisfy
```math
\#\{Q,D\}-\#\{P\}=1.                          \tag{3}
```
Indeed use the same winding number argument. A covering face contributes +1 or $`-1`$ according to orientation. More explicitly, sum the boundary windings of all pieces of a large disk cut by the creases. Interior arcs cancel, and a piece contributes its orientation sign exactly when its interior maps over p. The disk can be taken to contain all preimages. This also proves local finiteness of the image arrangement by properness and periodicity.

By Big-Little-Big and Maekawa the two signs at an acute P corner differ and the two at an obtuse P corner agree. This holds since $`\theta`$ is strictly smaller than $`\alpha`$ and $`\beta`$ in (2). Thus for each P we can choose independently which of its two **obtuse corners** gives the two neighbors above P. The other two neighbors are below P. These necessary rules suffice by the construction to follow. They are locally sufficient also for $`0<\theta<\min(\alpha,\beta)`$. In the fan of §2 replace $`\pi/2`$ in B's sector endpoint by $`\alpha`$ and replace $`\pi/2-\theta`$ in D's starting angle by $`\alpha-\theta`$. The two inside endpoints are then $`\alpha-\theta`$ and $`\alpha`$, and exactly the same four orders work.

For square twists at unit width take $`c=\sqrt{1+k^2}`$, $`\cot\theta=k`$. With the handedness of §2 the same-chirality neighbor displacements on the sheet are $`(\ell+1,-k)`$ and $`(k,\ell+1)`$, and after folding $`(\ell-1,-k)`$ and $`(k,\ell-1)`$, directly by the center formulas. In particular the usual skew square grid is included, with **no** lower bound on ℓ beyond positivity, provided all the rectangles are squares of the same side ℓ and the sheet is part of this periodic pattern. This fails for unequal gaps or long outer arms. For example two same-handed diamonds with ℓ=1/2 and outer rectangles of side 3 have locally valid words that do not fold, by the three-layer argument of §5.

In detail, take centers (0,0) and $`(3/2,-1)`$, which develop to (0,0) and $`(-1/2,-1)`$. The two north pleats span (0,1) and $`(-1/2,1/2)`$ in the horizontal coordinate just above height 0. Their shared rectangle spans (0,1/2). Its two creases now meet a long and a short end respectively. Choose both pleats above that rectangle. Each passes through the other turn, just as in §5.

Return to the periodic construction. A reflected version is equivalent. This is the constant-chirality alternative in [Hull, Michelen and Yap, Fig. 2(b)](https://arxiv.org/pdf/2502.04279#page=12).

### 6.2. Geometry at a generic image point

Call a face active when its image contains p in its interior. A positive face is a Q or D, a negative one a P. Incidence always refers to the **original** sheet. We prove three facts.

**At an obtuse corner of an active P, at least one of the two incident positive neighbors is active. If both are, the other pleat at the vertex is active too.** Put the corner at 0 and write the edge directions as unit vectors of arguments 0 and $`\pi-\theta`$, using reflection if needed. Call the positive neighbors X and Y, of side lengths $`a_0`$ and $`b_0`$ and interior angles $`\alpha_0`$ and $`\beta_0`$ respectively ($`\alpha,\beta`$ in some order). Write p in polar coordinates $`(\rho,\phi)`$ in this wedge. Its coefficients along the two unit vectors are
```math
x=\rho\sin(\theta+\phi)/\sin\theta < a_0,\qquad
y=\rho\sin\phi/\sin\theta < b_0.
```
X is active exactly for $`\phi<\alpha_0`$. In fact the wedge $`0<\phi<\alpha_0`$ cut by $`x<a_0`$ is the open triangle from 0 to the end of the first edge and to distance
```math
a_0\sin\theta/\sin(\theta+\alpha_0)
```
on the other ray of X. That distance is at most $`a_0`$ by $`\beta_0\ge2\theta`$, so the triangle lies in X by convexity. Necessity follows from the sector of X. Symmetrically Y is active exactly for $`\phi>\alpha_0-\theta`$. When both are active, the other P at the vertex has bounding directions $`\alpha_0`$, $`\alpha_0-\theta`$ and side lengths $`a_0,b_0`$, since it borders the other sides of X,Y at this vertex. The coefficients there are
```math
\rho\sin(\phi-\alpha_0+\theta)/\sin\theta,\qquad
\rho\sin(\alpha_0-\phi)/\sin\theta .
```
They are positive and at most x,y respectively because the sine in each numerator is at most $`\sin\theta`$, while $`\theta+\phi`$ and $`\phi`$ lie between $`\theta`$ and $`\pi-\theta`$ by (2). Thus this second pleat covers p.

**An active positive face meets at most two active incident pleats, necessarily on consecutive edges if two.** Each side has its P obtuse at one endpoint, acute at the other. Around the face the obtuse endpoints are consistently the starts in one cyclic traversal, because one acute and one obtuse corner meet at each vertex. The triangle bound just proved puts the part covered by that P inside the triangle of its starting vertex and the two consecutive neighbors of that vertex. For a polygon with at least four sides these triangles have disjoint interiors at nonconsecutive vertices since the chord across the neighbors separates them. For a triangle the fraction $`\sin\theta/\sin(\theta+\pi/3)`$ is at most 1/2 by $`\theta\le\pi/6`$. Membership in the smaller triangle at vertex j then requires the barycentric coordinate at the preceding vertex to be strictly smaller than that at j (the triangle is cut at most halfway along that preceding edge). All three cyclic strict inequalities are impossible.

**If two incident pleats of an active positive face are active, the other positive face at their shared vertex is active too.** Use the preceding paragraph and consider the pleat with obtuse corner there. The other pleat is in the acute sector between $`\alpha_0-\theta`$ and $`\alpha_0`$, so the first calculation applies. This proves the assertion, including for D as the given positive face.

### 6.3. The order

At p form the bipartite incidence graph of active faces with edges for shared creases. A component containing a P has the following form.

* There is a principal P. Each of its two obtuse corners supplies either one positive neighbor or both.
* If a corner supplies both, those two also meet a second pleat at its acute corner. This pleat has just these two active neighbors, one at each of its own obtuse corners. No other faces occur in the component.

Here is the full argument. If two positives occur at one obtuse corner, the other pleat there is present by §6.2. If it had an extra positive neighbor at one of its obtuse corners, the positive it shares with the first pleat at that end would meet a third pleat by the first fact of §6.2, contradicting the second. Moreover a pleat having both positives at an obtuse corner cannot itself be the acute pleat of any such pair, by this same conclusion. Every common active positive neighbor of two pleats forces just such a double occurrence for one of them by the third fact. Hence if the component contains multiple pleats one can start with a pleat having a double occurrence. Each connection from it leads only to a secondary pleat, whose two positive neighbors already have their maximum two incidences. If there is a single pleat it has just one positive neighbor for each obtuse corner. An isolated component without a pleat consists of one positive face.

In particular each component contributes +1 to (3), since the principal pleat starts with two positive neighbors and each doubling adds one positive and one negative. So there is exactly one component, with at most seven layers.

Place the principal P between its two groups of neighbors, using its prescribed signs. For a doubled group place the secondary pleat between the group's two positives according to its own signs. This is possible because the latter pleat is acute between these positives. An isolated positive stands alone.

To check turns, take a generic point on a segment of the arrangement and limits from either side. Every disappearing pleat turns with an incident positive face. If it is principal, the turning face is alone in its group because along the interior of an edge the angle from the corresponding obtuse corner tends to 0 or $`\pi-\theta`$, strictly outside the double interval. If it is secondary, it is already next to both its neighbors. Thus every turning pair is consecutive and several such pairs on one side are disjoint. Deleting a secondary together with one of its neighbors reduces a double group to a singleton. Deleting the principal and a singleton leaves the other group, a singleton or the triple ordered by its own pleat. For several deletions do the secondary ones first. These are precisely the rules on the remaining incidence graph. They therefore give identical orders on the through layers from both sides, even where segments coincide. This verifies the conditions of §3. The argument used no periodicity of the signs.

Any finite cut inherits the orders and comparisons. In particular take an m by n block of square D faces, the incident parallelograms and all adjacent Q faces, with the outer edges left free, giving a stepped boundary. Each included P has an interior endpoint twist forcing its two side signs and its bevel there, and any other bevel sign is forced by the same pleat. All locally valid words therefore extend by arbitrary signs on the remaining pleats. The count is again $`2^{2mn+m+n}`$. The same extension argument applies to ordinary truncations of this periodic pattern retaining the twists and cutting off the exterior pleats across their width. More generally the restriction assertion concerns sign choices inherited from whole pleats. An arbitrary cut splitting a pleat into independent pieces need not have that property.

### 6.4. Sharpness in angle

For squares the single example of §5 gives the threshold for unrestricted lengths (equivalently take long enough parallelograms to retain its central neighborhood). For the triangle/hexagon pair choose a positive triangle of side 1 and make the hexagons of side 4. Use $`\pi/6<\theta<\pi/3`$. At the triangle center all three adjacent parallelograms overlap. Indeed measured from an obtuse starting corner on the triangle, $`\phi=\pi/6`$, $`\rho=1/\sqrt{3}`$. Then $`x=\rho\sin(\theta+\pi/6)/\sin\theta<1`$ by $`\theta>\pi/6`$, and $`y=\rho\sin(\pi/6)/\sin\theta<4`$. The other positive face at that vertex, a hexagon, contains the point as well because its sector contains $`\phi`$ strictly since $`\pi/3-\theta<\phi<\pi/3`$, and even the triangle on its two length-4 edges contains that sector up to radius $`4\cos(\pi/3)=2`$. Thus at this one point the three hexagons and three pleats occur. Each pleat puts the two hexagons at its ends on opposite sides. Choose their directions cyclically, forcing a strict cycle on the three hexagons. These choices are locally admissible by §6.1. A finite patch containing the indicated faces and vertices suffices. This proves sharpness for both designations of the regular faces.

## 7. An exact count in the first failing family

The preceding theorems and the exponential bound are paper results. The sufficiency part of the next proposition uses the small, separately checked certificate [strip.txt](checks/strip.txt).

**Proposition 5.** Use the two-twist sheet in §5 with arbitrary pitch $`d=2+s`$, $`0<s<1`$, and all margins 2, still $`k=1`$. Exactly 32 of the 128 local assignments fold. Write H for the connecting pleat, U,V for the left and right upward pleats, and J,K for the left and right downward pleats. Identify each with its sign from §2 when comparing signs. The complete rule is

* U and V have opposite signs.
* At the end where the upward sign equals H, the downward sign must differ from H.

The two exterior horizontal signs are unrestricted.

**Necessity.** The first rule is §5. For a violation of the second, reflect left to right if necessary and reverse the stack if necessary so H,U,J are positive and V is negative. Write A,B for the lower and upper rectangles between the centers and D,E for the left and right central squares, respectively. In the following comparisons the letters mean layers. At $`(s/2,\delta)`$ for sufficiently small positive $`\delta`$ the forced comparisons are
```math
V<B<U<D.
```
Indeed B runs between $`x=0`$ and $`x=s`$, U extends right from 0 and V left from s, and D is the unit diamond at the origin. At $`(s/2,-\delta)`$ one has $`A<H<E`$. At $`(-\delta,-\delta)`$ one has all of J,A,E,V, since J is the half-turn of U about 0, E is the diamond at (s,0), and V has lower edge $`y=s-1-x`$ there. Take $`2\delta<\min(s,1-s)`$. The A,E comparison persists by convexity, giving
```math
J<A<E<V.
```
But V passes through the interior of the J,D crease $`y=1+x`$ for x just below 0. Both $`J<V`$ and $`V<D`$ persist to that turn. This is a taco-tortilla violation. The independent choices of H, which end matches it, the other downward sign, and both exterior horizontal signs leave 32 candidates.

**Sufficiency by certificate.** The file contains one row for each candidate, in sign order west exterior, H, east exterior, J,U,K,V. Each row gives 85 pair comparisons. The standalone [stripcheck.py](checks/stripcheck.py) uses no search code. Its function `polygons` lists the folded polygons and turns by the §2 maps. For example A is $`[-1,s+1]\times[-1,0]`$, B is $`[0,s]\times[-1,1]`$, and U has vertices $`(0,-1),(1,0),(1,1),(0,1)`$. The encoding takes the lexicographically sorted list of overlapping pairs of face labels from this function, with smaller label first. Bit 1 puts the smaller label below the larger. The checker confirms coverage of the candidate set, all prescribed turns, total order on each region and both noncrossing conditions. A single comparison per overlapping pair enforces through consistency.

Here is why one rational sample suffices. Every supporting line is of one of the forms
```math
x\in\{-1,0,1,s-1,s,s+1\},\quad y\in\{-1,0,1\},
\quad x\pm y\in\{-1,1,s-1,s+1\}.
```
Within $`0<s<1`$ no parallel lines change their coincidence or order. Triple concurrences of distinct directions with both a horizontal and a vertical require equality of integers plus 0 or 1 times s, hence are permanent or absent. With both oblique directions, twice the prescribed x or y equals the sum or difference of two oblique constants. The constant term after subtraction is even and the coefficient of s has absolute value at most 2. Again no isolated event occurs. These are all possibilities. Along each line the order of intersection points, including all polygon vertices, is therefore unchanged. So all sided incidences, creases, overlaps and crossing tests persist throughout this interval.

The checker also computes events from the polygons and chooses $`s=1/2`$. For a rational sample with denominator N it uses a square grid of pitch 1/(2N), each small square split by both diagonals into four triangles. Every segment runs on that subdivision. Exact centroid tests give coverage. On every subedge, faces on both sides continue and all same-side turning pairs are checked. The tournament of comparisons on each triangle has distinct win counts 0 through its size minus one, which implies a total order by removing the vertex beating all others and inducting. This is an exhaustive verification of sufficiency. For reproduction see [verification.md](verification.md).

As a consequence, for $`k=1`$ in the exponential estimate of §5, if vertical spacings are at least 4 and top and bottom margins at least 2, the bound improves to $`4^{-q\lceil m/2\rceil}`$. Indeed the necessary comparisons above only use the two twists, their intervening faces and the upward and downward pleats to margin 2. Other paper cannot erase the contradiction. These five bits are disjoint across the chosen pairs and rows.
