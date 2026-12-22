# Connected surfaces for oriented links

## Statements and conventions

Write \(g_t,g_s\) for the least genus of a connected oriented properly embedded surface in the four-ball with the specified oriented boundary, locally flat or smooth respectively. Impose the additional condition of infinite cyclic complement group on the locally flat surface to define \(g_{\mathbb Z}\). This is the connected or weak genus convention of [Dai–Hayman–Juhász–Morellato](https://arxiv.org/pdf/2610.10206), in their discussion of weak slice genus, as distinct from strong genus and maximization of slice Euler characteristic with disconnected competitors. LinkInfo's [description](https://knotinfo.org/linkinfo/descriptions/topological_four_genus.html) itself uses shorthand and does not explicitly spell out connectedness. Our conclusions have the stated connected meaning throughout.

**Finite theorem.** For every row of the accompanying results table, the value in the cyclic column is both \(g_{\mathbb Z}\) and \(g_{\rm alg}\). Every integer in the topological result column is \(g_t\). For the two intervals we establish just the displayed bounds on \(g_t\). Every integer in the smooth result column is \(g_s\), and the remaining twelve smooth intervals are bounds. The 75 rows marked as separations have \(g_s=g_t+1\). The inputs are the labeled oriented PD codes. Previously published smooth results are credited separately.

**Realization theorem.** For every \(r\ge2\), and all integers \(0\le a\le b,\ a\le c\), there are infinitely many pairwise distinct nonsplit oriented \(r\)-component links with
\[
 (g_t,g_{\mathbb Z},g_{\rm alg},g_s)=(a,b,b,c).
\]
In fact one may specify any tree on the components and any positive multiples of three as absolute linking numbers on its edges, with zero linking numbers off the tree. Infinitude holds even for fixed such weights. The construction is in the last section.

### Exact input from Feller and Lewark

In [*On classical upper bounds for slice genera*, arXiv:1611.02679v3](https://arxiv.org/pdf/1611.02679v3#page=1), p. 1, the entire statement is

> Theorem 1. For all links \(L\), \(g_{\mathbb Z}(L)\le g_{\rm alg}(L)\).

The definition immediately above it specifies oriented, connected, properly embedded, locally flat, with oriented boundary and infinite cyclic complement group. See also Definition 19 and the proof on pp. 15–16. The later knot-only discussion in parts of the introduction does not restrict this theorem. In §2 their Seifert surfaces are connected. For such a surface of genus \(g\) with \(r\) boundary circles, write \(n=2g+r-1\), and let \(V\) be its Seifert matrix. Our certificates use basis vectors as **rows** of an integral matrix \(B\) of height \(2k\). Put \(A=BVB^T\). If
\[
                  \det(tA-A^T)=t^k,                                      \tag{1}
\]
then \(A-A^T\) is unimodular by evaluation at 1. This gives independence and a retraction onto the row span, by pairing against the rows with the skew form and applying its restricted inverse. Thus one can complete these rows to an integral basis. The block definition on p. 1, equivalently §2 Definition 5 and (2), gives
\[
       g_t\le g_{\mathbb Z}\le g_{\rm alg}\le g-k.                       \tag{2}
\]
Changing the push-off convention by transposing or changing overall sign preserves (1). The empty block has determinant one. In the full-rank case \(k=g\) and \(r=2\), the result has genus zero with two boundary circles, hence is an annulus. In the geometric proof a disk for a knot of Alexander polynomial one receives exactly one band in this case.

## From the labeled diagram to the form

Here is a derivation of the matrix algorithm, so the topology does not depend on trusting the source of the workbook matrices.

1. Use [LinkInfo PD order](https://knotinfo.org/linkinfo/descriptions/pd_notation_vector.html), counterclockwise starting at the incoming underpass. The labels increase along each component and wrap in its own consecutive interval. For \((a,b,c,d)\) the underpass is \(a\to c\). Write \(x\to y\) for the overpass, and put \(s=+1\) for \(d\to b\), \(-1\) for \(b\to d\). This is the sign of the ordered pair (over tangent, under tangent) in the projection plane. The search finds label intervals by following opposite ports. The verifier uses the independent release crossing signs, checks every successor, the label intervals, the entire signed linking matrix by half crossing sums, the component count, orientation suffix and the Euler test for the rotation system. It also checks the zero-based release PD against the workbook. In particular even a linking number of zero does not leave a component reversal to guess.
2. Smooth \(a\to y, x\to c\). Record a positive port \(+j\) at \(a\), a negative port \(-j\) at \(x\), with \(j\) the crossing number in input order starting at one. The ports run in oriented boundary order on each Seifert disk. Direct the band core from the positive to the negative port. The side on which it attaches is left for \(s\operatorname{sign}(\text{port})=+1\), right otherwise. Indeed with the underpass running east and the positive crossing overpass south, the incoming underpass turns south and the band is on its left. Reversing the overpass interchanges the sides.
3. The surface retracts to the disk and band graph. Its incidence matrix has columns with entries \(+1,-1\) at the two ports. Deleting one row and eliminating columns in input order gives a pivot tree (full row rank is checked). Each free edge with coefficient one, the other free edges zero, determines its unique integral fundamental cycle. This follows also by solving on the tree from its leaves. These cycles in free-edge order form our basis. The search used forest paths, the checker uses integral row operations. Each cycle visits each disk at most once.
4. For two basis circulations \(u,v\), draw oriented chords from incoming to outgoing port in the disks. At each disk traversed by both, count the incoming end of \(v\) with weight \(+1\), its outgoing end with weight \(-1\), when strictly between the start and finish of the \(u\) chord in positive boundary order. Give endpoints at ties half weight. Sum to get \(I\). This is oriented intersection. For distinct endpoints the formula is the signed interleaving test in an oriented disk. For shared bands push the second curve within the surface to either side, parallel in every band, and average the two intersection counts. Both perturbations give the same algebraic intersection, and a shared endpoint moves to opposite sides in the two counts. With \(V(u,v)=\operatorname{lk}(u^+,v)\), \(V(u,v)-V(v,u)=I\), by moving the first push-off across the surface. In coordinates with positive normal up, the swept strip is oriented by (up, first tangent).
5. If the cycles use the same complementary region of the smoothed circles, set
\[
 V(u,v)=\frac{I-\sum_j s_j u_jv_j}{2}.
\]
If they use different regions with a common disk, set \(V(u,v)=0\) for \(u\) on its left side, \(V(u,v)=I\) for \(u\) on its right side. With no common disk the value is zero.

Here are details justifying the last rule, including nesting. Keep a short trace joining the smoothed arcs at every crossing. The regions of the circles on the projection sphere have a tree as dual, one edge for each separating circle. Each trace lies in one region. A simple cycle stays in one region, since switching regions at a disk would require returning across the same dual edge, repeating that disk. Two regions share at most one disk. These facts also follow by cutting along the circles in succession.

In the usual Seifert construction put enclosing disks below enclosed disks, with collars up to the diagram and half-twisted bands along the traces. For the subsurface belonging to just one region one can flatten the incident disks to the complementary caps of that region on the sphere. To see this, discard unused disks and bands. Each immediate inner disk caps its own hole. If there is an enclosing circle, its disk lies below the whole remaining picture. Slide this lower cap through the empty lower ball to the outside cap, keeping the rim fixed. Equivalently, the two caps bound a ball on the side away from the remaining surface. Thus there are only flat caps and half twists. The symmetric Seifert form in this presentation is the sum of the signed band contributions \(-s_j u_jv_j\). To see this, resolve any integral flow in the region into disjoint oriented strands by pairing incoming and outgoing ends without crossings on each disk (pair adjacent opposite signs successively). Compute the linking of the union with its positive push-off. Tilt the push direction slightly toward the intrinsic transverse tangent to make parallel projections on the disks disjoint. On a band use a straight axis and a cross section rotating by a half turn. Each ordered pair of codirected traversals, one original and one displaced, has one projected crossing, with sign opposite to that of the boundary since the boundary runs oppositely. This includes the self pair. Indeed one can take the displacement in the rotating cross section, with small nonzero width component and positive normal component in surface coordinates. The difference of the two points in that section has nonzero projected width at the ends and rotates through exactly a half turn, so projected width vanishes once. Reversing a traversal reverses its factor in the crossing sign. The outward normal component can be made arbitrarily small compared with the strand spacing, and the tilt matched across the disk collars. Hence twice the linking is \(-\sum s_j u_j^2\). Polarization gives the displayed symmetric formula.

At a shared disk the inside and outside pieces are separated by a sphere containing that disk, obtained by extending its rim up around the enclosed picture and capping above it. Near the rim one rounds the collars so the two sets of bands leave into the two different balls. For a counterclockwise disk the inside is on the positive side, for a clockwise disk on the negative side. Thus the left region is always on the positive side. The positive push-off of its cycle is separated from the cycle of the right region, giving the asserted zero linking. Skew symmetry of the difference supplies the other entry. An intermediate separating sphere works for nonadjacent regions. This proves the rule. In particular treating every pair of cycles as if all disks were unnested would omit an off-diagonal contribution.

### Independent integral comparisons and the nine

For each row the verifier reconstructs this matrix entry by entry. Additionally it compares the normalized polynomials of the PD and workbook matrices by clearing powers of \(t\) and interpolating. A stronger check in the congruence certificates reduces both forms by unimodular congruences and elementary Seifert reductions or their inverses. In a reduction there is a vector whose row is zero and whose column pairs only with its partner by one, or vice versa. Remove both. This is the elementary enlargement relation in reverse (one may add multiples of the zero-sided vector to the other basis elements to equalize their pairings with the partner). The two remaining forms are integrally congruent up to possible transpose. This is a comparison of forms up to S-equivalence with allowance for the push-off convention. We make no identification of individual workbook basis curves. The PD proof works by itself.

The following are small descriptions of the row spans in the PD basis. Use the kernel of the indicated covector, with numbers denoting signed **one-based indices** and all other entries zero. They are obtainable as signed maximal minors of the certificate matrices up to simultaneous negation. The verifier evaluates (1) at every integer from \(-k\) through \(k\), enough since the degree is at most \(2k\).

| Oriented row | \(g=k\) | Covector |
|---|---:|---|
| L10n14{1} | 3 | 1, −2 |
| L11n15{0} | 2 | 2, −3 |
| L11n15{1} | 2 | 4, −5 |
| L11n30{0} | 2 | 3, −4, 5 |
| L11n30{1} | 2 | 1, −3 |
| L11n39{0} | 3 | 3, −6 |
| L11n112{0} | 3 | 1, −7 |
| L11n113{1} | 3 | 3, −7 |
| L11n139{1} | 2 | 4, −5 |

The nine kernels written in the workbook's own coordinates also pass (1). For an additional comparison, the supplementary checker tests a second set of kernels on newly generated Spherogram forms, and the four minor obstructions in the same convention. It uses the negative of Spherogram’s matrix and verifies an integral comparison chain to the PD form for each of these thirteen inputs. For the wider search a useful recursive criterion is to take a primitive isotropic \(x\) admitting a \(y\) with \((V(x,y),V(y,x))=(1,0)\) or \((0,1)\). Use the restriction on \(\ker V(x,-)\cap\ker V(-,x)\) modulo \(x\), where the pairing descends. Any Alexander-trivial block there lifts and gains two ranks by adjoining \(x,y\). Expanding the determinant along the first row and column multiplies it by \(t\). The condition on \(y\) is a two-column integer lattice membership test. Conversely any nonempty Alexander-trivial block has a primitive left null vector by (1) at zero. Unimodularity of its skew form supplies the partner, and splitting off this pair within the block gives the recursion. Thus this is a criterion with unrestricted vector choices. The actual bounded search only proposes witnesses.

## Obstructions

Write \(H=V+V^T\), \(s=\operatorname{sign}H\), \(z=\operatorname{null}_{\mathbb Q}H\), \(D=|\det H|\). We give the arguments also for singular forms, since ignoring nullity loses rows.

### Branched covers and rank

Suppose a surface \(F\) of genus \(h\) as in the definition of \(g_t\) exists. Let \(W\) be the double cover of the ball branched along it, with boundary \(Y\), and let \(X\) be the analogous cover for the pushed-in Seifert surface. The cover off the surface is defined by total meridian parity and extends over a normal disk bundle. These bundles exist in the locally flat category. In our setting the oriented normal bundle is trivial since the surface has boundary. The covers coincide on the boundary by the meridian prescription.

We detail a point about the transfer proof in [Lee, Lemma 3.3](https://arxiv.org/pdf/2610.40183). Its statement is for knots. The boundary here need not be a mod-two homology sphere. Work over \(\mathbb F_2\). For the exterior relative to the vertical circle bundle, summing lifts and projecting give a short exact sequence of relative singular chain complexes, with base, cover, base in that order. Indeed simplices have exactly two lifts and the assertion holds simplex by simplex, including on the subspace. By collars, excision and retraction, the resulting homology sequence is
\[
 \cdots\to H_i(B^4,F)\to H_i(W,\widetilde F)\xrightarrow{\pi_*}
 H_i(B^4,F)\to H_{i-1}(B^4,F)\to\cdots .
\]
The base relative groups vanish except in degree two, where the dimension is \(b=2h+r-1\). Crucially, projection in degree two is onto, so by naturality of the boundary map and the homeomorphism on the branch set, \(H_2(W,\widetilde F)\to H_1(\widetilde F)\) is onto too. The pair sequence gives \(H_1(W)=H_3(W)=0\) and \(\dim H_2(W)=b\) with these coefficients. Finite generation and Euler characteristic give the same Betti numbers over the rationals. Likewise \(b_2(X)=n\).

By Gordon–Litherland, *On the signature of a link*, Invent. Math. **47** (1978), Theorem 3, the intersection form of \(X\) is the double-normal linking form, here \(H\), using consistent orientation signs throughout. The disk-and-band presentation has one zero-handle and \(n\) two-handles upstairs (equivalently two balls joined along a thickening of the connected surface), so \(H_1(X;\mathbb Z)=0\). Thus \(H\) presents \(H_1(Y;\mathbb Z)\) by duality and the pair sequence. The radical of the rational form on \(W\) has dimension \(b_1(Y)=z\) by the same sequence since \(H_3(W,Y;\mathbb Q)=0\).

Glue \(X\) and \(-W\). The closed cover has signature zero by [Geske–Kjuchukova–Shaneson, Theorem 1](https://arxiv.org/pdf/1901.05858v3). The closed oriented branch surface in the four-sphere has self-intersection zero, and the normal Euler number upstairs is also zero because squaring normal fibers doubles it downstairs. By signature additivity \(W\) has signature \(s\). Consequently
\[
                 |s|+z\le 2h+r-1.                                   \tag{3}
\]
This proves the lower bounds marked **sharp** and **sig** by exact rational inertia.

If \(z=b\), there is a further test. The closed cover has rational second Betti number \(n+b\) by Euler characteristic or Mayer–Vietoris. The form on \(X\) embeds over the rationals in this closed form, since \(H_2(Y)\to H_2(W)\) is injective over the rationals. Choose a nondegenerate complement to its radical inside \(H_2(X)\). Its orthogonal complement in the closed space has dimension \(2b\) and contains the \(b\)-dimensional radical as a totally isotropic subspace. Such a nonsingular form has determinant \((-1)^b\) times a square, by completing an isotropic basis. The closed form is integrally unimodular on free homology. Hence every nonzero principal minor of size \(n-b\) of \(H\) has square absolute value (a rational square that is an integer is an integral square). For **singular**, both orientations of L11n247 have \(z=1\) and such a minor of value \(-17\), excluding an annulus.

If the exterior group is infinite cyclic then \(\pi_1 W=1\). In the unbranched cover of the exterior the meridian square generates, and filling kills it and introduces no generators since the vertical circle bundle surjects on the disk bundle group. The pair sequence now gives an integral presentation of \(H_1(Y)\) by the free intersection matrix \(Q\) of \(W\), of size \(b\). In detail \(H_2(W,Y)\cong H^2(W)\cong\operatorname{Hom}(H_2(W),\mathbb Z)\), so torsion in the domain is immaterial. For any prime \(p\),
\[
               \dim_{\mathbb F_p}\ker(H\bmod p)\le 2h+r-1.               \tag{4}
\]

### Two-component minor tests

Let \(r=2\) and \(p\) be an odd prime dividing \(D\ne0\). Denote by \(m_i\) the principal minor deleting position \(i\). The following condition obstructs a cyclic-complement annulus, and when \(v_p(D)\) is odd it obstructs **any** locally flat annulus. The test is
\[
                   (-1)^g m_i\text{ is a nonsquare unit modulo }p.      \tag{5}
\]
This is a local case of the isotropy bound of Florens and Orevkov cited below. Here is a direct proof. The boundary linking pairing of a four-manifold whose intersection matrix presents boundary homology is represented by minus the inverse, modulo integers, with simultaneous sign reversal harmless. For the more general use here, localize at \(p\), over \(R=\mathbb Z_{(p)}\). With \(Y\) a rational homology sphere and \(T\) the image of torsion in \(H^2(W;R)\to H^2(Y;R)\), one has
\[
             D = |\det Q|\,|T|^2\quad\text{in }p\text{-valuation}.
\]
Indeed the image of \(H^2(W)\) has order \(|T|\) times the order of the cokernel of the free intersection map, by quotienting out torsion. Its annihilator for linking is \(T\). To see the latter, in the coefficient sequence \(R\to\mathbb Q\to\mathbb Q/R\), torsion classes on \(W\) are Bocksteins of degree-one classes with \(\mathbb Q/R\) coefficients. On the boundary these evaluate on \(H_1(Y;R)\) as all characters factoring through \(H_1(W;R)\), since \(\mathbb Q/R\) is injective over \(R\). The kernel of inclusion is the Poincaré dual of the restriction image by the pair sequence. This proves the order assertion by nonsingularity. Moreover the pairing on \(T^\perp/T\) is the discriminant pairing of \(Q\) up to the conventional minus sign. Indeed restriction identifies this quotient with the cokernel on free parts. Lift two classes from the image to absolute cohomology of \(W\), lift the first rationally further to relative cohomology, and evaluate against the second. Modulo \(R\) this is the negative linking pairing. To see the sign, subtract the relative lift from the integral absolute cocycle. The difference is a rational coboundary, whose primitive on the boundary gives the Bockstein preimage modulo \(R\). Apply the coboundary formula for its cup product with the second cocycle on the fundamental chain. The integral term vanishes modulo \(R\), leaving the negative relative evaluation. The relative lift on free parts uses \(Q^{-1}\). Compare Lee, §3.1. No orthogonal splitting in the presence of torsion is required.

For an annulus \(Q\) has size one and signature \(s=\pm1\). At each prime the order comparison holds, so \(Q=[sD/u^2]\) for an integer \(u>0\) with \(v_p(u)=a\) if \(|T|=p^a\). Write \(e=v_p(D)\). If \(m_i\) is a unit then the \(i\)-th generator of the presentation by \(H\) has self-pairing \(-m_i/\det H\) of order \(p^e\) locally. It generates the entire local group. Its \(p^a\)-multiple generates \(T^\perp\) since this cyclic subgroup has index \(p^a\). If \(e>2a\), comparison on \(T^\perp/T\) gives
\[
     p^{2a}m_i/\det H \equiv s u^2 v^2/D \pmod R
\]
for a local unit \(v\). Multiply by \(D/p^{2a}\) and reduce modulo \(p\). Since \(\operatorname{sign}(\det H)=(-1)^g s\), we get \((-1)^g m_i\equiv (u v/p^a)^2\), as claimed. Thus (5) forces \(e=2a\), impossible for odd \(e\) or for a cyclic exterior (where \(T=0\)).

There is also a short independent proof for odd \(e\) that avoids linking pairings altogether. By [Florens–Orevkov, proof of Theorem 5.6](https://arxiv.org/pdf/2405.14076v2#page=21), an annulus gives a totally isotropic rational \(g\)-plane for \(H\) (the kernel has dimension at least \((2g+1)-(g+1)\)). If the minor is a unit, diagonalize by blocks over the local ring into the principal block of determinant \(m_i\) and the scalar \(\det H/m_i\). Divide the last basis vector by \(p^{(e-1)/2}\), a rational change making the scalar have valuation one. Intersect the plane with the new local lattice. The intersection is saturated, hence reduces to dimension \(g\). No primitive isotropic vector can have first block divisible by \(p\), since the last term of its norm would have valuation one and the other terms valuation at least two. Thus the reduction projects to a totally isotropic half-dimensional subspace of the nonsingular principal block. A basis starting with that subspace exhibits the determinant as \((-1)^g\) times a square, a contradiction. This proves the ordinary obstruction without any splitting theorem.

For **minor** the checker requires exponent one. The four requested examples have the following *PD-basis* witnesses.

| Row | \(D\) | \(s\) | \(g\) | \(p\) | \(i\) | \(m_i\) |
|---|---:|---:|---:|---:|---:|---:|
| L9a20{1} | 66 | −1 | 2 | 3 | 1 | −31 |
| L9a30{1} | 30 | 1 | 1 | 3 | 1 | 7 |
| L10a63{1} | 70 | 1 | 3 | 5 | 1 | 32 |
| L11a2{0} | 168 | 1 | 3 | 3 | 2 | −89 |

Thus (2) and (5) give one, also verified smoothly by the movies. The values of \(D(H^{-1})_{ii}\) in the workbook's coordinates are checked separately. For **cyclic** only the cyclic conclusion is used. Indeed the prime has exponent two in each case, and for two of these rows a smooth annulus exists. For L11a192{0} and L11n118{1}, an ordinary annulus, if one exists, would force \(Q=[2]\) and \([-8]\) respectively. Indeed \(D=50,72\), respectively, and (5) forces \(u\) divisible by 5, respectively 3. The mod-two calculation gives no 2-primary torsion in \(H_1(W)\), hence \(u\) is odd, determining it in both cases.

### Three components at a repeated prime

For an additional local criterion, suppose \(r=3\), \(v_p(D)=2\) at an odd prime and \(H\) has rank \(2g\) modulo \(p\). Split off a principal unit block \(U\) of size \(2g\) by a Schur complement over \(R\). The remainder is \(pC\) with \(C\) binary unimodular. Suppose
\[
  (-1)^g\det U\text{ is nonsquare},\qquad
  -\det C=-\det H/(p^2\det U)\text{ is nonsquare}\pmod p .
\]
Then no planar surface exists. By [Florens–Orevkov v2, Theorem 5.6 and its proof](https://arxiv.org/pdf/2405.14076v2#page=21), a planar surface gives a rational subspace of dimension at least \(g\) on which \(V\), hence \(H\), vanishes. Explicitly the kernel from the Seifert surface into a bounding three-manifold is isotropic and has dimension at least \((2g+2)-(g+2)=g\). Take a \(g\)-plane there and intersect it with the integral lattice, obtaining a saturated subgroup which retains its dimension modulo \(p\). It projects injectively to the unit block modulo \(p\). Otherwise a primitive vector with first part divisible by \(p\) would have norm, divided by \(p\), nonzero modulo \(p\) by anisotropy of \(C\). Its image would make \(U\) split, contradicting the first test. For **double**, L11a412{0,0} and L11a412{1,1}, take \(p=3\). The signed determinants are 180 and −180, the unit minors 29 and 55 respectively. Both tests hold.

### The proper-link Arf test

For **arf**, use [Florens–Orevkov, §6.2, Theorem 6.7](https://arxiv.org/pdf/2405.14076v2#page=27), crediting Robertello. Proper means that each component has even linking with the union of the others. LinkInfo's [description](https://knotinfo.org/linkinfo/descriptions/arf_invariant.html) uses the more restrictive wording “all linking numbers even”. Even with an undefined table entry, we can apply the implication
\[
             \sum_{x\in\mathbb F_2^n}(-1)^{x^TVx} < 0
             \quad\Longrightarrow\quad g_t\ge1 .                      \tag{6}
\]
For clarity, here is a proof avoiding any ambiguity over the kernel in the quadratic-form convention. The polar form is the mod-two intersection form, with radical \(R_0\) generated by the boundary classes. The quadratic function on such a generator is the total linking with the other components modulo two, since the entire boundary pairs to zero. A negative sum forces the quadratic function to vanish on the radical by translation. On the symplectic quotient this is precisely Arf one.

More directly, if a connected planar surface existed, glue it to the Seifert surface and use the bounding three-manifold of Florens–Orevkov Lemma 5.7. In the mod-two homology of the closed surface, the kernel \(P\) into the three-manifold is Lagrangian by duality (the annihilator equals the kernel by the pair sequence). The Seifert surface injects on first homology by Mayer–Vietoris since the planar boundary relations are exactly the total boundary relation. Its image is \(R_0^\perp\), by dimension. The quadratic function vanishes on \(P\cap R_0^\perp\) by bounding a chain in the three-manifold and pushing its partner off, as in the proof of their Theorem 5.6, now over \(\mathbb F_2\). The image of this intersection in the quotient is Lagrangian. Indeed if \(u=\dim(P\cap R_0)\), pairing \(P\) against \(R_0\) has rank \(r-1-u\), leaving quotient dimension \(g\) for the image. Summing over cosets of that Lagrangian cancels every coset but the Lagrangian itself, which contributes positively. This proves (6).

### Smooth certificates

A movie starts at the oriented PD diagram. Every saddle is an oriented surgery. A crossing change is realized by the immersed trace with one transverse double point, resolved by an oriented tube (genus cost one). The movie reaches a single knot at some level and ends at a crossing-free unlink, capped by disjoint disks. There are no interior births or deaths before capping, so every piece is incident to that knot level through the trace, and the surface is connected. For \(m\) saddles, \(e\) changes and \(f\) final components, Euler characteristic is \(f-m-2e\), so twice the genus is \(2-r+m+2e-f\).

The lists in the certificates use Regina 7.3.1.1 indices, starting at zero in the current diagram. Operations 0, 1, 2 and 4 take a crossing and mean oriented resolution, Reidemeister I removal, Reidemeister II removal and crossing change. Operation 3 is Reidemeister III at a crossing and side. Operation 5 adds a Reidemeister II pair and specifies the upper and lower arcs by crossing, strand and side. The verifier asks Regina to check legality, and checks the PD read-back on input.

Operation 6 is an oriented band. Its arguments are \(u,s,\text{path},v,k\). An arc is labeled by its initial visit \(2i+j\) with \(j=0\) under and \(1\) over. The band leaves arc \(u\) on side \(s\) (left is positive). Each path triple specifies a crossed arc, the side approached and whether the band passes over (positive) or under. It ends at \(v\) with \(|k|\) half twists of crossing sign \(\operatorname{sign}k\). The checker verifies distinct traversed faces and follows clockwise turns at vertices to enumerate arcs around the same face, keeping that face on the left. Used arcs must be distinct. For these certificates the path has at most one intermediate crossing, and if present it goes to a different face. Thus one can draw an embedded strip by joining the indicated points in the faces, widening slightly and putting all twists at the end.

For the local crossing rule, look along the strip from its start. The outgoing boundary strand is on the left for \(s=1\), right otherwise. On approach to an arc from side \(h\), the traversed arc meets that strand first exactly when \(hs=-1\). The signs of the outgoing and returning crossings are \(ho,-ho\) with \(o=1\) for passage over, by the determinant convention above. At a twist the outgoing strand is over exactly when the required sign is minus its current side sign, and side changes after each twist. The ending side must equal \((-1)^{|k|}s\). This explains the direct splicing of the two oriented traversals in the verifier. The checker rebuilds the link from the new signed visit sequences before continuing. The movies for L10a69{1} and L10a79{0} each use a merge and a split with two final disks, showing that the cyclic restriction in (5) at repeated primes matters.

### Independent smooth lower bounds

Here we verify every claimed strict gap without relying on a database lower bound. We use rational Lee homology in the conventions of [Rasmussen, §§2–4, especially the proof of Proposition 4.1](https://arxiv.org/pdf/math/0402131#page=11). See also [Beliakova–Wehrli, §6 in the preprint](https://arxiv.org/pdf/math/0510382#page=24). These certificates use only a few edges of a cube of resolutions.

Puncture a connected smooth genus-\(u\) bounding surface in a small ball to get a cobordism to the unknot. The Lee map has filtered degree \(1-r-2u\). Of the canonical orientation classes, the prescribed orientation and its global reverse map to nonzero multiples of distinct canonical unknot classes. All other orientations map to zero. Indeed the handle computation in Rasmussen's proof sums over orientations of the surface extending the chosen incoming orientation. A birth allows both choices, a saddle retains precisely the compatible choices and a death evaluates the label. Reidemeister moves transport canonical classes up to nonzero scalars. Connectedness makes an extension unique if it exists. This also proves the vanishing assertion for the incompatible choices. These arguments need only a fixed movie. A single canonical unknot class has filtration \(-1\) and every nonzero unknot class has filtration at most 1. Thus the following are each sufficient for \(g_s\ge G\), putting \(T=2G+r\).

* A representative of the prescribed canonical class in filtration at least \(T-2\).
* A cycle in filtration at least \(T\) representing a combination of the canonical classes with nonzero prescribed coefficient.

Use either the diagram or its mirror, since reflection preserves both genera. The sign in the certificate multiplies all crossing signs. Write \(w\) for this writhe. Label states by bit masks in input order, least significant bit first. The oriented resolution \(M\) has ones at the negative crossings. At any crossing toggling the bit exchanges the two adjacent pairings. At homological degree zero, i.e. masks of weight equal to that of \(M\), a labeling of \(m'\) circles by \(1,X\) with \(j\) labels equal to 1 has quantum degree \(w-m'+2j\). Let \(m\) count the circles of \(M\). The canonical orientation cycle is a product of \(X\pm1\) on these circles and global reversal flips every sign. Consequently its filtration is at least \(w-m\). This suffices in the 54 **direct** certificates.

In the remaining 21, \(w-m=T-4\). At a mask coming from an orientation let \(E\) be half the sum of its canonical cycle and the globally reversed cycle, normalized to have all-\(X\) coefficient one. Only even \(j\) occur. Begin with \(E_M\). Negative indices \(-b-1\) in the certificate add signed copies of \(E_b\), with \(b\ne M\) arising from a reversal of a subset of components. The checker forms all such masks by toggling exactly the mixed crossings between reversed and unreversed components. It verifies the same weight and the same circle count. The prescribed coefficient stays nonzero.

Nonnegative indices \(b+2^N l\), where \(N\) is the crossing count and \(0\le b<2^N\), add signed Lee boundaries from mask \(b\) in homological degree minus one. A triple records index, numerator and denominator. The source is all \(X\) for \(l=0\), otherwise circle \(l\) alone carries 1, ordered from one by least arc label. Every cube edge turning a zero into a one has sign \((-1)^{\#\text{ preceding ones}}\). Here is the entire low-degree computation.

* An all-\(X\) source has \(m-1\) circles. A split gives an all-\(X\) term and one with two units, by \(\Delta X=X\otimes X+1\otimes1\). A merge gives \(m-2\) circles with a unit, since \(X^2=1\).
* A one-unit source has \(m+1\) circles. The verifier requires every adjacent target to have at most \(m\), so each edge merges. It gives all \(X\) when the unit circle participates, and two units otherwise.

Every term except all \(X\) on \(m\) circles therefore has degree at least \(T\). The checker sums the coefficients of the exceptions separately at each target and verifies that they all vanish. This proves the second sufficient condition. Eleven certificates use just the prescribed orientation pair and boundaries. Ten use additional orientations, including the four L11n15 and L11n30 entries. The other orientation classes in the calculation are auxiliary and impose no change on the oriented link being bounded.

### Completion of the finite proof

In each row the upper certificate gives \(h\) in (2). The tests above give \(g_t\ge h\) except for the four **cyclic** rows, where they give \(g_{\mathbb Z}\ge h=1\). Two of the four have smooth annulus movies. This completes the topological conclusions by (2). Each movie gives the reported smooth upper endpoint. In 398 rows this agrees with the proved locally flat genus. In 75 rows the Lee lower bound reaches it. In the remaining twelve rows the only smooth lower bound used is zero. This proves the finite theorem. Table smooth values specify verification targets and are never needed as bounds in the proof.

## Proof of the realization theorem

Here are details of a construction giving independent control of the smooth and cyclic excesses. We use [Ozsváth–Szabó, Theorems 1.2, 1.4 and Corollary 1.3](https://arxiv.org/pdf/math/0301149) for additivity of \(\tau\), its alternating-knot value \(-\sigma/2\), and the smooth genus bound. Choose the mirror convention so the definite alternating knots below have negative signature.

Use the orientable standard pretzel surface of two disks and three bands, in the planar theta arrangement, with odd half-twist counts \(p,q,u\). Oppositely oriented disks extend across all three bands. The surface has one boundary component (the three odd twists interchange the two sides at each of the three connections, giving a single boundary circuit) and genus one. In the cycles comparing consecutive bands, oriented oppositely on the shared band, the symmetric matrix up to overall sign is
\[
                   \begin{pmatrix}p+q&-q\\-q&q+u\end{pmatrix}.
\]
Indeed codirected passes contribute the signed half twists and opposite passes their negatives, as in the flat disk calculation above. For all counts positive the usual pretzel projection is alternating. Within a box one alternates, and at a join the opposite sides of the next box have opposite over/under status at the same end. The displayed form is definite. Denote by \(K_m\) the choice \((1,1,2m-1)\), \(m>0\), and by \(P\) the choice \((3,3,3)\), taking negative signature in each case. Both have \(\tau=1\). Deleting the first band of \(K_m\) gives a planar annulus \(A_m\) with symmetric form \([-2m]\) and absolute linking number \(m\). Its two-band core projects to a simple circle. Restoring the band by an oriented saddle fuses its boundary to \(K_m\).

Use also the surface of type \((3,-3,3)\) for a knot \(J\). Deleting the last band leaves an annulus on an unknotted core of framing zero, so its two boundary circles form the unlink. Reversing the saddle on two disks gives a smooth slice disk for \(J\). Both \(P\) and \(J\) have symmetric forms zero modulo three. Finally let \(D_+\) be the untwisted positive Whitehead double of the trefoil with \(\tau=1\). It has a genus-one surface with Alexander polynomial one (also immediate from the untwisted Whitehead matrix with one zero diagonal and off-diagonals zero and one up to signs), and \(\tau(D_+)=1\) by [Hedden, Theorem 1.4](https://arxiv.org/pdf/math/0606094#page=5). Thus it supplies a full Alexander-trivial rank-two summand.

Root the specified tree. Starting with a disk at the root, add the annuli \(A_m\) by boundary connected sum, one per edge, always attaching one boundary of a new annulus to the parent component and naming the free boundary by the new vertex. Work in separate balls with joining strips away from the fusion bands. This is a planar surface, with absolute linking numbers as claimed because linking adds under the indicated connected sums. The connected graph of nonzero linking numbers prevents splitting. Now tie into a root arc, by further boundary connected sums, \(a\) copies of \(P\), \(b-a\) copies of \(J\), and \(c-a\) copies of \(D_+\). The Seifert forms add orthogonally since bases can be kept on the respective sides of the separating spheres.

* For the locally flat upper bound use the planar surface, the \(a\) ordinary genus-one surfaces, smooth slice disks for the copies of \(J\), and locally flat disks for the Whitehead doubles by (2). Boundary connected sums in the ball add genera. Conversely the total ordinary signature is \(-(r-1)-2a\), since the slice knots have zero signature by (3). Thus (3) forces \(g_t=a\).
* For the smooth upper bound use ordinary Whitehead surfaces instead of disks, giving \(c\). Fuse by all the retained annular bands, for example from leaves toward the root. Locality of the connected sums shows the result is a knot sum of the \(r-1\) knots \(K_m\) and all the tied knots. Its \(\tau\) is \(r-1+c\). Attaching the fusion saddles to any connected smooth bounding surface increases its genus by \(r-1\), so \(g_s=c\).
* In the Seifert surface discard the Whitehead summands by (1) to get \(g_{\rm alg}\le b\). The annular blocks vanish modulo three by hypothesis, as do those for \(P,J\). Thus mod-three nullity is at least \(r-1+2b\). By (4) this forces \(g_{\mathbb Z}\ge b\), giving equality throughout (2) from the cyclic term onwards.

To get infinitely many links at fixed weights, tie arbitrarily many further copies of \(D_+\mathbin{\#}(-D_+)\) into the root, with minus denoting the concordance inverse. This summand is smoothly slice by the usual product disk (take the product of a knotted arc with an interval in a three-ball times an interval). It has \(\tau=0\), signature zero and its entire Seifert block is Alexander-trivial. Thus all the preceding bounds persist. The ordinary Seifert genus of the root component increases strictly by additivity of knot genus under connected sum, since \(\tau(D_+)=1\) implies nontriviality. Equivalently one can use uniqueness of prime decomposition and count knot factors across all components. This distinguishes the links even after forgetting their labels.

This proves the theorem. For instance \(a=b=0\), \(r=2\), \(c=1\) gives infinitely many cyclic-complement annuli with smooth genus one. No primeness assertion is intended.
