# Four crossing changes for L11a496

**Theorem.** Let \(L\) be the three-component link L11a496. Then
\[
                       c_4(L)=u(L)=4 .
\]
Here \(u\) minimizes crossing changes to the unlink over **all** diagrams.
In \(c_4\), also written \(c^*\), one minimizes the total number of transverse
double points of a smooth proper normal immersion of three disks in the
4-ball with boundary \(L\). Points on a single disk and intersections
between disks both count. There is no change in either minimum on
reorienting components, since the disks can be oriented individually and
the unlink has no orientation restriction.

The exact table entry being sharpened is
[LinkInfo, L11a496{0,0}](https://knotinfo.org/linkinfo/results.php?searchmode=singleknot&desktopmode=0&mobilemode=0&submittype=singleknot&singleknot=L11a496%7B0%2C0%7D),
“unlinking_number: [3,4]”. In the
[Dai–Hayman–Juhász–Morellato data](https://github.com/andras-juhasz/slice-genus-unknotting-rl/releases/tag/v1.0-preprint)
for [§5.2](https://arxiv.org/pdf/2610.10206v1#page=32) this is the
“Unknotting Number” interval “[3;4]”. We prove the missing exclusion of
three even for immersed disks, and give a short explicit upper witness.

## 1. The diagram and the sign

Use [LinkInfo's PD convention](https://knotinfo.org/linkinfo/descriptions/pd_notation_vector.html).
Number the rows in its `pd_notation_vector` starting at one.
A row \((a,b,c,d)\) runs counterclockwise starting with the incoming
under-edge. Thus \(a\to c\) is under. The overpass goes from \(d\)
to \(b\) at a positive crossing, from \(b\) to \(d\) at a negative one.
To see this, put \(a,b,c,d\) at NE, NW, SW, SE. In the first case a
quarter turn clockwise puts the two incoming ends at the bottom with
the overstrand going from lower left to upper right.

| Row | \(a,b,c,d\) | Sign | White regions |
|---:|:---|:---:|:---:|
| 1 | 6,1,7,2 | − | XZ |
| 2 | 12,4,13,3 | + | TX |
| 3 | 14,8,15,7 | + | TZ |
| 4 | 16,10,17,9 | + | TZ |
| 5 | 8,16,9,15 | + | TZ |
| 6 | 22,17,19,18 | − | ZY |
| 7 | 20,12,21,11 | + | TY |
| 8 | 10,20,11,19 | + | TY |
| 9 | 18,21,5,22 | − | YZ |
| 10 | 2,5,3,6 | − | ZX |
| 11 | 4,14,1,13 | + | TX |

The successor on each component increases by one cyclically on the
intervals \(A=[1,4], B=[5,18], C=[19,22]\). The indicated strand
transitions give exactly these successors. The projection is connected
since \(B\) crosses each of \(A,C\). Each edge occurs once in an under
slot and once in an over slot, proving alternation.

Choose white sectors from \(a\) to \(b\) and \(c\) to \(d\) counterclockwise.
In the placement above these are the top and bottom sectors, with the
NW–SE strand over. This is the **right panel** of
[McCoy–Park, Figure 1, p. 3](https://arxiv.org/pdf/2603.10732v2#page=3),
with their incidence \(-1\) and **positive** Goeritz lattice.
The following cycles can be read directly by following
\(a\mapsto b,\ c\mapsto d\) for white and \(b\mapsto c,\ d\mapsto a\)
for black. Each step rounds one corner. Alternation ensures that the
next step uses the other end of the edge.

~~~text
X   (6 1 13 3)
Y   (19 18 21 11)
Z   (7 2 5 22 17 9 15)
T   (12 4 14 8 16 10 20)

black
(1 7 14)  (2 6)  (4 13)  (3 12 21 5)  (8 15)
(10 17 19)  (9 16)  (18 22)  (11 20)
~~~

In particular \(11-22+13=2\), as required on the sphere. At every
crossing each pair of opposite sectors belongs to distinct faces.
Thus the diagram is reduced, since a nugatory crossing would give a
path in one complementary region between opposite sectors.

Take the white graph Laplacian, deleting \(T\). Each row of the table
adds the outer product of the difference of the endpoint unit vectors,
with the \(T\) vector set to zero. In order \(X,Y,Z\) this gives
\[
       G=\begin{pmatrix}4&0&-2\\0&4&-2\\-2&-2&7\end{pmatrix}.
\]
Its leading minors are \(4,16,80\), so it is positive definite.
For the signature use the Gordon–Litherland formula as stated in
[Bulai, §2.2, formula (*) and Figures 4–5](https://arxiv.org/pdf/1701.01386v1#page=4).
The same coloring, rotated a quarter turn, has Bulai's incidence \(+1\)
at every crossing. Type II means that the incoming ends flank a shaded
sector, here \(a,d\). Hence precisely rows \(2,3,4,5,7,8,11\) contribute,
and in the convention of Nagel–Owens
\[
                           \sigma=3-7=-4 .
\]

For a connected diagram the reduced Goeritz matrix presents the first
integral homology of the double branched cover, and the rational first
Betti number of this cover is the link nullity
([Nagel–Owens, pp. 3 and 7](https://arxiv.org/pdf/1503.03092v2#page=7)).
Thus \(\det L=80\) and \(\eta=0\). This also proves nonsplitting.
Indeed a splitting sphere would lift to two spheres, and each side
would have connected preimage since it contains branch locus.
In Mayer–Vietoris the difference of the two sphere generators in
degree zero would then give a nonzero kernel, forcing positive first
Betti number over the rationals.

## 2. Excluding three by the lattice obstruction

Suppose there are at most three double points. With \(p,n\) their
positive and negative counts and \(k=3\), the signed inequality
[Nagel–Owens, Lemma 2.2](https://arxiv.org/pdf/1503.03092v2#page=4) gives
\[
                      p\ \ge\ (-\sigma-\eta+k-1)/2=3.
\]
Consequently \(p=3,n=0\), and \(c_4=3\). In particular equality holds
with \(p=(-\sigma+k-1)/2\).
By [Nagel–Owens, Corollary 3](https://arxiv.org/pdf/1503.03092v2#page=2)
there is an isometric integral embedding of the above lattice into
\(\mathbb Z^{3+2n-\sigma}=\mathbb Z^7\), with three mutually orthogonal
square-two vectors spanning a primitive sublattice of its orthogonal
complement.

Each such vector uses two distinct coordinates with coefficients
\(\pm1\). Sharing only one coordinate prevents orthogonality. If two
use the same pair, change signs to write them as \(e_i+e_j,e_i-e_j\).
Then \(e_i\) belongs to the orthogonal complement, since their sum
is \(2e_i\). It cannot belong to the span over \(\mathbb Z\) of the
three roots since every vector in that span has even square. This
contradicts primitivity **in the complement**. Thus the three pairs are
disjoint. Reordering and signing the ambient coordinates makes the
three roots \(e_i-e_{i+3}\), \(1\le i\le3\).
One can also obtain the same coordinate conclusion directly from
[McCoy–Park, Theorem 6(ii)](https://arxiv.org/pdf/2603.10732v2#page=3)
with \(p=3\) and ambient rank \(3-\sigma=7\). Its hypotheses use
ordinary reduced alternating diagrams and \(\sigma\le0\). No special
alternation assumption is needed there.

Every image vector now has the form \((a,b,c,a,b,c,d)\). Equivalently
we work on \(\mathbb Z^4\) with product
\[
 B(v,w)=2(v_1w_1+v_2w_2+v_3w_3)+v_4w_4.
\]
Write \(x,y,z\) for the three images in this notation.
The square of \(z\) is seven. Its last entry is odd and hence \(\pm1\),
and the first three squares sum to three, so each is one.
If \(B(x,x)=4\), then the last entry is even. If zero, exactly two
of the first three entries have absolute value one and the other
vanishes. Thus \(B(x,z)\) is twice the sum of two signs, a multiple
of four, contradicting \(-2\). Therefore \(x=(0,0,0,\pm2)\).
The identical argument applies to \(y\), contradicting \(B(x,y)=0\).
This proves \(c_4\ge4\).

For a direct count there are \(3\cdot4+2=14\) vectors of square four
and \(2^4=16\) of square seven in these coordinates. Each choice of
\(z\) allows exactly one \(x\), with last entry \(-2z_4\). This explains
the certificate counts \(14,16,16,0\) for the two sets, admissible
ordered pairs \((x,z)\), and admissible ordered triples \((x,y,z)\).
The proof does not require trusting an exhaustive search.

## 3. A second obstruction using triple linking

This argument shares the signature and signed inequality with §2.
It avoids the lattice embedding theorem.

The signed crossing indices between \(A,B\) are \(-1,2,-10,11\),
between \(B,C\) they are \(-6,7,8,-9\), and \(A,C\) never cross.
Counting the signs gives zero for every pair, so the three pairwise
linking numbers are zero. If all double points are positive, as forced
above for at most three, the disks are pairwise disjoint. Indeed the
algebraic intersection of two properly immersed oriented disks with
disjoint boundaries equals the linking number of the boundaries.
This follows by replacing one disk by a bounding surface pushed in from
the boundary collar. The difference is a closed interior 2-cycle
(after matching collars), hence bounds in the open ball, and has zero
intersection with the other proper disk. The collar intersection is the
usual boundary linking calculation. Thus there can be no positive
intersections between different disks.

We compute \(\lvert\bar\mu_{ACB}\rvert=1\).
Use the order \(A,C,B\) for the indices \(1,2,3\).
After deleting \(B\), the diagram of \(A,C\) has no crossings at all.
In the complement of this unlink, let \(a,c\) be its free meridians.
With a basepoint above the diagram, the word of \(B\) is obtained by
recording passages **under** the two remaining circles. To see this,
join successive points of \(B\) to the basepoint by vertical paths
followed by paths above the whole picture. These paths vary continuously
away from underpasses. At an underpass their change contributes a
meridian of the overarc or its inverse according to the crossing sign.
This is the Wirtinger reading of the loop. There is just one overarc
generator per remaining circle and no relations. The sign can also be
fixed by the positive linking convention for a meridian.

Starting at edge 5, the mixed underpasses occur at incoming edges
\(6,10,12,18\), in rows \(1,8,2,9\), respectively. The word is
\(a^{-1}c a c^{-1}\), up to basing. The nonrepeating Magnus expansion
uses \(a\mapsto1+X,\ c\mapsto1+Y\), killing every monomial containing
a repeated variable. Thus
\[
 (1-X)(1+Y)(1+X)(1-Y)=1-XY+YX .
\]
The linear terms vanish, so conjugation leaves these quadratic terms
unchanged. The pairwise linking numbers vanish and give zero
indeterminacy. By the formula in
[Krushkal, *Link groups of 4-manifolds*, `3.1–3.2, p. 9](https://arxiv.org/pdf/math/0510507#page=9),
the absolute \(XY\) coefficient gives the claimed absolute triple invariant.
By Lemma 3.3(ii),(iv) there, pairwise disjoint immersed disks force all
nonrepeating Milnor invariants to vanish. This again excludes three.

## 4. A four-change movie

**Switch rows 1, 2, 3, 4**, leaving the cyclic orders of half-edges
unchanged. The following is a disk-by-disk certificate on the projection
sphere. Label a visit to a crossing by its original incoming edge \(i\).
Its incoming half-edge is \(+i\), its outgoing half-edge \(-i\).
Labels persist even as edges are spliced. A component is now a cyclic
list of visits, initially the intervals in §1. Consecutive visits
\(i,j\) give an edge between \(-i\) and \(+j\).

At a positive original crossing the counterclockwise cycle is
\((a,-d,-a,d)\), and at a negative one it is \((a,b,-a,-b)\).
In the table each ordered pair is a traversal of one edge, in either
direction. From the second dart turn one place counterclockwise at
that vertex to obtain the first dart of the next pair, wrapping at
the end of the row. Height counts give the number of over-ends
on each side **after** the switches.

| Move | Crossings | Boundary traversals | Height counts |
|:---|:---|:---|:---|
| II | 1,10 | \((2,-1),(6,-5)\) | 0,2 |
| II | 2,11 | \((4,-3),(-12,13)\) | 0,2 |
| II | 3,5 | \((8,-7),(-14,15)\) | 0,2 |
| III | 4,8,7 | \((-9,10),(-19,20),(-11,16)\) | 0,1,2 |
| I | 4 | \((-9,16)\) | 1 |
| II | 7,6 | \((-11,17),(-22,20)\) | 2,0 |
| II | 9,8 | \((-18,10),(-19,21)\) | 0,2 |

For I or II erase the visits at the removed crossings. Whenever a
component runs out of visits, set its crossing-free circle aside.
Such a circle is a split unknot even if its projection surrounds
other components. It can be moved perpendicular to the plane beyond
the entire diagram and capped there, since its projection is disjoint
from the others. For III swap the two visits on each side in the cyclic
lists. This is precisely passing the high strand across the crossing
of the other two. Each of the three strands encounters the other two
in reversed order, retaining the vertex rotations and overpasses.
For example, just before and after III the live lists are

~~~text
before   B (9 10 11 16 17 18)      C (19 20 21 22)
after    B (10 9 16 11 17 18)      C (20 19 21 22)
~~~

These tests suffice geometrically. Each indicated boundary is a
simple closed curve of edges through distinct vertices (including
the one-edge curl). The consistent consecutive turns leave the same
side locally empty at every vertex. The active projection is connected
before each move, since every other active component meets \(B\).
Any portion in that side would therefore have to attach at the
boundary, which the empty corners exclude. Hence the side bounds an
empty disk. The two bigon strands are uniformly below and above,
respectively, and the triangle has a bottom, middle and top. These are
exactly the required height conditions.

All visits disappear and there are three circles. Thus \(u\le4\).
Tracing an unlinking sequence in a collar and capping the final unlink
by disjoint disks gives one transverse double point per change, so
\(c_4\le u\). Combined with either obstruction this gives the theorem. \(\square\)
