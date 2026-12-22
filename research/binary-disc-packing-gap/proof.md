# The hexagonal density between Fernique's first two intervals

This proof, its search and its checker were produced by an AI system.

**Theorem.** For every real $`4532/10000\le r\le4917/10000`$, the supremal upper density of packings by discs of radii in $`\{1,r\}`$ in the Euclidean plane is
```math
d=\pi/\sqrt{12}.
```
Upper density uses the limsup of the covered area fraction in centred squares of increasing side. The same value is attained if both sizes must occur. Every doubly periodic packing using both sizes has strictly smaller density.

This is a computer-assisted proof. The finite inequalities in Sections 3 and 4 are certified by the data and replay algorithm in Section 5. All terminating decimals are exact.

The starting point is the triangle potential method of [Bédaride and Fernique](https://arxiv.org/abs/2002.07168) and [Fernique, §3, Corollary 2 and Fig. 13](https://arxiv.org/pdf/2107.14079), including the capped vertex potentials and signed support distances in the [ancillary program](https://arxiv.org/src/2107.14079v2/anc). The triangulation in Section 1 is that of L. Fejes Tóth and J. Molnár, *Unterdeckung und Überdeckung der Ebene durch Kreise*, Math. Nachr. 18 (1958), 235–243. Its properties are proved again here to cover multiple ties. See also [Zhang and Cui](https://github.com/DelicateNorman/pc-90049/blob/main/proof.md) for asymmetric slopes and caps at a different radius threshold. Here all tight deficits go to small vertices. The key to using small enough slopes in an all-small triangle is that one particular corona can pay for its angle decrease through the lengths of sides in **two other triangles**.

## 1. The geometry needed for summation

It suffices to treat square-periodic packings of arbitrarily large period, say greater than 20. Indeed, retain from a square of side $`L`$ all discs centred at distance at least 1 inside it and repeat with period $`L`$. Only a boundary strip of width 2 can lose coverage. An upper bound on the resulting area fractions thus bounds the original limsup. For the strict periodic assertion use the given period lattice, passing to a multiple with shortest nonzero vector greater than 20. On the flat period torus add small discs until no further one can fit, even with tangency allowed. This terminates by the area bound on the number of discs. Work in the periodic lift and sum modulo periods. In particular every point has distance less than $`r`$ to some disc, counting inside distances as negative.

Here are details of the dual construction to include degeneracies. With centres $`x_i`$ and radii $`p_i`$, use cells of minimum
$`f_i(o)=|o-x_i|-p_i`$. Each cell contains its open disc and is contained in the ball of radius $`p_i+r`$ about its centre. On a ray $`x_i+t u`$ for a unit vector $`u`$, the constraint from $`j`$ has endpoint
```math
\frac{|v|^2-b^2}{2(u\cdot v+b)},\qquad v=x_j-x_i,\quad b=p_j-p_i,
```
when the denominator is positive, and no upper limit otherwise. This follows by solving $`|tu-v|\ge t+b`$, using $`|v|>|b|`$. Only finitely many competitors matter locally. Thus each cell has a continuous, positive radial boundary, piecewise smooth with finitely many arcs. For finiteness, the reciprocal endpoint functions before taking the positive part are distinct affine functions of $`u`$ on the circle, since $`(v,b)/(|v|^2-b^2)`$ determines $`(v,b)`$. The boundary maximizes their values. No single competitor can bound the whole cell.

At a tie write $`s=f_i(o)`$ for the common minimum, so $`0\le s<r`$ by disjointness and saturation. A tie of at least three sites is a vertex. Put $`e_i=(x_i-o)/(p_i+s)`$ for the tied sites. For distinct ones, disjointness yields
```math
e_i\cdot(x_j-o)
\le p_j+s-\frac{2p_i p_j}{p_i+s}\le s.
```
Consequently each centre is strictly exposed by its own direction $`e_i`$. The centres form a strictly convex polygon in the cyclic order of these distinct unit normals. The cells occur in that order around the vertex. Indeed the first-order terms in the distance functions are $`-e_i\cdot h`$ for a displacement $`h`$. The maximizing directions for the dot products form the successive normal cones of the polygon of the unit vectors. Every cone has interior, with just two maximizers on each intervening ray. The bisector there is smooth by the nonzero gradient difference, with all other sites strictly worse along the emerging arc. More explicitly, away from small neighbourhoods of those rays on the direction circle the strict first-order winner persists, and near each ray the two contenders have a simple crossing in the direction angle. This proves the asserted local incidence even at multiple ties.

Triangulate each centre polygon by any fan, periodically. Every resulting triangle has a support centre $`o`$ at distances $`p_i+s`$ from its vertices, including triangles using a diagonal. We need the following three identities, which can be seen directly without any assumption of general position.

* **Angles.** Around a site $`i`$, the triangles have a cyclic list of neighbours and the angles at $`i`$ sum to $`2\pi`$. To see this, traverse its cell boundary counterclockwise. At a switch from neighbour $`j`$ to $`k`$ the centre polygon has $`j`$ as successor and $`k`$ as predecessor of $`i`$ in counterclockwise order. This follows from the cone order above, since the cell stays on the left on the incoming arc and the outgoing arc. Hence the turn from $`x_j-x_i`$ to $`x_k-x_i`$ through the polygon at $`i`$ is positive and less than $`\pi`$, split into the incident triangle angles. Along any arc the neighbour vector has positive dot product with the radial direction $`u`$ to the boundary point, by the displayed inequality with $`u=-e_i`$. This also holds for both neighbours at a switch. Thus its direction differs from the continuously lifted radial argument by an angle in $`(-\pi/2,\pi/2)`$. The jumps in this lift are precisely the stated turns, and the total is one revolution. This proves the claim and gives at least three triangles.
* **Edges.** Assign to each triangle side the distance of its support centre to the side line, signed positive on the side of the opposite vertex. On a diagonal the two distances cancel. On an ordinary edge $`ij`$ put $`x_i=(0,0), x_j=(a,0)`$ in oriented coordinates. The bisector is a graph over height, since the difference of distances to the two centres increases from $`-a`$ to $`a`$ along each horizontal line (strict at the required level in $`(-a,a)`$). The cell of $`i`$ is locally to its left. Its counterclockwise arc therefore goes from some height $`y_-`$ to $`y_+>y_-`$. The upper endpoint has polygon edge directed $`i`$ to $`j`$, the lower one $`j`$ to $`i`$, by the same switch rule. The sum of signed distances is $`y_+-y_-\ge0`$.
* **Areas.** The sum of triangle areas equals the period area. Indeed integrate $`\tfrac12\det(o-x_i,do)`$ around each cell to obtain its area by Green's theorem. The two integrals on a common arc sum to $`a(y_+-y_-)/2`$. This is also the sum of the signed areas on that edge obtained by joining the directed polygon edges to their respective support centres. Within each polygon those signed areas sum to its area, even for a support centre outside. All arc pairings are translation invariant and can be taken once per period. The cells tile up to their boundaries, giving the claim.

## 2. Potentials

For a triangle of area $`S`$, angles $`\theta_i`$ and vertex radii $`p_i`$, set
```math
E=dS-\tfrac12\sum_i p_i^2\theta_i.
```
By Section 1 its sum is $`d`$ times period area minus total disc area. This accounting uses only angle sums. Write subscript 0 for the tight triangle with the same radii and all sides minimal. Put
```math
A=2\arcsin(1/(1+r)),\qquad G=\pi/2-\arcsin(r/(1+r)).
```
These are the tight small-vertex angles with respectively two large neighbours and one large neighbour. For the types $`11r,1rr`$ write $`E_0=-e,-f`$, respectively. Thus
```math
e=\tfrac12[\pi-(1-r^2)A]-d\sqrt{r(2+r)},\qquad
f=\pi/2-(1-r^2)G-dr\sqrt{1+2r}.
```
For either uniform type $`E_0=0`$.

At each small corner put a base value $`-e,-f/2,0`$ according as the number $`h`$ of small neighbours in the triangle is $`0,1,2`$. Large corners have zero potential throughout. Bases sum to $`E_0`$. At a small corner put
$`u=(\theta-\theta_0)_+`$, $`v=(\theta_0-\theta)_+`$, where the positive part is the maximum with zero. The gap of an edge is length minus the sum of its end radii. For $`h=1`$, let $`g`$ be the gap of the unique small-small edge. Define the **charge** $`J`$ to be the **maximum** of all entries in its row, writing $`[x]_c=\min(x,c)`$.

| $`h`$ | Entries |
|---|---|
| 0 | $`[.22u]_{.047},\ [.185v]_{.058},\ .05v`$ |
| 1 | $`[Pu]_{.019},\ [.042u]_{.031},\ [Mv]_{.026},\ [Nv+Bg]_C,\ [.062v]_{.042},\ .025v`$ |
| 2 | $`[Pu]_{.019},\ Zv`$ |

In particular the term involving $`g`$ is present even for $`v=0`$. Add the charge to the base to get the vertex potential. The slab endpoints and parameters below are **all divided by 10000**. Use either slab at a common endpoint, consistently across the packing.

```
 lo   hi    P    M    N    K    Z   B   C
4532 4570 1141 1092 1030 7107 270 542 303
4570 4610 1070 1142 1068 7007 270 561 299
4610 4650 1003 1198 1110 6905 270 582 295
4650 4690 943 1260 1156 6806 270 605 291
4690 4730 888 1331 1206 6710 350 576 287
4730 4770 839 1411 1263 6616 350 606 283
4770 4810 794 1504 1327 6525 350 639 279
4810 4850 752 1612 1399 6437 430 626 275
4850 4880 714 1699 1454 6351 430 652 271
4880 4900 687 1762 1493 6288 470 645 268
4900 4917 670 1824 1531 6247 470 664 266
```

For an edge with $`h`$ small endpoints use the threshold and coefficient
```math
(H_0,W_0)=(.50,.13),\quad(H_1,W_1)=(.45,.19),\quad(H_2,W_2)=(.42,.16).
```
The edge potential is zero if its gap is at most $`H_h`$, and otherwise $`W_h`$ times the signed distance in Section 1. Its sum on the two incident triangles is nonnegative.

## 3. Vertex sums

Fix a small centre. The cyclic list has counts $`i,j,k`$ of wedges with $`h=0,1,2`$. Then $`j`$ is even, and if $`ik>0`$ then $`j>0`$, by counting transitions. We prove a slightly stronger bound, requiring a surplus of $`10^{-6}`$ per small corner of a mixed triangle. The target and angle discrepancy are
```math
L=ie+jf/2+10^{-6}(i+j),\qquad
D_*=2\pi-iA-jG-k\pi/3=\sum(u-v).
```

The checker verifies $`0<e,f/2<.0116`$, $`A,G>\pi/3`$, $`Z\ge.025`$. Each charge dominates $`.025v`$. For $`n=i+j+k\ge11`$, the total is at least
$`.025(n-6)\pi/3>.011601n\ge L`$, using $`\pi>3.1`$. This eliminates any need to truncate a geometric angle count. If $`i=j=0`$ there is no loss, even at exact closure.

For $`3\le n\le10`$ with positive loss, except $`(2,2,1)`$, the checker verifies that $`D_*`$ is separated from zero. For each occupied wedge type it finds a term of slope $`m`$ on the required sign (increase for positive $`D_*`$, decrease otherwise), of cap at least $`L`$, with $`m|D_*|\ge L`$. An added gap contribution may be dropped for this test. The total in that sign is at least $`|D_*|`$. If any selected term reaches its cap the claim follows, and otherwise summing at the common lower slope $`L/|D_*|`$ proves it. This covers all potentially relevant exact small coronas, and there are no conditions at a large centre.

### The exceptional count (2,2,1)

Write $`D=-D_*>0`$. There is just one all-small wedge. Both wedges immediately beside it are mixed, since neither can be all-small and each shares a small neighbour with it. Write $`g_1,g_2`$ for the two shared gaps, $`b=2r`$, and $`v_0`$ for the decrease in the all-small wedge. We claim
```math
\min(v_0,D)\le K(g_1+g_2).                                      \tag{1}
```
Indeed the two incident lengths are $`b+g_1,b+g_2`$, and the opposite side is at least $`b`$. For fixed sum of incident lengths their product is least when one gap vanishes. By the cosine rule, writing the cosine as the squared sum of incident lengths less the squared opposite length, all divided by twice the product, then subtracting one, gives
$`\cos\theta\le (b+g_1+g_2)/(2b)`$.
For $`t=\min(v_0,D)>0`$ this implies
```math
g_1+g_2\ge b\big(2\cos(\pi/3-t)-1\big).
```
The right side is concave on $`[0,\pi/3]`$ and vanishes at zero. With $`D^+`$ the checker's upper bound for $`D`$ on the slab, the certificate verifies
```math
0<D\le D^+<\pi/3,\qquad K b(2\cos(\pi/3-D^+)-1)\ge D^+.
```
The chord from zero proves (1).

The checks also give $`C\ge L,\ ND\ge L,\ M\ge N>Z,\ B\ge (N-Z)K`$. The two wedges of type 0 can each pay $`.185v`$ up to cap $`.058`$, with $`.185\ge N`$ and $`.058\ge L`$ by the table and deficit bounds. Use the $`[Nv+Bg]_C`$ terms on the mixed wedges. If a cap is reached we are done. Otherwise, with $`t=\min(v_0,D)`$, the total is at least
```math
N\sum_{\text{other four}}v+Z v_0+B(g_1+g_2)
\ \ge\ N\left(\sum_{\text{other four}}v+t\right)\ \ge\ ND.
```
Here the last inequality uses $`\sum v\ge D`$. This proves nonnegativity around every vertex.

## 4. The local triangle inequality

The finite assertion needed is
```math
E-E_0\ \ge\ \sum_{\text{small corners}}J+
\sum_{\text{edges}}\text{edge potential}.          \tag{2}
```
Here is the reduction to the checks, including the formulas used by the replay.

Order the vertices with small ones first, numbered from 0. For each cyclic permutation $`(i,j,k)`$ write $`a=a_i,b=a_j,c=a_k`$ for opposite side lengths, $`x=p_i,y=p_j,z=p_k`$, $`l=y+z`$, and $`w_i=a-l`$. Then $`0\le w_i\le 2s\le2r<1`$ by the support centre property. Write
```math
T=4S=\sqrt{(a+b+c)(b+c-a)(c+a-b)(a+b-c)}.
```
The support centre's signed distance $`D_i`$ satisfies
```math
2T D_i=a\left[
b^2+c^2-a^2+y^2+z^2-2x^2+2s(l-2x)
+(l+2s)\frac{(y-z)(b^2-c^2)}{a^2}\right].                     \tag{3}
```
Indeed place $`j,k`$ at $`(0,0),(a,0)`$ and $`i`$ above, at abscissa $`(a^2+c^2-b^2)/(2a)`$ and height $`T/(2a)`$. The support abscissa is $`(a^2+(y-z)(l+2s))/(2a)`$. Subtract the squared distance equations to $`i,j`$ to obtain (3). Moreover
```math
4D_i^2\le (l+2r)^2-a^2,                                         \tag{4}
```
since reflecting one endpoint in the parallel to the edge through the support centre and applying the triangle inequality gives $`\sqrt{a^2+4D_i^2}\le l+2s`$.

**Exclusions** (label `x`). A box is empty of supported triangles if some gap is too large, or if on any tested side (3) is incompatible with (4). In (3) we use the joint enclosure $`\max_i w_i/2\le s\le r`$, with the lower bound taken from the lower endpoints. A negative right side of (4) suffices. Otherwise we compare the numerator in (3) to the symmetric bound given by (4) times $`2T`$, so no division by a possibly tiny area is needed. Only sides that could incur edge potential need be tried. The same exclusions are allowed during a value check.

**Values** (label `v`). For boxes remaining under this label, the checker bounds $`T`$ strictly away from zero. It bounds each active edge distance from above by both (3) and (4). Wherever the gap can straddle its threshold the upper bound on the edge contribution includes zero as a possibility as well. Angles are enclosed by the cosine rule. Compute
```math
E-E_0=d\left(T/4-\sqrt{(x+y+z)xyz}\right)
+\begin{cases}
(1-r^2)(\theta_0^{\rm actual}-\theta_0^{\rm tight})/2 &\text{one small},\\
-(1-r^2)(\theta_2^{\rm actual}-\theta_2^{\rm tight})/2 &\text{two small},\\
0 &\text{uniform}.
\end{cases}
```
The numeric angle subscripts in this formula index vertices. The formula follows by summing angles to $`\pi`$ and applying Heron's formula at tangency. The lower bound on this gain must dominate the sum of upper bounds on the right of (2).

**Derivatives** (label `d`). Enlarge each gap interval down to zero and require no edge potential throughout. Differentiate in $`a`$ with $`b,c,r`$ fixed. The scaled derivatives $`t_v=T\partial_a\theta_v`$ and the scaled gain derivative are
```math
t_i=2a,\quad t_j=(c^2-a^2-b^2)/a,\quad t_k=(b^2-a^2-c^2)/a,
\qquad T\partial_a E=
\frac{d a(b^2+c^2-a^2)-\sum_v p_v^2t_v}{2}.
```
These follow by differentiating the cosine rule and Heron's formula. Each charge entry is a capped sum of a slope times a one-sided angle difference and possibly $`B w_2`$ (the side opposite the large vertex in a two-small triangle). For an upper bound on its scaled derivative take the slope times $`\max(0,\pm t_v)`$, with sign for the indicated branch, adding $`BT`$ if this entry includes that gap and this is its side. The maximum of these bounds also controls the charge. Compare their sum to the lower bound for the scaled gain derivative for **each** side.

To justify this calculation through corners of the piecewise functions, join the tight point to the actual point by the straight segment in gap coordinates at fixed $`r`$. Both endpoints are strict triangles and the triangle inequalities are linear. Along the segment all functions are Lipschitz, and the upper derivative of each maximum is bounded by the maximum of the branch bounds, with zero also allowed for clipping. The direction has nonnegative coordinates, so the sum of the coordinatewise bounds times the respective gaps bounds the directional derivative after scaling by the same positive $`T`$. Thus the difference in (2) is nondecreasing by integration, and starts at zero. No support property is needed between the endpoints.

## 5. Finite verification

The accompanying `check.cpp` and `certificate.txt` are part of this proof. The checker reads nine integers per slab as tabulated, checking contiguous coverage, and then four words, in order of increasing small-vertex count. It does not use the parameter generator, floating-point tree builder or any external table. The fixed slopes, caps, thresholds and weights of Section 2 are constants in the checker. The identity $`E_0=0`$ for uniform triangles is used in the proof and is not tested by the program.

* The root box is $`[0,1]^3`$ in gaps times the current closed interval in $`r`$, outward rounded. Each word is a preorder binary tree. A digit from 0 to 3 bisects the corresponding coordinate at the integer midpoint of the scaled endpoints, lower child first, with the midpoint included twice. Every other accepted symbol is one of the leaf tests above. Complete parsing of all children and termination of each word are required.
* For each slab `corona` separately divides the radius interval into 8192 equal closed pieces and takes the hulls of the enclosures of $`A,G,e,f`$. It calculates the angles by the cosine rule on the tight isosceles triangles. The loop over counts implements Section 3. In the special check the cosine lower bound is its degree-ten Taylor polynomial, by alternating remainders on $`[0,\pi/3]`$.
* Endpoint units are $`2^{-42}`$. Addition, subtraction, products, quotients with positive denominators and rational constants use enclosing integer bounds. In particular `sq` uses ordinary interval multiplication, which can widen an enclosure but remains valid. Endpoint magnitudes are checked below $`2^{60}`$. Pair products fit in signed 128 bits including the rounding adjustment, and sums of up to six endpoint bounds fit in signed 64 bits. The subdivision indices and input parameters used in the arithmetic are bounded by the explicit loops and header tests. Integer square root of a scaled radicand times $`2^{42}`$ is corrected by integer square comparisons in both directions. The library square root only seeds this loop.
* For $`|x|\le1/2`$, the alternating arctangent sum through degree 43 has error below $`2^{-45}`$. The checker adds one unit each way and uses Machin's identity $`\pi=16\arctan(1/5)-4\arctan(1/239)`$. For nonnegative cosine $`c`$ use $`2\arctan t`$, $`t=\sqrt{(1-c)/(1+c)}`$, replacing $`\arctan t`$ when needed by $`\pi/4+\arctan((t-1)/(t+1))`$. The series domain is checked. Negative cosines use reflection about $`\pi/2`$. Apply this decreasing function at reversed endpoints, clipping cosine bounds to $`[-1,1]`$ since only genuine angles matter.

Replay with a C++20 compiler supporting signed 128-bit integers.

```sh
g++ -std=c++20 -O3 check.cpp -o check
./check < certificate.txt
```

The final line on the certificate is

```
PASS slabs 11 nodes 4889820 d 31663 v 2397014 x 16255
```

In particular the verified local tests cover the whole four-dimensional domain for every type. No inference from a discrete radius sample is used.

## 6. Conclusion

Sum (2) over the triangles of a period. Move the tight values to the right, where they combine with charges to give precisely the vertex potentials. Section 3 makes their sum nonnegative. The paired edge terms are nonnegative by Section 1. Hence $`\sum E\ge0`$, giving the claimed upper bound for every period and then for every packing. The triangular lattice of spacing 2 gives the reverse bound. Replacing one unit disc by a small one changes no limiting density and ensures that both sizes occur.

More quantitatively, if a saturated period of area $`V`$ has $`m`$ small corners in mixed triangles, its density is at most $`d-10^{-6}m/V`$. When both sizes occur the cell adjacency graph is connected, since a path between interior points can be chosen to avoid the locally finite set of vertices and cross finitely many boundary arcs transversely. So some arc separates unequal sizes. Its polygon edge belongs to a mixed triangle and $`m>0`$. Saturating a periodic packing preserves both sizes and can only increase density. This gives strictness as asserted.
