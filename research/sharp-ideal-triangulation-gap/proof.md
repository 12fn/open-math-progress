# The first positive volume deficit of an ideal triangulation

## 1. Statement and conventions

Let $`M`$ be a connected orientable cusped complete hyperbolic 3-manifold of finite volume $`V`$. Let $`T`$ be any all-ideal triangulation of $`M`$, with $`m`$ tetrahedra. Use the usual generalised triangulations. The triangular facets of the disjoint tetrahedra are partitioned into pairs and matched by vertex bijections. This allows two distinct facets of one tetrahedron to be paired, and many local edges can represent the same edge. The vertex links are cusp tori and the open simplices have no internal identifications. In particular an edge does not return reversed around its circuit. Counts of incidences always include multiplicity.

Write
```math
\Lambda(x)=-\int_0^x\log(2\sin t)\,dt,\quad
 R=\pi/3,\quad v_3=3\Lambda(R),\quad D(T)=m v_3-V.
```
Let $`T_*`$ be the gluing table with signature `kLvALAQkcffegijihjjqlpqcctgwlm`, decoded as in [the earlier proof, §2](../ideal-triangulation-volume-gap/proof.md) by `topology.py`. Write $`M_*`$ for its manifold. This defines the example without using a census. In the census of cusped hyperbolic manifolds with ten tetrahedra ([arXiv:2512.02142](https://arxiv.org/abs/2512.02142)), as distributed with SnapPy, it is `o10_150682`. Put $`d_*=10v_3-V(M_*)`$ and $`B=88167/10^6`$.

**Theorem (computer-assisted).** The only possibilities for $`D(T)\le B`$ are

1. $`D(T)=0`$, with all edge degrees six, or
2. $`T`$ is isomorphic to $`T_*`$ up to relabelling, allowing orientation reversal, and $`D(T)=d_*`$, where
```math
0.088166988190 < d_* < 0.088166988191.
```

Both cases occur. Thus the best constant for $`c(M)v_3-V(M)>0`$ is exactly $`d_*`$. Every minimising triangulation in the positive equality case has this one pattern. If one allows internal vertices in defining the minimum, use [Burton, Theorem 3.5](https://arxiv.org/abs/1405.2695) as in the earlier proof to take all vertices ideal.

"The earlier proof" is the [proof](../ideal-triangulation-volume-gap/proof.md) of our [earlier result](../ideal-triangulation-volume-gap/README.md), which has the constant 0.078 in place of $`d_*`$. The ingredients taken from it are signed straightening, a local dual inequality, the five-sector enumeration and the completeness argument. We give the reduction and the finite proof below, with a new charge for degree imbalance, a rule excluding infinite growth, and an integer-interval certificate. Neither a bound on $`m`$ nor a bound on the number of cusps is an input.

## 2. From triangulations to angles

Use the given complete holonomy. Assign to each lifted ideal vertex the parabolic fixed point of its lifted end, and take the signed volume of the resulting ordered ideal tuple, using consistent orientation. A singular tuple contributes zero. The signed volumes sum to $`V`$. This is the signed straightening lemma of [the earlier proof, §1](../ideal-triangulation-volume-gap/proof.md), including the case of coincident images. Recall its justification. Subdivide barycentrically, leaving at most one ideal corner per small simplex. Map new vertices equivariantly to finite points. Straighten by projectivising barycentric sums in the future cone using unit timelike lifts and a choice of null vectors from lifted horospheres. At corners this tends uniformly into the corresponding horoballs, on finitely many pieces modulo cusp groups. The straight map is properly homotopic to the original identification by geodesic interpolation and horoball convexity. Degree one gives the signed sum by integration and exhaustion. To pass back to the original tetrahedra one can change each new label to a chosen original corner of its carrier, equivariantly. The alternating volume cocycle leaves the sum invariant by cancellation on the sides of subdivision prisms. Its five-point identity extends to the ideal tuples by common radial contraction in the Klein model and monotone convergence, with singular tuples staying singular. Within each original tetrahedron the carrier-respecting corner map has relative degree one by affine interpolation. This also handles repeated endpoints without requiring a straight map on a collapsed original edge.

By the ideal volume formula, a positive tetrahedron of angles $`a,b,c>0`$ on its three opposite pairs, $`a+b+c=\pi`$, has volume
$`L=\Lambda(a)+\Lambda(b)+\Lambda(c)`$. See [Futer–Guéritaud, §5](https://arxiv.org/abs/1004.0440). The Hessian of $`-L`$ in $`a,b`$ is
```math
\begin{pmatrix}\cot a+\cot c&\cot c\\\cot c&\cot b+\cot c\end{pmatrix}.
```
The first diagonal entry is $`\sin b/(\sin a\sin c)>0`$, and the determinant is one by angle addition. Hence strict concavity gives the unique maximum $`v_3`$ at the symmetric point. In particular $`D(T)\ge0`$, and if $`D(T)\le B<v_3`$, all signed tetrahedra are positive. Otherwise even a single nonpositive tetrahedron would have deficit at least $`v_3`$.

Put $`D_i=v_3-L_i`$. About each lifted edge, successive third vertices give successive rays after placing the endpoints at zero and infinity. All turns have one sense by positivity. The transverse circuit closes in the cover, so each edge gets a positive multiple of $`2\pi`$. Coning the tori of the compact core adds one to Euler characteristic per cusp. The core has Euler characteristic zero by doubling. Counting coned vertices, $`2m`$ faces and $`m`$ tetrahedra now gives exactly $`m`$ edges. Their angle totals sum to $`2\pi m`$, so every edge gets exactly $`2\pi`$. Writing $`d_e`$ for the degree and $`X_e`$ for the sum of the angle deviations from $`R`$ over its occurrences gives
```math
X_e=(6-d_e)R,\qquad \sum_e d_e=6m .
```

If all degrees are six, put regular tetrahedra on the very same face pairing. Equal small equilateral horospherical triangles at every corner match under the face gluings. There is no displacement along the edges after a circuit and the angle is $`2\pi`$. The compact flat torus links give complete horocusps, leaving a compact remainder. By Mostow–Prasad rigidity the volume is $`mv_3`$. Conversely at zero deficit every straight tetrahedron attains the maximum, forcing all degrees six. These are the [tetrahedral manifolds](https://arxiv.org/abs/1502.00383). For example the usual two regular ideal tetrahedra of the figure-eight knot complement give zero.

## 3. Local costs and a charge above the five-star threshold

For three real weights let
```math
K(w)=\sup_{\theta_j>0,\ \sum\theta_j=\pi}
 \left(L(\theta)-v_3+\sum_j w_j(\theta_j-R)\right).
```
This is symmetric, unchanged by adding a constant to the three entries, and zero on constant triples. Give edge $`e`$ multiplier $`y_e`$. In each tetrahedron add the two multipliers across each opposite pair to get its triple $`w_i`$. The definition gives
```math
\sum_i D_i\ \ge\ R\sum_e(6-d_e)y_e-\sum_i K(w_i). \qquad(1)
```
Every incidence contributes its own term, including two occurrences of the same edge in an opposite pair.

Call an edge short for $`d_e<6`$, long for $`d_e>6`$. Assign $`0.081`$ to short edges, $`-0.005`$ to long edges and zero elsewhere. For $`i`$ short and $`j`$ long occurrences in a tetrahedron the following estimate holds.
```math
K(w)\le 0.00818\,i+0.00060\,j. \qquad(2)
```
This is a local numerical lemma. For each pair independently the two counts are one of $`(0,0),(0,1),(0,2),(1,0),(1,1),(2,0)`$. The weight on it is $`0.081`$ times its short count minus $`0.005`$ times its long count. `bounds.charge` verifies (2) for all $`6^3=216`$ ordered triples using §6. All finite decimals in the inequalities are rational.

Let $`S=\sum_e(6-d_e)_+=\sum_e(d_e-6)_+`$. There are at most $`S`$ edges of either kind. Thus short incidences number at most $`5S`$, long ones at most $`6S+S`$. In (1) this gives
```math
D(T)\ge \big(0.086R-5(0.00818)-7(0.00060)\big)S
          \ge 0.044958\, S .
```
Consequently $`D(T)\le B`$ implies $`S\le1`$. This is where counting both short and long edges helps. The argument now works beyond the constant 0.078 proved earlier. Charging only the short edges stops at about 0.08793, which is below $`d_*`$. The [Lean file](lean/Shortfall.lean) proves the counting implication with slightly rounded constants, assuming (2) in its local deficit form and the degree, incidence and turn identities.

After the zero case there are just two exceptional edges $`E_5,E_7`$, one of degree five and one of degree seven. Everything else has degree six. This includes the possibility of five distinct incident tetrahedra at $`E_5`$.

## 4. Two local rules for partial gluings

A partial table consists of actual labelled tetrahedra with some facet pairings specified. Across a paired facet connect each of its three local edges to the corresponding local edge. In this graph each local edge occurrence has two ports, one on each incident facet. The components are circuits and paths, allowing loops, parallel connections and isolated occurrences. A path has two ends on free facets, possibly on the same facet. Length counts local edge occurrences. A circuit is final. Paths can be joined and lengthened. A path already at the full required length can only have its two ends paired directly. This requires the facets at the ends to be distinct.

Here and below, an actual completion must contain the partial table on distinct tetrahedra, with all specified pairings. In particular any further identification of two already present tetrahedra would have to have been selected at their first encounter.

**Rule for two exposed facets.** Suppose both exceptional circuits are complete. Suppose three paths of lengths $`1,3,5`$ each run from a free facet $`F`$ to a distinct free facet $`G`$, and there is no other length-one path anywhere. There is no finite completion with all remaining degrees six.

Indeed the three paths account for all edge ports on $`F,G`$. Pairing those facets to each other closes all three paths into circuits of total length nine, impossible for circuits of length six. Pairing $`F`$ to any other existing free facet adds at least two occurrences to the path of length five. Thus $`F`$ must go to a fresh tetrahedron. Its local edge extending that path is now the sixth occurrence. Its other incident facet must go to $`G`$, closing the circuit.

The two glued facets of the fresh tetrahedron share that sixth edge. The four other edges in those facets are distinct. They extend the old lengths three and one by one at each end, giving paths of lengths five and three. The edge opposite the sixth lies in the two remaining facets and gives the only path of length one. If the new length-five path ends twice on one facet, its two distinct ports there must go to distinct edges on a different facet, adding at least two occurrences. This is impossible. Otherwise it runs between the two remaining facets, and so must the length-three path by counting ports. All other paths are unchanged. This reproduces the hypotheses with one fewer unused tetrahedron in any proposed finite completion. Descent proves the rule. It uses no geometric embedding of these paths. The test is `check.strip`.

**Rule for incomplete support.** A circuit supported entirely in the table can be assigned a multiplier in (1). We also use a multiplier $`y_7`$ when the exact subset of $`E_7`$ occurrences among current tetrahedra is known. If $`r`$ of its seven occurrences are outside, all other selected edges being complete, the total exterior cost is at most
```math
r \max_{h\in\{0,1,2\}^3,\ \sum h_j>0}
             K(y_7 h)/\sum h_j .
```
Indeed an outside tetrahedron with positive multiplicity has just such a triple $`h`$. With none, its cost is zero. This covers even the case of no current occurrences. For columns in order $`E_5,E_7`$, then selected closed six-circuits, the reward term of (1) is $`R(y_5-y_7)`$. `check.lower` subtracts the interior costs and this exterior allowance. Any resulting lower bound strictly above $`B`$ eliminates the entire branch.

## 5. Exhaustive certificate

All verification here is by `check.py` with `tree.txt`, `bounds.py`, `local.py` and `topology.py`. Section 7 verifies the distinguished example separately. Run `python3 -B check.py` in this folder. The interpreter needs only the Python standard library.

### Labelling and relabelling

Label tetrahedra compatibly with an orientation, and index facets by missing vertex. Facet maps extended to four vertices are odd permutations. In `check.py` a facet number is $`4t+f`$, and a local edge number is $`6t+e`$ with $`e`$ the zero-based index of its two vertices in lexicographic order. `parts` unions local edges across each paired facet, then lists the components by first occurrence, scanning local edges in increasing order. The unpaired ports determine the ends. The central edge always contains local edge zero. No validity filter on a link surface or a putative geometric shape is needed.

When an exposed facet is selected, `attach` includes every other free facet and every odd map taking the selected facet to that mate. In the forced case it takes just the required mate, still trying all odd maps, with no child if it would be the same facet. In the unforced case it also includes one fresh tetrahedron with the next index and a fixed odd gluing. Any other fresh gluing is obtained by an even relabelling of that tetrahedron. The new tetrahedron's other adjacencies can be specified later. Selecting one exposed facet for the next decision is sufficient since a completion must give that facet a mate.

At two stages we keep one representative per code. To obtain a code, anchor at an occurrence of $`E_5`$, labelling its local edge $`01`$, trying both orders on it and on the complementary edge. Breadth-first in discovery order, scan facets in the new local order. For an undiscovered neighbour, assign the next index and transport the whole label order by the facet permutation. Record each free facet, or the neighbour index and full map in the new orders. The table is connected by construction, checked in `normal`. This code reconstructs the whole partial table and the distinguished occurrence. Minimise over the anchors and orders. Thus equal codes give an isomorphism, and an isomorphism carrying the five-circuit to the five-circuit carries the set of possible codes to the same set. This encoding allows either handedness. Between consistently oriented connected tables the permutation parities of any such relabelling are constant, so future odd pairings correspond as well. We never discard a case by this test while there are additional undecided marks to preserve.

### Enumerating candidates

1. **Trace $`E_5`$.** The generator `local.stars` runs through its five sectors in cyclic order. Use formal orders $`(A,B,L,R')`$, with $`AB`$ the ordered edge, leaving through $`ABR'`$ to enter the next $`ABL`$, preserving the edge order. The formal transition exchanges the two other positions. Since the facet map is odd, the formal orders all have the same parity. Make it even by choosing the initial direction of $`AB`$ suitably. On a new tetrahedron one may therefore use the identity order. On an old one try every even order with unused local edge. A previously paired facet must give exactly the proposed transition, and a new pairing must use two distinct free facets. Return to the starting order after five sectors, as required by the circuit and absence of edge reversal. The code tests the prescribed five-circuit. This enumeration covers every actual five-star, including reused facets traversed at different edge occurrences. Group by the above code.

2. **Mark $`E_7`$.** For each remaining piece of the table, choose final degree six or seven. A closed piece must already have the chosen length, and an open piece cannot exceed it. Take every combination for which the total number of occurrences marked seven is at most seven. This represents every possible intersection of $`E_7`$ with the initial tetrahedra. Try a certificate from (1) with the outside allowance of §4. A branch without an accepted bound must continue. In the two continuing cases with no marks, the verifier exhibits an open path of length six with both ends on the same free facet. Since it is unmarked it must have final degree six, so this is impossible.

3. **Complete $`E_7`$.** For nonempty marks, `seven` follows all components meeting them. None may contain an originally unmarked occurrence of an initial tetrahedron. The marked total cannot exceed seven, and any closed marked component must have length seven. Disjoint components other than $`E_5`$ can have length at most six and must have length six if closed. In fact a length-seven component still disjoint from the marks could never merge with even one marked occurrence. Choose an end of a longest open marked piece and try all attachments as above. A step adds an occurrence, merges marked pieces or closes a circuit, with inconsistent steps rejected on reinspection. When no marked piece is open, there is a complete seven-circuit. Group the resulting tables by code. At this point $`E_7`$ is determined by the table itself.

4. **Check degree-six completions.** At each visit to `finish` the two exceptional circuits persist. Reject a second closed seven-circuit, a remaining path longer than six or any remaining circuit of wrong length. If a six-path is present, try its forced closure first. Next apply the two-facet rule of §4. If the whole table is closed and its code is that of $`T_*`$, record an example. In all remaining cases either prove a strict lower bound from (1) on closed circuits or choose a free facet and take every attachment. On a closed non-example table a bound is compulsory. The size guard in `parts` raises an error, never a successful exclusion. Termination is established by the complete finite replay. In particular there is no inference from how far an unfinished complex grew.

Induction over these checked branches shows that any actual completion with $`D(T)\le B`$ in the one-pair case is isomorphic to $`T_*`$. For an isomorphic discarded state, carry the completion to the retained table. In the last stage, if an example leaf has been reached, there is no free facet through which further tetrahedra could be joined. The dual graph of a connected manifold triangulation is connected, since a path in the interior can be moved off all edges and made transverse to faces. This rules out any unexamined part of the triangulation.

### Certificate format and counts

`tree.txt` has one JSON item per line, in depth-first order, used only at calls of `ask`. A list gives signed integer multipliers in units $`10^{-7}`$ in the column order of §4, with the closed six-circuits ordered by first occurrence. A single integer is either $`-1`$ at the marking stage to continue, or the number of an exposed facet on a path to branch on in the last stage. Each choice is checked. The file does not specify the branches to omit. It contains the branching choices because the search depends on them to terminate: with a poor order of branching it need not finish. The program must use every record of the file, with none left over, and satisfy all counts in `EXPECTED`.

| Quantity | Verified count |
|---|---:|
| Five-sector records | 141 |
| Five-star codes, allowing reflection | 15 |
| Mark assignments | 2,639 |
| Assignments excluded by supports | 2,590 |
| Continuing without marks | 2 |
| Calls while completing the seven-circuit | 10,523 |
| Seven-circuit completions before grouping | 166 |
| Distinct starting tables for the final stage | 99 |
| Final-stage visits including immediate rejects | 97,707 |
| Largest tetrahedron count visited there | 21 |
| Forced pairing decisions | 11,734 |
| Two-facet exclusions | 2 |
| Free branching decisions | 2,055 |
| Final-stage support exclusions | 2,135 |
| Full degree-compatible tables reached | 6 |
| Full tables identified with the example | 2 |

There are $`2639+2055+2135=6829`$ records. The weakest accepted lower bound exceeds $`0.08816776`$, verified with outward rounding. The two example visits give a single isomorphism class. The other four full tables have support exclusions. `propose.py` can regenerate suggested records using numerical optimisation. In particular it tends to select a path with a large sum of deviations at the trial angles, weighting that sum in absolute value by $`2.5^{\rm length}`$. No optimality or accuracy property of these choices enters the proof.

## 6. Checking the inequalities with integers

This section specifies `bounds.py`. Each interval is a pair of integers in units $`U^{-1}=10^{-24}`$. Addition, subtraction, integer scaling and division round outwards. Products use extrema of the four endpoint products with floor and ceiling after rescaling. All precomputed rational coefficients use Python integers and fractions. For $`\pi`$, use Machin's identity $`16\arctan(1/5)-4\arctan(1/239)`$, following from tangent addition with the angles in the principal range. Bracket each arctangent by 22 and 23 terms of its alternating series.

**Elementary functions.** For a logarithm reduce each positive endpoint separately by powers of two, using monotonicity and outward rounding, down to $`1\le x\le2`$. With $`z=(x-1)/(x+1)`$, use
```math
\log x=2z\sum_{k\ge0}z^{2k}/(2k+1).
```
Inside the sum, after $`k=27`$ the omitted part is nonnegative and at most $`9^{-28}(9/8)<1/U`$. The same series supplies $`\log2`$.

For $`t=\pi q`$, $`q`$ rational and $`0<q\le1/2`$, write
```math
-\log(\sin t/t)=\sum_{k\ge1} c_k t^{2k},\qquad
 c_k=\frac{\zeta(2k)}{k\pi^{2k}} .
```
This follows directly from Euler's sine product by the absolutely convergent logarithm expansions. The checker computes the coefficients rationally. With $`s_k=(-1)^k/(2k+1)!`$, logarithmic differentiation of $`\sum s_k t^{2k}`$ gives
```math
c_k=-s_k-\frac1k\sum_{i=1}^{k-1}i c_i s_{k-i}.
```
Then
```math
\Lambda'(t)=-\log(2t)+\sum_{k\ge1}c_k t^{2k},\qquad
 \Lambda(t)=t\left(1-\log(2t)+\sum_{k\ge1}c_k t^{2k}/(2k+1)\right).
```
Pre-scale by $`(\pi/2)^{2k}`$ and evaluate by Horner's rule at $`4q^2`$. Each series tail after $`k=42`$ is between zero and $`2\cdot4^{-43}/(1-1/4)<1/U`$, using $`\zeta(2k)<2`$ by the integral test. For $`q>1/2`$ reflect, since $`\Lambda(\pi-t)=-\Lambda(t)`$ and the derivatives agree. The integral of $`\log(2\sin t)`$ from zero to $`\pi`$ vanishes by symmetry and the double-angle identity. The resulting regular volume satisfies $`1.014941606409<v_3<1.014941606410`$.

**Tangent bound.** At any interior trial triple $`t`$ of sum $`\pi`$, put $`g_j=\Lambda'(t_j)+w_j`$. Concavity from §2 gives
```math
K(w)\le L(t)-v_3+w\cdot(t-R\mathbf 1)-g\cdot t+\pi\max_j g_j .
```
Indeed the affine tangent majorises the objective on the angle simplex, and $`g\cdot\theta\le\pi\max_jg_j`$. The program subtracts the smallest weight and sorts. For a nonconstant triple, two trial fractions of $`\pi`$ come from a floating-point cosine law on sides $`\exp(w_j)`$, rounded to multiples of $`10^{-14}`$. The third is the exact rational complement to one. Each fraction must be strictly between zero and one. These domain checks and the exact sum are all that is needed about the trial point. A failed computation cannot pass the checker. The entire right side is then bounded by the preceding interval routines. Constant weights have exact cost zero. In `outside` the maximum of the 26 nonempty pattern bounds per incidence uses ceiling division. Every exclusion compares integers.

## 7. Attainment and the value of the constant

We give a verification of the example independent of the interval library of the earlier proof. The metric test also works for the changed knot certificates in §8.

**Topology.** `witness.py` uses `topology.decode` on the stated signature. In this short encoding the first digit is the number of tetrahedra, followed by facet actions in groups of three, then old destinations and permutation indices. The decoding convention in [the earlier proof, §2](../ideal-triangulation-volume-gap/proof.md) fixes the face table itself. The program checks ten tetrahedra, one vertex orbit and a connected adjacency graph with consistent orientation signs. It traces every edge orbit and checks that after one circuit both ends return in order. Hence points off the vertex have manifold neighbourhoods. The link of the vertex is a connected orientable closed surface. The edge degrees are $`5,7`$ and eight sixes. Thus the link has 20 vertices (two ends per edge), 60 edges and 40 triangles. It is a torus.

**An interior maximum near given rational angles.** Use the $`3m`$ angles $`\theta`$ in radians and their multiples $`z=\theta/\pi`$. For each tetrahedron impose sum one on its three $`z`$'s and for each edge sum two over its occurrences. In the zero-based ordering, a local edge with vertices $`a,b`$ uses slot $`(a\oplus b)-1`$, where $`\oplus`$ is the bitwise exclusive or. Rational Gauss–Jordan elimination on these equations selects free slots $`J`$ with $`|J|=m+1`$ in the cases here. In a pivot row $`i`$ write
```math
z_i=b_i-\sum_{j\in J} w_{ij}z_j .
```
Use the free entries of the certificate divided by $`10^{14}`$, solving for the other entries. Check every original equation exactly and all $`z_i>0.051`$, $`z_i<1`$. Call the resulting point in radians $`\theta^0`$, and write $`\mathcal V=\sum_k\Lambda(\theta_k)`$.

By §6 the verifier bounds the absolute sum
```math
\epsilon=\sum_{j\in J}
 \left|\Lambda'(\theta^0_j)-\sum_{i\notin J} w_{ij}\Lambda'(\theta^0_i)\right|
```
above by a number $`E<10^{-7}`$. For every displacement $`h`$ in the angle subspace, its pivot entries are the indicated linear combinations of its free entries with a minus sign. Thus the directional derivative is at most $`E\|h\|_2`$, using the Euclidean norm on **all** slots.

On the closed ball of radius $`10^{-4}`$ in this affine space, every angle exceeds $`0.05\pi`$ and is less than $`\pi`$ by the triple sums. For the positive definite two-coordinate matrix of §2, the trace is at most $`4\cot(0.05\pi)<30`$, by $`\tan x>x`$ on this interval. Since its determinant is one, its least eigenvalue exceeds $`1/30`$. A triple displacement $`(x,y,-x-y)`$ has squared norm at most $`3(x^2+y^2)`$. It follows by twice integrating on segments that
```math
\mathcal V(\theta^0+h)\le
  \mathcal V(\theta^0)+E\|h\|_2-\|h\|_2^2/200 .
```
On the boundary this is strictly below the centre value. A maximum on the compact ball is therefore interior, stationary in the full affine space and unique by strict concavity. Its volume lies between the centre value and that value plus $`50E^2`$ by maximising the quadratic. These are the endpoints used by `witness.volume`, with outward rounding.

**Completeness.** At the stationary point the vector of logarithms of $`2\sin\theta_k`$ is in the row space of the tetrahedron and edge equations. Exponentiating yields factors $`C_T,L_e>0`$ with
```math
\sin\theta_{ij}=C_T L_{ij} L_{kl}
               \quad(\{i,j,k,l\}=\{0,1,2,3\}).
```
Here local subscripts on $`L`$ indicate the global edge represented. Realise the angle triples by positive ideal tetrahedra, using the Euclidean link triangles of those angles. At corner $`i`$ choose the side in face $`ikl`$ to have length
```math
\eta L_{kl}/(L_{ik} L_{il}).
```
These are in the correct ratios by dividing the sine formula by $`C_T\prod_{j\ne i}L_{ij}`$ at the corner. Choose one sufficiently small $`\eta>0`$. The lengths agree under all paired facets, so the ideal face isometries match the horocycles there. The edge equations give total angle $`2\pi`$ and matching horospheres exclude axial displacement. The glued metric is nonsingular and complete, with compact flat links giving complete cusp ends and a compact complement of them. This is the volume-critical-point argument of [Futer–Guéritaud](https://arxiv.org/abs/1004.0440) in the form used in [the earlier proof, §3](../ideal-triangulation-volume-gap/proof.md). It proves that the enclosed volume is the manifold volume.

For `example.json` the checks give
```math
10.061249075905<V(M_*)<10.061249075906,\qquad
 0.08816698819086938428<10v_3-V(M_*)<0.08816698819086938429 .
```
In particular $`9v_3<V(M_*)`$, so the ordinary volume bound gives minimality. The example lies below $`B`$, proving the theorem with §5.

An exact expression, if desired, is
```math
d_* = 10v_3-\tfrac12\sum_{j=1}^{30}
           \mathrm{Im}\,\mathrm{Li}_2(\exp(2i\theta_j^*)),
```
where $`\theta^*`$ is the unique stationary point just specified. The identity for $`\Lambda`$ follows by differentiating on the open interval and taking the limit at zero, as in the earlier proof. These dilogarithm arguments are algebraic. Indeed in variables $`\cos\theta_j,\sin\theta_j`$ impose the unit circles and positive sines, the product equations for the complex unit numbers around tetrahedra and edges (products $`-1`$ and $`1`$ respectively), and the stationary equations. The latter are monomial equalities in $`2\sin\theta_j`$ after exponentiating the rational free-coordinate equations and clearing denominators. Locally the product equations force the same angle sums by continuity. Thus the point is an isolated real solution of a rational semialgebraic system by uniqueness. Restricting to a small rational box and projecting one coordinate at a time gives singleton semialgebraic sets over the rationals by real quantifier elimination, hence algebraic coordinates. This observation is unnecessary for the numerical checks.

## 8. Consequences

**Nonorientable case.** For an all-ideal triangulation with $`m`$ tetrahedra of a nonorientable cusped complete finite-volume hyperbolic manifold, lift to its connected orientation double cover. The lifted triangulation has $`2m`$ tetrahedra and twice the deficit, with each edge contributing two lifts of equal degree. Only minimality downstairs is relevant to the complexity conclusion. The proof of §2 and the charge of §3 apply to the lifted table whenever the lifted deficit is less than $`v_3`$, which guarantees positivity. A positive lifted deficit forces $`S>0`$, and $`S`$ is even. Thus downstairs the deficit is zero or at least $`0.044958`$. If the lifted deficit is at least $`v_3`$, this conclusion holds immediately. This bound is not sharp. The sharp value over all manifolds, 0.0868450484739…, is proved in [extension.md](extension.md).

**Knot exteriors.** Let $`n=\lceil V/v_3\rceil`$. When $`0<nv_3-V<d_*`$, §1 excludes $`c=n`$ and the ordinary bound gives $`c\ge n+1`$. We apply this to the table of [the earlier result](../ideal-triangulation-volume-gap/README.md), copied in `previous.tsv`. The certificates of the 32 affected rows are in `changes.json`.

`knots.py` checks the 2,772 distinct names and 386 previous matches, selects all intervals not wholly below or at $`0.078`$ or wholly above or at $`B`$, and requires 32. For every selected row it checks the planar single-component PD condition, then replays the explicit triangulation moves and signature relabelling using `topology.replay`. The octahedral construction, ball moves including pole collapses and pillow deletions, and exterior identifications are those of [the earlier proof, §2](../ideal-triangulation-volume-gap/proof.md). In particular arc matching followed by opposite positions gives the two orientations of one component. Turning by one instead counts complementary faces, giving Euler characteristic two for the connected rotation surface. Knot names here denote the KnotInfo PD diagrams listed in `changes.json`.

For these 32 exteriors the program rechecks the geometry by §7 and encloses both $`V`$ and $`nv_3-V`$ strictly in the original intervals. All the latter are strictly between $`0.078`$ and $`0.088166988190`$, so the stated $`n`$ is indeed the ceiling and the new lower bound applies. The replayed tetrahedron count gives the upper bound. The verifier checks [the changes](changes.tsv) byte for byte. Exactly 21 rows now have equal endpoints and 11 have width one. Thus among the 2,772 knots the exact count rises from 386 to 407. Two more knots follow from Theorem A of [extension.md](extension.md), which gives 409. `knots.py` takes the other rows, and the link between each name and its diagram, from the earlier result. The cross-check of §9 verifies both against the KnotInfo release.

## 9. Scope of the checks

Checking the theorem (`check.py`) and the knots (`knots.py`) needs only this folder and Python 3.12 with its standard library. No linear algebra library is used. `verify.sh` runs these two programs and the checks below in a temporary copy. The checks below are additional evidence.

* `audit.py` traces the two walks from a local edge to reproduce components and free ends independently of union-find on 108,371 tables. It also generates the five-stars by growing a single path from one local edge until it closes, recovering 141 records and the same 15 codes. Six corruptions are rejected, including dropping a symmetric initial record whose absence leaves the support stream intact.
* `lean/check.sh` checks `Shortfall.reduction` with Lean 4.33.1 and Mathlib. For arbitrary finite edge and tetrahedron types, the variables `hit` and `dev` are local occurrence counts and sums of deviations for each edge in each tetrahedron. The support hypothesis is exactly the implication of (2) that the weighted local deviations less the local incidence charges are at most the tetrahedron loss. The proof uses $`R\ge1.047`$ and rounds the per-unit contributions down to $`0.0439`$ and $`0.001`$. It proves the all-six or one-five-one-seven conclusion with no assumption on the distribution of repeated occurrences. The reported axioms are propext, Classical.choice and Quot.sound. The geometry, interval bounds and combinatorial replay are outside Lean. See [lean/faithfulness.md](lean/faithfulness.md).
* The optional `crosscheck.py` uses Python-FLINT 0.9.0, database_knotinfo 2026.12.16 and the certificates of the earlier result. For every distinct normalised weight triple used by the proof (9,053 including the zero case), it compares the integer bound with a second evaluation. For nonconstant weights it checks the strict triangle inequalities on $`\exp(w_j)`$ and takes the angles of that Euclidean triangle. By the sine law the three partial derivatives $`-\log(2\sin\theta_j)+w_j`$ agree, so concavity gives the exact supremum there. It uses Arb and the complex dilogarithm to verify that the integer upper bound exceeds this value by less than $`10^{-12}`$. The interval Newton check of the earlier result, applied to the example, also gives an interval strictly inside the new enclosure. Finally the script reads the KnotInfo database and the 2,772 earlier certificates, replays the earlier row verifier and requires the resulting table to equal `previous.tsv` byte for byte. The folder of the earlier result is its argument:

```sh
python3 -B crosscheck.py ../ideal-triangulation-volume-gap
```

No result depends on the speed of a search, on a heuristic volume comparison or on the absence of an example in any census. The extra checks share parts of the mathematical argument. This work has not received external peer review.
