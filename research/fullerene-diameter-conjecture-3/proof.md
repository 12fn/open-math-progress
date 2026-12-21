# Failure of diameter additivity on the icosahedron

Write $D(i,j)=\operatorname{diam}(G_{i,j})$ in the notation of Silva, Nicodemos, Ponciano and Dantas, [MATCH 96 (2026), 669–691](https://match.pmf.kg.ac.rs/electronic_versions/Match96/n2/match96n2_669-691.pdf). The exact statement of Conjecture 3 (p. 690) is transcribed in [README.md](README.md).

**Theorem.** Conjecture 3 is false. In fact, for every integer $n\ge3$, at least one of four specified decompositions of $(n,4n-2)$ and $(n,4n+2)$ fails. In each the two slopes are distinct integers at least 2 and the total slope is nonintegral. Also, for $(5,11)$ no decomposition of the stated type with positive first indices works.

## Deductions from the finite lemma

The finite lemma below gives $D(1,2)=14$ and $D(2,4)=28$. Taking $i_1=i_2=1$, $k_1=k_2=2$ would give $28=14+14+1$. This alone settles the question. Two other tests, with distinct slopes, give

$$
\begin{aligned}
D(2,6)&=39\ne 14+25+1=D(1,2)+D(1,4)+1,\\
D(2,7)&=45\ne 14+31+1=D(1,2)+D(1,5)+1.
\end{aligned}
$$

The latter example is sensitive to the choice of decomposition. For the same total, $19+25+1=45$ works at slopes 3 and 4.

**Arbitrarily large first index.** Put $A=D(n-1,4(n-1))$ and $B=D(n-2,4(n-2))$. The proposed rule would give the following two expressions for each total, by using a first summand of first index 1 or 2 respectively.

| Total | First summand and prediction | Alternative first summand and prediction |
|---|---|---|
| $(n,4n-2)$ | $(1,2)$ gives $14+A+1$ | $(2,6)$ gives $39+B+1$ |
| $(n,4n+2)$ | $(1,6)$ gives $37+A+1$ | $(2,10)$ gives $63+B+1$ |

In each column the other summand is the pair defining $A$ or $B$. The first row requires $A-B=25$, the second $A-B=26$. They cannot both hold. Since $n>2$ cannot divide 2, both total slopes are nonintegral. The slope pairs are $(2,4),(3,4),(6,4),(5,4)$. This proves the assertion for every $n$ and hence gives infinitely many failures, without using any formula for the unspecified diameters. It does not localize a failing split for each $n$.

**Even an existential reading fails.** For $i=5$ we can take $i_1=1$ or 2 by symmetry. If $i_1=1$, the second coordinate contributed by $i_2=4$ must be 4 or 8. If $i_1=2$, the second coordinate contributed by $i_2=3$ must be an odd multiple of 3 at most 9, hence 3 or 9. The exhaustive list gives

| Summands | Predicted diameter |
|---|---|
| $(1,3)+(4,8)$ | $19+58+1=78$ |
| $(1,7)+(4,4)$ | $43+39+1=83$ |
| $(2,2)+(3,9)$ | $19+59+1=79$ |
| $(2,8)+(3,3)$ | $51+29+1=81$ |

The actual value is 77. An even smaller example with slopes allowed to start at 1 is $(4,7)$, diameter 52. The split $2+2$ cannot give odd 7, and the splits $(1,1)+(3,6)$ and $(1,4)+(3,3)$ predict 53 and 55. Permitting a zero first index would require the undefined graph $G_{0,0}$.

## Finite lemma

The values of $D$ are as follows, in increasing consecutive order of $j$ within each interval. The proof is by integer certificates. The verifier [check.py](check.py) reconstructs the graphs and checks [all the certificates](cert/) without using the generator.

| $i$ | $j$ | $D(i,j)$ |
|---|---|---|
| 1 | 1–8 | 9, 14, 19, 25, 31, 37, 43, 49 |
| 2 | 2–8 | 19, 24, 28, 34, 39, 45, 51 |
| 2 | 10 | 63 |
| 3 | 3–10 | 29, 34, 38, 43, 48, 54, 59, 65 |
| 4 | 4–13 | 39, 44, 48, 52, 58, 63, 68, 74, 79, 85 |
| 5 | 5–16 | 49, 54, 58, 62, 67, 72, 77, 82, 88, 94, 99, 105 |

In this table only, let $P$ be the largest distance between two vertices each on a pentagon, and $E$ the largest distance with at least one endpoint on a pentagon. The checker also establishes

$$
P=E=\max(6i+4j,2i+6j)-1+\mathbf 1_{j=2i}.
$$

In particular, $P=E=42$ for $G_{3,6}$ although $D=43$. In the ordering defined below, vertices 1 and 700 have distance 43 and neither lies on a pentagon. Thus the value 42 in the caption to Figure 4 can be achieved under a restriction on endpoints. It is incorrect as the graph diameter defined on p. 673. No claim about the length or minimality of the particular drawn path is needed.

## Proof of the finite lemma

### Matching the graph to the source

The vertices for distance are the vertices of the honeycomb on the surface. The paper calls the face centres *nodes*. Take the lattice of nodes with basis $e_1,e_2$ of unit vectors at $60^\circ$, ordered counterclockwise. Its elementary equilateral triangles are dual to the honeycomb vertices. Adjacent triangles, sharing a unit side, correspond to one step in the fullerene. This follows by joining the centres of the three hexagons meeting at a vertex and observing that the two hexagons at an edge are just the two common centres. The same local construction at a pentagon uses five triangles in its star.

In this basis the oriented coarse triangle has corners
$$
0,\quad p=(i,j),\quad q=(-j,i+j).
$$
Indeed $q$ is the $60^\circ$ rotation of $p$. In Figure 3 on p. 674, for instance, the dashed trip from $b$ to $c$ first goes down-right, then up-right. The included angle at the bend is $120^\circ$ between the backward and forward rays, so the two forward steps make $60^\circ$. This also follows from Corollary 1. Each coarse triangle has the area of $N=i^2+ij+j^2$ unit triangles, since $\det(p,q)=N$. Taking $120^\circ$ between the two *forward* vectors would give $i^2-ij+j^2$ instead, incompatible with the figure and the order in Corollary 1. Mirroring the entire construction preserves distances.

For clarity, the oriented coarse faces used by the verifier have poles $0,11$ and rings $U_k=1+(k\bmod5)$ and $L_k=6+(k\bmod5)$. In order for $k=0,\ldots,4$ the four faces are

$$
(0,U_k,U_{k+1}),\quad (U_{k+1},U_k,L_k),\quad
(U_{k+1},L_k,L_{k+1}),\quad (11,L_{k+1},L_k).
$$

These are the two five-triangle caps and the alternating ten-triangle belt of the icosahedron. Each shared edge has opposite orientations. All charts use the same handedness of the lattice. Specifically, if $(a,b,c)$ has corners $0,p,q$ and $(d,c,b)$ is across $bc$, then its developed corners are $p+q,q,p$. The change of frame is a half-turn about $(p+q)/2$. Cyclically changing the first corner of a face uses a $120^\circ$ turn about its centre. Both maps preserve the unit triangular tessellation, since their linear parts are lattice rotations and their translations are lattice vectors. Thus in the interiors of faces and across every open seam the meshes agree. At a coarse corner the five wedges give angle $300^\circ$ and holonomy a lattice rotation of $60^\circ$ up to sign. The star there has five unit triangles. This is the identification of the repeated pentagon centres in Figure 3. In particular no decision about how to glue a staircase approximation to a slanted side is required.

### Why two-face patches suffice

A unit triangle in the plane subtends at most $60^\circ$ at any lattice point. At one of its vertices this is immediate. Otherwise all three distances to its vertices are at least 1. Any pair of vertices at distances $r,s$ has angle with cosine $(r^2+s^2-1)/(2rs)\ge 1/2$ since $(r-s)^2+rs\ge1$. The triangle is convex and the viewing point is outside it, so its extreme rays go to vertices. No other lattice point is on or inside a unit triangle.

Consequently the interior of one unit triangle cannot meet two sides of the same coarse face. Viewed from their common corner it would subtend strictly more than $60^\circ$. Starting with any interior portion in a coarse face, either the whole closed triangle fits there, or it continues across just one side and cannot cross a second side in the adjacent face either. In fact, once the seam meets the interior, the closed unit triangle cannot even touch another coarse side away from the seam's endpoints. A ray to such a contact and a ray through an interior seam point would be $60^\circ$ apart at their common coarse corner, with room to extend the angle on the interior side. A coarse corner can occur only as a unit vertex. This proves that every atom of the dual construction is represented in a closed two-face rhombus. Conversely every elementary triangle contained in such a rhombus is a genuine element of the mesh by the chart agreement. The flat patches give a triangulation of the sphere, with no extra links along cuts.

### Integer implementation

In the rhombus just described, write a lattice point $(x,y)$ as $(u p+v q)/N$, so
$$u=(i+j)x+jy,\qquad v=iy-jx.$$
The bounds are $0\le u,v\le N$. The box $-j\le x\le i$, $0\le y\le i+2j$ contains the four corners, hence the whole rhombus. On the $abc$ side its barycentric numerators at $a,b,c$ are $(N-u-v,u,v)$. On the other side they are $(u+v-N,N-u,N-v)$ at $d,c,b$. Store just the positive entries, each with its global corner label. This identifies points exactly, since a point in the relative interior of a simplex has unique positive barycentrics on that simplex. In particular on $bc$ the two lists agree.

For each grid point $X$, enumerate $X,X+\epsilon e_1,X+\epsilon e_2$ for $\epsilon=\pm1$ whenever all three belong to the grid. These are precisely the two orientations of elementary triangle. Deduplicate by the unordered triple of global node keys. Two distinct unit cells cannot have identical triples here. For a cell inside one coarse face the union of the supports recovers that face (the cell has positive area). For a cell crossing a seam there must be a vertex strictly on each side of the seam. By the preceding angle argument, each such vertex is internal to its coarse face and has all three weights positive there. The union of supports is therefore the four corners of the patch. They determine the common edge since the opposite corners are nonadjacent in the icosahedron. This last fact also follows by looking at the five neighbours of one endpoint of the common edge, which form a chordless cycle. In either case the three points specify a unique triangle. For a link whose interior crosses a seam, the same angle bound applies to the segment, so its endpoints likewise lie inside the two faces. Otherwise the link lies in a single closed face. Three labels identify that face, and two labels give a segment on their common edge. The implementation groups the cells by their unordered pairs of nodes and connects the two cells in each group.

The checker verifies $20N$ cells, $30N$ links, $10N+2$ nodes, two cells per link, cubic adjacency, the 12 five-cycles at precisely the coarse corners, and six-cycles at all other nodes. Connectivity follows from the distance checks below. For completeness, deleting any one dual vertex leaves a connected graph. The three neighbours of its triangle are joined pairwise by detours around its corners in the incident cycles. After a first deletion, the same argument works for a second triangle. If it shares at most one corner with the first, at most one of the three detours is lost and the surviving ones connect its neighbours. If they share a side, its two remaining neighbours are joined around the opposite corner. Replacing path segments through the deleted vertex by these detours proves 3-connectivity. Together with the embedding this verifies the fullerene conditions.

### Labels and symmetry checks

Cell indices start at zero. Sort by coarse face number, then lexicographically by the three barycentric numerators of the centroid in face order, with denominator $3N$. For a centroid on an oriented side $bc$, assign it to the face $(a,b,c)$ if its weight at $b$ is larger than at $c$, and to the reverse side otherwise. Equality is impossible. A midpoint has lattice coordinates in $\tfrac12\mathbb Z^2$, whereas a unit centroid has fractional coordinates $(1/3,1/3)$ or $(2/3,2/3)$. This convention concerns the serialization only. The graph is constructed from the node triples. The checker tests for consistent, distinct indices.

Each compressed JSON file contains the parameters, a diameter, and pairs of a root $s$ and a hex string giving one unsigned byte $d(x)$ per cell in order. For each root, require $d(s)=0$ and
$$d(x)=1+\min_{y\sim x}d(y)\qquad(x\ne s).$$
The checker also checks the minimum at neighbours of $s$ is 1. Strict descent gives a path of length $d(x)$ to the unique zero. In the other direction, $d(x)\le 1+d(y)$ on every directed edge, including those starting at $s$. Telescoping along any path to $s$ proves optimality. Thus even the lower bounds refer to the entire graph. A shortest walk is a path in the paper's sense since any repetition or chord would shorten it.

The verifier sends the first oriented face to each oriented face with each possible starting corner, propagating labels by the third vertex of oriented edges. It checks for a permutation of the 12 corners and looks up the image of **every** unit cell after relabelling its nodes. Each such map is injective, hence bijective on the finite set of cells. Sharing a pair of nodes is preserved in both directions, so the maps are graph automorphisms. They also preserve pentagon incidence. The verifier checks that the images of the supplied roots cover all cells. Hence the maximum label over all rows is the diameter. Restricting roots, or roots and targets, to cells containing a coarse corner gives $E$ and $P$ respectively.

The verification commands in [README.md](README.md) complete the finite lemma and the proof. The independent Lean development uses direct centroid steps and verifies its own automorphisms and distance bounds. Its precise scope is given in [faithfulness.md](lean/faithfulness.md).
