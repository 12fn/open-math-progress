# Sixteen points strictly shattered by tetrahedra

## Theorem

There is a set $X$ of 16 integer points in $\mathbb R^3$ such that for every
$Y\subseteq X$ there are four affinely independent points $v_1,\ldots,v_4$
with
```math
T=\operatorname{conv}\{v_1,v_2,v_3,v_4\},\qquad
Y\cup\{0\}\subseteq\operatorname{int}T,\qquad
X\cap T=Y .
```
The vertices may be taken rational. Consequently the VC dimension of
bounded full-dimensional tetrahedra is **16**, even with the extra
requirement that the origin be interior. In particular the first 15 points
alone answer the question in item 4.

The upper bound is due to [Dobkin and Gunopulos, Lemma 6 and its
discussion](https://www.cs.princeton.edu/research/techreps/262).
Their 14-point construction uses disjoint triangles on an icosahedron.
[Theorems 6 and 7 of Takács and Pataki](https://doi.org/10.1109/INES.2007.4283688)
explain that construction and the different role of an extra center point
when reversing the label orientation is permitted. Here **positive always
means inside**. We use the definitions in
[Kalmanovich and Kontorovich, §1 and §7](https://arxiv.org/pdf/2612.18511#page=25).

## The points and the entire certificate

The index set is written in hexadecimal. In the left block each row
gives a point. The right block is a separate table of 16 cases. It uses
the same column order $0,1,\ldots,9,\mathrm A,\ldots,\mathrm F$ for
the labels. A plus requires inclusion, a minus requires exclusion, and
each dot is free. The four triples are indices of points.

```text
    x   y   z       0123456789ABCDEF   triples
0  -9   5   4       ---...-.........   35B 48D 79A CEF
1   2 -10  -4       ---...+.........   3BF 45D 79A 8CE
2   3   3 -15       --+....-........   35B 48D 6CE 9AF
3  -7   1  -3       --+....+........   39F 45D 6BE 8AC
4   1  -8   4       -+-..-..........   34B 67F 8CE 9AD
5  -3  -7   3       -+-..+..........   3BF 48E 67C 9AD
6   3   7   6       -++.-...........   39F 5BE 67C 8AD
7   4  12  -9       -++.+...........   35B 6CE 79F 8AD
8  10  -7  -8       +-.--...........   29D 58E 6BF 7AC
9  -4   9  -7       ++.--...........   29D 5BE 67F 8AC
A   8   4 -14       +.--+...........   15D 6BF 79A 8CE
B  -1   2  10       +.+-+...........   15D 6BE 79F 8AC
C  10   7  -7       +--+............   45D 6BF 79A 8CE
D   3  -7 -11       +-++............   45D 6BE 79F 8AC
E   7   1   4       ++.+..-.........   279 45B 8AD CEF
F  -2  13  -2       ++.+..+.........   2AD 45B 79F 8CE
```

For example, the first two rows apply when $0,1,2$ are all to be excluded.
The sign at $6$ chooses between the two. The queried indices change with
earlier answers. This flexibility lets just four label decisions select
planes for the remaining twelve points.

### Integer checks

Here are precise tests for the table, with a short reproducible verification.
Write $p_i$ for its points. In any row and for each triple $abc$ form
the matrix $M$ with rows $p_a,p_b,p_c$. Require $\det M\ne0$. Use
```math
b_j=|\det M|,\qquad n_j=M^{-1}(b_j,b_j,b_j)^{\mathsf T}
```
for the corresponding plane $j$, identifying row and column triples by
their coordinates. Thus $n_j$ has integer entries by Cramer's rule. Write
$s_{ji}=b_j-n_j\cdot p_i$. The finite facts used below are the following.

1. The points are distinct. In every row the four triples are disjoint and
   their union is exactly the set of dots. Each $s_{ji}$ vanishes on the
   indicated triple. At a dot all three other slacks are positive. At a plus
   all four are positive. At a minus at least one is negative. There are no
   other incidences.
2. Form the matrix $H$ with rows $(n_j^{\mathsf T},1)$. For each $j$,
   replacing row $j$ by $(0,0,0,1)$ gives $H_j$ with
   $\det H_j\det H>0$.
3. Each pair of different rows prescribes opposite signs somewhere. Thus
   their label families are disjoint. Each row covers $2^{12}$ assignments,
   and $16\cdot2^{12}=2^{16}$, so they cover every assignment.

Run `python3 check.py` on [certificate.txt](certificate.txt). Its determinant
routine sums signed permutation products on matrices of order 3 and 4.
It checks the three items above with arbitrary-precision integers. For
clarity the whole verification can also be expressed in the following
pseudocode, with indices of columns starting at one.

```text
require 16 distinct points and 16 patterns
for each pattern:
    require four triples with 12 distinct indices, precisely the dots
    for j = 1,...,4:
        M = three rows selected by triple j
        d = det(M); require d != 0
        n[j,k] = sign(d) * det(M with column k replaced by ones), k = 1,2,3
        s[j,i] = abs(d) - dot(n[j],p[i]) for all i
        require s[j,i] == 0 exactly at the three indices of triple j
    require sign(min_j s[j,i]) agrees with the pattern (+, -, or zero for a dot)
    H = four rows (n[j],1)
    for j = 1,...,4:
        require det(H) * det(H with row j replaced by (0,0,0,1)) > 0
for each pair of patterns:
    require a column with a plus in one and a minus in the other
```

The [Lean proof](lean/faithfulness.md) separately checks sufficient integer
conditions in the kernel and covers the labels by a binary decision tree.

## Why the certificate works

**A boundedness criterion.** Item 2 implies $H$ is invertible and
$\lambda_j=\det H_j/\det H>0$. By Cramer's rule applied to $H^{\mathsf T}$,
```math
\sum_j \lambda_j n_j=0,\qquad \sum_j\lambda_j=1 .
```
The four normals span $\mathbb R^3$, since adjoining a column of ones
raises rank by at most one. The following argument applies to any such
spanning normals with a positive dependence and any $b_j>0$.
Put $S=\sum_j\lambda_j b_j>0$. The affine map
```math
x\longmapsto \big(\lambda_j (b_j-n_j\cdot x)/S\big)_{j=1}^4
```
is injective by spanning. Its image lies in $\sum_j u_j=1$ by the
dependence and fills that hyperplane since both have dimension three.
Consequently it identifies the intersection $n_j\cdot x\le b_j$ with
the standard closed simplex in that hyperplane. The four inverse images of
the coordinate vectors are affinely independent, and their convex hull is
the intersection. This proves boundedness and full dimension. All strict
inequalities imply interior membership by continuity. In particular the
origin is strictly inside.

**Free labels.** Take any labeling and its row from item 3. Assign
$e_i=-1$ at all desired positives and $e_i=1$ at all desired negatives.
For triple $abc$ of plane $j$ solve
```math
M d_j=(e_a,e_b,e_c)^{\mathsf T}.
```
This is possible over the rationals by nonsingularity. Replace $n_j$ by
$n_j(t)=n_j+t d_j$, leaving $b_j$ unchanged. At each point of that triple
the new slack is exactly $-t e_i$, which has the desired sign for $t>0$.
The other three slacks there were strictly positive. Every nonzero initial
slack retains its sign for sufficiently small $t$ by continuity. The same
is true of the four strict determinant products of item 2, since determinants
are polynomials in the entries. There are finitely many conditions, so one
sufficiently small positive rational $t$ works simultaneously.

The criterion now applies to the four perturbed planes. The positives are
strictly inside and every negative violates a strict bound in the exterior
direction. The origin stays strictly inside, even when all sample points
are negative. The simplex vertices are rational by inversion of rational
linear systems. This proves the lower bound for strict labelings. For a
subset of 15 points, extend any labeling to the sixteenth point arbitrarily.

## Independent direct computation

The preceding proof does not require choosing a numerical perturbation.
A different verification, `python3 direct.py`, constructs and checks all
65,536 witnesses, with no limit argument and no positive-dependence test.
It uses a separate implementation of the following formulas.

For each ordered triple of point vectors $u,v,w$ put $D=u\cdot(v\times w)$
and $K=10^9$. The checker requires $D\ne0$. Its actual inequality is
```math
\operatorname{sign}(D)\big[(K+e_u)(v\times w)+(K+e_v)(w\times u)
+(K+e_w)(u\times v)\big]\cdot x\le K|D|.
```
The notation $e_u$ denotes the sign assigned to the index of $u$.
The checker enumerates all eight choices per triple. It computes the exterior
indices directly from strict violations and rejects any zero slack anywhere
on the sample. For all $8^4$ choices per row it checks equality of the union
of the four exterior index sets to the requested negatives. It marks each
actual labeling in a Boolean table and requires that every entry be marked.

For each quadruple and each $j$, the checker intersects the three planes
other than $j$. For rows $a,b,c$ with right-hand sides $r,s,t$, the vertex is
```math
q_j=\frac{r(b\times c)+s(c\times a)+t(a\times b)}{a\cdot(b\times c)} .
```
This formula follows by dotting with each row. Writing the numerator as $U$
and denominator as $L$, the check $(b_jL-n_j\cdot U)L>0$ simultaneously
requires $L\ne0$ and strictly positive slack at plane $j$.

To see why this suffices, let $f_j$ be the four affine slacks. Then
$f_i(q_j)=0$ for $i\ne j$, and $f_j(q_j)>0$. Applying each $f_i$ to an
affine dependence shows that all coefficients vanish. Hence the $q_j$
are an affine basis. The functions $f_i/f_i(q_i)$ are its barycentric
coordinates because they take the coordinate values on that basis.
All four slacks are nonnegative exactly on the convex hull, proving the
required simplex assertion independently. Since every right-hand side is
positive, the origin again lies in the interior.

## Upper bound

Here is the planar-graph argument behind the published bound, for
completeness. We use the [four-colour theorem](https://www.sciencedirect.com/science/article/pii/S0095895697917500)
that every finite planar graph has a proper colouring with at most four
colours. Suppose 17 points
are shattered. Every point must be a vertex of their convex hull $P$,
since the other 16 may be kept while excluding it. The graph of $P$ is
planar. In dimension three one can project its boundary radially from
an interior point onto a sphere, then remove a point off the graph and
project to a plane. In dimension two the graph is a polygon, and a hull
of smaller dimension cannot have 17 vertices.

Every open halfspace containing at least two vertices contains the endpoints
of an edge. To see this, write it as $\ell(x)>c$. Perturb the functional
slightly to have distinct vertex values, keeping every vertex originally
outside the halfspace below every vertex originally inside. There is a
strict gap between those two finite groups if both are present, and one
can avoid the finitely many hyperplanes of ties. The two highest vertices
$u,v$, in that order, are in the original halfspace. Choose a functional
uniquely maximized at $v$, by strict separation of $v$ from the convex hull
of the remaining vertices. Interpolate linearly from the perturbed
functional to this last one. At some intermediate parameter $u$ and $v$
tie. Throughout the interpolation $v$ beats every vertex other than $u,v$,
since it does at both endpoints. Thus the maximizer face at the tie is
precisely the segment $[u,v]$, an edge.

By four-colourability one colour contains at least five vertices. Give
five of them the negative label and every other point the positive label.
A closed tetrahedron is the intersection of its four closed facet
halfspaces, as is also immediate from barycentric coordinates. Each of
their open exteriors contains only negative vertices of $P$, and hence
at most one vertex by the edge observation and independence of the colour
class. Four exteriors cannot cover the five negatives. This contradiction
rules out 17, and larger shattered sets would have a shattered 17-point
subset. Together with the construction this gives equality. $\square$
