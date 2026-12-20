# The sharp domination gap for catacondensed hexagonal systems

## 1. Result and proof strategy

A hexagonal system is a finite 2-connected plane graph whose bounded faces are congruent regular hexagons. It is catacondensed if all vertices are on the exterior face. Let $n$ count bounded faces (cells) and $b$ count cells with three adjacent cells. A dominating set meets every closed neighborhood. Write $\gamma$ for the minimum size of a dominating set and $i$ for the minimum when the set must also be independent. These are the conventions of [Almalki and Kaemawichanurat, Mathematics 10 (2022), 67](https://www.mdpi.com/2227-7390/10/1/67).

**Theorem.** For each $n\ge1$ the maximum over all such catacondensed systems is
\[
 \boxed{\displaystyle\max_H\big(i(H)-\gamma(H)\big)
     =\left\lfloor\frac{n-1}{7}\right\rfloor.}
\]
In fact, writing $\Delta=i-\gamma$, we have both
\[
 7\Delta\le n-1,\qquad 8\Delta+3b\le 2(n-1).                      \tag{1}
\]
For $n=7r+1$ the largest possible $b$ among maximizers is exactly $2r$. For $n=7r+1+d$, $0\le d<7$, there are maximizers with $b=0$ and with $b=2r$, both having
\[
 (\gamma,i)=(8r+d+2,\,9r+d+2).
\]

The chain lower bound and the use of a shared-edge cost vector come from [the base proof, §§4, 6–8](base/proof.md). The new step is a two-child recurrence. At a branching cell, *all four* new vertices pass to children, two to each child. New independent cost vectors arise. After grouping them, just 88 pairs of states suffice. Two tables of integers on these pairs prove (1) by cancellation over the cell tree. The proof includes all the finite data, with [a short checker](check.py) and [a separate Lean proof](lean/). The census in §7 is independent of the deduction of (1).

## 2. Reduction to ordered trees

Use the axial basis at angles $0^\circ$ and $60^\circ$ in units of the distance between centers of adjacent cells. In counterclockwise order the step vectors are
\[
 d_0=(1,0),\ d_1=(0,1),\ d_2=(-1,1),\
 d_3=(-1,0),\ d_4=(0,-1),\ d_5=(1,-1).
\]
The squared norm of $(u,v)$ is $u^2+uv+v^2$. The six corners of the cell at $w$ are $w+(d_{j-1}+d_j)/3$, with indices modulo six.

By 2-connectivity the exterior boundary is a simple cycle. The closed disk inside is tiled by the bounded faces. Their side adjacency is connected, as can be seen by joining interior points in the disk by curves that miss vertices and cross edges transversely. Propagating across sides places every face in the regular hexagonal tiling. Distinct tiling cells that meet share a side. With $v$ vertices, the exterior boundary has $v$ edges, and Euler's formula gives $v+n-1$ edges altogether. Thus $n-1$ edges are shared between cells, making the adjacency graph of the cells a tree. Also $6n=v+2(n-1)$.

Conversely, a nonempty finite set of tiles whose full side adjacency is a tree gives a catacondensed system. Remove a leaf and induct. Reattachment replaces one perimeter edge by a five-edge detour with four new vertices while retaining the original edge. There is no other contact. This preserves a simple cycle through all vertices and adds just one bounded face. This argument also describes the only identifications of vertices used in the recurrence.

Shared sides of a given cell are pairwise disjoint. Two consecutive shared sides would give a triple meeting. For $n\ge2$ root at a leaf, and mark as its incoming side the side opposite its unique shared side. For a single cell mark any side. For every other cell the incoming side is the side shared with its parent. Label the cycle in order
\[
                       (x,a,b,c,d,y)
\]
with incoming side $xy$. Choose an order on the incoming pair at the root and propagate it by the following rules. We use prefix notation, so a unary letter precedes its child and a binary letter precedes its two children in order.

| Letter | Children, with ordered incoming pairs |
|:--:|:--|
| $E$ | none |
| $A$ | $(a,b)$ |
| $S$ | $(b,c)$ |
| $R$ | $(c,d)$ |
| $F$ | $(a,b)$ and $(c,d)$ |

These are all possibilities, since the exit sides are disjoint from $xy$ and from each other. Choosing $x$ as the upper western endpoint for an eastward entry gives turns $+60^\circ,0,-60^\circ$ for $A,S,R$ relative to the current direction. The propagated order gives this same convention on both children. In $F$ the first exit turns by $+60^\circ$. Except for the singleton, the whole code is $S t$ with $|t|=n-1$, and exactly $b$ occurrences of $F$ in $t$.

For the upper bound we may allow any such formal tree of glued hexagons. The gluing uses four fresh vertices per cell after the two initial endpoints. A word with accidental contacts in the plane still defines a formal gluing. For lower bounds we will explicitly verify that no such contacts arise.

## 3. Exact costs at a cut

Use a mode $m$ equal to ordinary or independent. At the incoming edge the states, in the order used for all vectors, are
\[
                 uu,\ uc,\ cu,\ cc,\ xc,\ cx,\ xx .
\]
Here the tag $x$ means selected, $c$ means unselected and already covered, and $u$ means unselected and still needing coverage. Count coverage along the incoming edge itself. In independent mode omit $xx$. The cost vector $V_m(t)$ gives, in each state, the minimum number of **fresh** selections in $t$. All its fresh vertices and any uncovered entering endpoints must receive coverage. Independent mode prohibits a selected edge inside the piece. Constraints entirely on the parent side have already been checked.

In one cell choose any subset $J$ of $\{a,b,c,d\}$. Add the selected entering endpoints to make $W$. In independent mode reject $W$ containing both ends of a cycle edge. Mark $W$, all its neighbors on this cycle and the entering endpoints tagged $c$. Reject the choice if any unmarked vertex is outside the exit pairs. On each exit give a vertex tag $x$ if selected, $c$ if otherwise marked and $u$ otherwise. Denoting the resulting child states by $s_j$, minimize
\[
                  |J|+\sum_j V_m(t_j)_{s_j}                         \tag{2}
\]
over the remaining choices in each entering state.

Each child meets the rest only at its entering pair and edge. The two child pieces in $F$ have disjoint vertices. The cycle test has already accounted for edges between the two exit pairs, in particular $bc$. Once $W$ is fixed, each child can be solved independently. Conversely, local and child solutions consistent on the two-bit selections glue and cover every vertex required. Every fresh selection is charged once, at its first appearance. These facts prove (2) in both directions by induction. The check below also shows finiteness in all the states used.

Write
\[
 B_m(t)=\min\{V_m(t)_{cc},V_m(t)_{xc},V_m(t)_{cx}\},\qquad
 v_m(t)=V_m(t)-B_m(t)\mathbf 1 .
\]
The child constants simply add in (2). Applying (2) to the child **normalized** vectors gives a row $w$, whose minimum on $cc,xc,cx$ we call the charge $e_m$. Hence
\[
 B_m(t)=\sum_j B_m(t_j)+e_m,\qquad v_m(t)=w-e_m\mathbf 1.             \tag{3}
\]
At $E$ the row $w$ is $(2,2,2,2,1,1,1)$ in ordinary mode and $(2,2,2,2,1,1)$ in independent mode. Its charge is one and its state label below is $0$ in both modes.

To close at the root there are no previously chosen neighbors off the root cell. The extra cost over $B_m$ is
\[
 f(v)=\min\{v_{uu},1+v_{xc},1+v_{cx},2+v_{xx}\},                   \tag{4}
\]
again omitting the last term for independence. This counts the two initial endpoints exactly once.

## 4. Finite certificate

The next display gives two transition tables (ordinary, independent), then two potentials $p,q$. Each transition table has one row per state label. At the right are all normalized vectors assigned to the label. Digits give individual coordinates, with the final dash denoting $-1$. Labels are case-sensitive. A transition entry consists of a **destination label followed by its charge**. Thus `01` is label $0$ with charge $1$. The first three columns are for a unary cell given the child's row. After the vertical bar are the $F$ transitions with **first child in the row and second child in the column**. In the two potential tables the row is ordinary and the column independent.

~~~text
     A  S  R | 0  A  B  C  T  L  R  D   profiles
0   A1 01 B1 | C2 C2 R2 R1 C2 D1 A1 A1  1111000 2111000
A   A1 B1 C2 | L2 L2 D2 D1 L2 D1 A1 A1  1111100 2211100
B   C2 A1 B1 | C2 C2 R2 R1 C2 C2 A1 C2  1111010 2121010
C   L1 T1 R1 | L1 L1 D1 D0 L1 L1 A0 L1  0000000
T   A1 D1 B1 | C2 C2 R2 R1 C2 R1 A1 A1  111100-
L   01 01 D1 | B1 B1 B1 B0 B1 D1 T1 01  1100000
R   D1 01 01 | D1 C2 D1 R1 L1 D1 D1 D1  1010000
D   01 01 01 | B1 C2 B1 R1 B1 D1 01 01  1110000 2110000

     A  S  R | 0  A  B  C  L  R  D  a  b  l  r   profiles
0   A1 01 B1 | C2 C2 R2 R1 D1 A1 A1 C2 R2 D1 A1  111100 211100
A   a1 b1 C2 | L2 L2 D2 D1 D1 a1 a1 L2 D2 D1 a1  111110 111120
B   C2 a1 b1 | C2 C2 R2 R1 C2 A1 C2 C2 R2 R2 A1  111101 111102
C   L1 01 R1 | L1 L1 D1 D0 L1 a0 L1 l1 D1 D1 a0  000000 000001 000010 000011
L   01 01 D1 | B1 B1 b1 b0 D1 01 01 B1 b1 D1 01  110000 220000
R   D1 01 01 | D1 C2 D1 R1 D1 D1 D1 C2 D1 D1 A1  101000 202000
D   01 01 01 | B1 C2 b1 R1 D1 01 01 C2 b1 D1 A1  111000 211000 212000 221000 312000 313000 321000 322000 331000 422000 423000 432000
a   a1 b1 C2 | L2 L2 D2 D1 D1 a1 a1 L2 02 D1 a1  221110 331110
b   C2 a1 b1 | C2 C2 R2 r1 C2 A1 C2 C2 R2 R2 A1  212101 313101
l   B1 A1 D1 | B1 B1 b1 b0 B1 01 B1 B1 b1 b1 01  110001 220001
r   D1 B1 A1 | D1 L2 D1 D1 D1 D1 D1 L2 D1 D1 a1  101010 202010

     0  A  B  C  L  R  D  a  b  l  r
0    1  6  6  4  4  4  5  7  7 15 15
A    1  2  7  0  1  5  5  3  8 12  7
B    1  7  2  0  5  1  5  8  3  7 12
C   13  9  9  3  8  8  9 15 15 11 11
T    4 12 12 12 12 12 13 10 10 19 19
L    9 13 10  3  4  8  9 10 15  7 16
R    9 10 13  3  8  4  9 15 10 16  7
D    5 10 10  3  4  4  5 11 11 11 11

     0  A  B  C  L  R  D  a  b  l  r
0    2  9  9  3  5  5  5 11 11 13 13
A    2  4  8  0  2  2  4  6 10 10  8
B    2  8  4  0  2  2  4 10  6  8 10
C   11 11 11  3  9  9 11 17 17 13 13
T    5 13 13  9 10 10 11 13 13 18 18
L   10 11 10  3  4  8  8 12 16  8 16
R   10 10 11  3  8  4  8 16 12 16  8
D    7  9  9  3  3  3  5 11 11 11 11
~~~

Here are complete replication rules for the finite calculation. They suffice without the discovery algorithm.

1. In each mode build a dictionary from every displayed vector to its row label. For $E$ use the empty child list, for each unary letter use every vector and for $F$ use every **ordered** pair of vectors. Compute $w$ by (2) using the marking rule of §3 and the 16 fresh subsets. Subtract its charge as in (3). Look up the result in the dictionary. In each case this succeeds, and the resulting label and charge are exactly the displayed entry for the child labels (or $0,1$ for $E$). The counts of these vector checks are $2$, $3(12+34)=138$ and $12^2+34^2=1300$. Thus grouping cannot lose a distinction needed by a later transition.
2. Evaluate (4) on each of the 46 vectors. It is $0$ on label $C$ and $1$ on every other label. In particular the $S$ column always charges one and never ends at $C$. Closing $S t$ therefore gives $B_m(t)+2$.
3. Let $P_j$ be child pairs of labels, $P$ the resulting pair and $\delta=e_i-e_\gamma$ the difference between the two charges. Run the following two tests on the tables.

~~~text
for z in E,A,S,R,F:
    for children in all ordered tuples of arity(z) from the 88 pairs:
        (a,g) = ordinary transition on the ordinary components
        (b,h) = independent transition on the independent components
        check 7*(h-g) + p[a,b] <= 1 + sum(p[child] for child in children)
        check 8*(h-g) + 3*[z=F] + q[a,b] <= 2 + sum(q[child] for child in children)
~~~

The brackets around $z=F$ give the indicator. Both tests hold in all $1+3\cdot88+88^2=8009$ cases. All entries of $p$ and $q$ are nonnegative.

For example, $F(E,E)$ has normalized children with first four entries one and all remaining entries zero. Each exit pair either costs at least one fresh selection or contributes one from the child vector. Selecting $a,d$ achieves two when neither entering endpoint is selected. Use $b,d$ if only $x$ is selected, $a,c$ if only $y$ is selected and $b,c$ in ordinary mode for $xx$. Thus both charges are two and both destinations are $C$. For an example where a branch **increases** the gap, take child pairs $(0,0),(D,0)$. The destinations are $A,C$ and the charges $1,2$. The two potential tests read $7+0\le1+1+5$ and $8+3+0\le2+2+7$, both tight.

[check.py](check.py) checks the display against [certificate.json](certificate.json) and performs these tests by direct subset enumeration. The Lean checks use the choice bits directly, proving lower bounds on every admissible choice and exhibiting an attaining choice in each row. The proof requires only closure and the inequalities. For context, to find a potential one can start at the tip and relax the two inequalities above as upper bounds on the parent entry. Equivalently one minimizes a weighted sum over trees for each output pair. No assumption about termination of that search enters the proof.

## 5. Cancellation and the upper bounds

Let $t$ be the subtree after removing the root leaf, so the whole system has code $S t$. Sum each test in §4 over all cells of $t$. Every nonroot pair appears once on each side. By (3), $\sum\delta=B_i(t)-B_\gamma(t)$, which equals the actual gap because the same two units are added on closing $S t$. We obtain
\[
 7\Delta+p(P_t)\le |t|,\qquad
 8\Delta+3b+q(P_t)\le 2|t|.
\]
Since $|t|=n-1$, dropping the two nonnegative remainders gives (1). For $n=1$ two opposite vertices dominate independently, one vertex cannot dominate, and $b=0$. This proves the upper bounds at all sizes.

One can also close an arbitrary formal tree directly. The printed $p$ satisfies
$p(a,b)\ge1+7(f(b)-f(a))$ in all 88 positions, with $f$ interpreted by label as in §4. Summing the first test on the entire tree and applying (4) proves the first bound in this convention as well. The distinction matters for counting branches, since an $F$ at a free root would have degree two. The second bound uses the leaf convention.

## 6. Attainment

### Chains

Use the whole code
\[
                     (SARSSAR)^r\,S^d E,
       \qquad n=7r+d+1,\quad 0\le d<7.
\]
The first $S$, if present, denotes the initial leaf with the marked free side. This is the chain construction of [the base proof, §8](base/proof.md) with that leaf included in the notation. Starting east, the steps stay in $d_0,d_1$. Each projects at least $1/2$ along $d_0$, so there is no unintended contact three or more steps apart. Two successive steps sum to a vector of length at least $\sqrt3$.

Compute from the tip inward. Each of the $d$ straights adds one in both modes and leaves label $0$. The seven operations per block are applied in order $R,A,S,S,R,A,S$. Here are the destinations with charges.

~~~text
ordinary, starting 0 or B    B1 C2 T1 D1 01 A1 B1
independent, starting 0      B1 C2 01 01 B1 C2 01
~~~

The tip costs one and final closure costs one. The block thus adds eight and nine respectively, giving the claimed optima and the maximum gap.

### Branching

A quick way to get a tie with a single branch for any $r\ge1$ is to move the $d$ padding straights to the **front**. This preserves both optima since $S$ interchanges ordinary $A,B$ and fixes independent $0$, all at charge one. Replace the last $ARE$ by $FEE$. The two three-cell pieces give pair $(C,C)$ with both constants four, so substitution preserves both optima. The new exits, relative to an eastward entry, have directions $d_1,d_5$. Their ends are $\sqrt3$ apart. Every earlier step is $d_0$ or $d_1$, and each new step still projects at least $1/2$ onto $d_0$. For two steps ending in a new exit the immediately preceding step is $d_0$, so their length is $\sqrt3$.

For the full branching assertion, define two ways to add a side leaf to a continuing path,
\[
                  X(t)=F(t,E),\qquad Y(t)=F(E,t).
\]
Here $X$ turns the continuation counterclockwise and $Y$ clockwise. Use $r$ alternating blocks
\[
                  SXSSX,\qquad SYSSY,
\]
starting with the first, followed by $E$ and preceded by $d$ padding straights. Each block has seven cells counting its two side leaves. For $r=0$ this is $S^d E$. At positive $r$ every $F$ has a parent and two children, giving $b=2r$.

The transition computation is as follows. Costs include the two extra tips of each block and exclude the continuing subtree.

| Block | Ordinary input | Ordinary output and cost | Independent input | Independent output and cost |
|:--|:--|:--|:--|:--|
| $SXSSX$ | $0$ or $B$ | $A,8$ | $0$ | $0,9$ |
| $SYSSY$ | $0$ or $A$ | $B,8$ | $0$ | $0,9$ |

For the first row apply $X,S,S,X,S$ from the continuing subtree outwards. In the ordinary table $X$ takes $0,B$ to $C$ with charge two plus the side tip, then the straights give $T,D$, then $X$ gives $B$ with charge one plus the side tip, and $S$ gives $A$. In the independent table the two straights after $C$ give $0,0$, so the second $X$ again gives $C$ with charge two plus the side tip. The second row follows by reflection. The inputs are therefore correct successively from the innermost block out. The initial padding costs one per cell in both modes, and closure costs one. This proves the two optima provided the embedding is valid.

**Embedding check.** For an $X$ block the spine positions, including the start of the next block or the final $E$, are
\[
 (0,0),(1,0),(1,1),(1,2),(1,3),(0,4).
\]
The side leaves are $(2,-1),(2,3)$, attached to $(1,0),(1,3)$ respectively. A $Y$ block is the reflection $(u,v)\mapsto(-u,u+v)$ of this list, with origin translated to the preceding endpoint. This reflection fixes $d_1$ and takes $d_0$ to $d_2$, the direction at the end of the first block. Repetition thus gives exactly the required turns. Within the displayed eight sites, the only pairs of squared distance one are the five spine links and the two leaf attachments, by $u^2+uv+v^2$ applied to differences.

Projection onto $d_1$ is $u/2+v$ and ranges from 0 to 4 on a block, increasing by 4 per block. Nonconsecutive blocks cannot meet. For consecutive blocks the common endpoint is intentional. Excluding that endpoint, the only possible cross contacts by projection are between sites of projection at least 3 on the old block and at most 1 relative to the new one. At an $X,Y$ junction these are
\[
 \{(1,3),(2,3)\}\quad\text{and}\quad\{(-1,5),(-2,5)\}.
\]
Their first coordinates differ by at least two. The other junction is the reflected case. The preceding padding occupies $(-j,0)$, $1\le j\le d$. Apart from the first origin, every site in the first block has first coordinate at least one or is $(0,4)$, and later blocks are separated by projection. This verifies the tiling tree without accidental contacts.

For $d=0$ a maximizer has $\Delta=r$, so the second bound in (1) gives $3b\le14r-8r=6r$. The alternating construction attains $b=2r$.

## 7. Certified lattice census

[census.txt](census.txt) gives counts by $n,b,\gamma,i$, one example per nonempty bin, all gap-two codes through 15, and the numbers of distinct leaf-rooted, oriented words for sizes 2 through 15. These counts use lattice symmetries including reflections. The last column below counts branched systems with *any* positive gap.

| $n$ | Total | $\Delta=0$ | $\Delta=1$ | $\Delta=2$ | Branched, $\Delta>0$ |
|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 0 | 0 | 0 |
| 2 | 1 | 1 | 0 | 0 | 0 |
| 3 | 2 | 2 | 0 | 0 | 0 |
| 4 | 5 | 5 | 0 | 0 | 0 |
| 5 | 12 | 12 | 0 | 0 | 0 |
| 6 | 36 | 36 | 0 | 0 | 0 |
| 7 | 118 | 118 | 0 | 0 | 0 |
| 8 | 411 | 407 | 4 | 0 | 2 |
| 9 | 1489 | 1474 | 15 | 0 | 9 |
| 10 | 5572 | 5499 | 73 | 0 | 47 |
| 11 | 21115 | 20858 | 257 | 0 | 183 |
| 12 | 81121 | 80077 | 1044 | 0 | 801 |
| 13 | 314075 | 309572 | 4503 | 0 | 3713 |
| 14 | 1224528 | 1203929 | 20599 | 0 | 17915 |
| 15 | 4799205 | 4707057 | 92127 | 21 | 83385 |

All 21 gap-two classes have $(\gamma,i)=(18,20)$. Their counts for $b=0,1,2,3,4$ are respectively $3,6,8,3,1$.

### Completeness of the computation

The following is the algorithm of [census.cpp](census.cpp).

1. Count the singleton separately. For larger systems choose a leaf and place it at the origin with its neighbor east, giving initial letter $S$. Maintain pending sites with incoming directions in preorder. At each step take the next site. It must be unoccupied with exactly one occupied neighbor, necessarily its parent. Try $E,A,S,R,F$, pushing the corresponding child sites from §2 in preorder. Prune only when the number already placed plus those pending would exceed 15. When no site is pending, visit the word. The occupancy array is centered in a square of side 35, enough for every length-14 path and its neighbors. A rejected extra contact can never disappear later. Conversely, reading any actual tree in this order passes the tests since every vertex after the first has just its parent among earlier neighbors. Thus there are neither omissions nor duplicates of **words**.
2. For each complete word, read its sites again from each possible leaf with both choices of orientation. In a rereading from direction $j$, inspect the sites in directions $j+\epsilon,j,j-\epsilon$ for $\epsilon=1,-1$. Their occupation determines the symbol and the order of the recursive calls uniquely. Keep the given word if it is lexicographically least under $E<A<S<R<F$. Indeed one can move the chosen directed initial edge to the fixed one by translation and rotation. The remaining freedom is reflection across it. These rereadings are precisely all normalized words in the orbit. A word reconstructs unique sites, so ties give a single word, already visited only once.
3. As a check on orbit sizes, the number of distinct readings of a representative is twice the number of leaves divided by the number of ties. The group of symmetries preserving that shape acts freely on leaf and orientation choices, since a fixed directed edge and orientation fix a lattice motion. Two choices give the same reading exactly when they differ by such a symmetry. Sum these orbit sizes and check against the number of complete words before taking representatives, at every size. At 15 the sum is 36,478,037.
4. A tree of order at least two with degrees at most three has $b+2$ leaves by the degree sum. Evaluate each kept word in reverse order by pushing tip states and replacing child entries by (3), respecting the order at $F$. Add (4) and accumulate the bin. The input tables for this pass are the ones independently checked in §4. [check.py](check.py) requires the whole census file to match the regenerated output and checks the printed summary.

### Independent graph check

[crosscheck.py](crosscheck.py) uses the read-only routines of [the base work](base/discovery/small.py) for a second enumeration and for direct graph optimization. Through size 10 it starts with the singleton, adds every site with exactly one occupied neighbor, and identifies copies by the minimum of all twelve translated lattice images. Leaf deletion proves completeness. It also decodes the example of every nonempty bin through 15 and all 21 gap-two representatives, checking distinctness of those 21 modulo lattice symmetry.

From the integer corners of §2 [the graph routine](base/check_witness.py) builds actual vertex adjacencies. For each vertex $v$ make a factor on the bits in its closed neighborhood. Require at least one chosen vertex there, and in independent mode forbid choosing $v$ together with a neighbor. Charge the bit of $v$. Eliminate a bit by replacing all factors containing it by the minimum of their sum over the two bit values, retaining a witness. This preserves the minimum for every fixed assignment to the other bits. Iteration gives both graph optima. The returned sets are also checked for domination and independence. The second enumeration agrees bin by bin through 10. Neither procedure needs a graph isomorphism assumption relating noncongruent lattice shapes.

## 8. Formal scope

[The Lean notes](lean/README.md) give the exact theorem names, the correspondence with the labels and the normalization used to avoid negative costs. In particular, `HexTree.graphBound` and `HexTree.graphChain` refer to graph domination on an arbitrary finite vertex type with an explicit drawing in the recursive model. `HexTree.branchBound` and `HexTree.graphComb` cover the stronger bound and the unpadded alternating construction. The paper proof supplies the geometric realization of the drawings, including the universal reduction in §2. No verified enumeration is needed to infer the infinite theorem. The census itself is checked by the separate programs above.
