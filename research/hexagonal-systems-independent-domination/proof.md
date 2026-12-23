# An eight-hexagon counterexample and sharp gaps on hexagonal chains

## 1. Statement and conventions

Almalki and Kaemawichanurat, [*Domination and Independent Domination in Hexagonal Systems*](https://doi.org/10.3390/math10010067), Mathematics **10** (2022), 67, [§5, Conjecture 2, p. 21](https://mdpi-res.com/d_attachment/mathematics/mathematics-10-00067/article_deploy/mathematics-10-00067.pdf#page=21), write

> Let $\mathcal F=\{H_1,H_2,B(8)\}$ and $H$ a catacondensed hexagonal system. If $H$ is $\mathcal F$-free, then $\gamma(H)=i(H)$.

Here freeness excludes induced copies (§1 of the paper). A dominating set meets every closed vertex neighborhood. The minima over all dominating sets and over those spanning no edge are $\gamma$ and $i$, respectively. A hexagonal system is a finite 2-connected plane graph with all bounded faces mutually congruent regular hexagons. It is catacondensed if all vertices lie on the exterior face. Write $n$ for the number of bounded faces (cells) and $\Delta=i-\gamma$.

**Results.** The conjecture is false. Sections 2–4 exhibit an eight-cell counterexample $K$ with $(\gamma,i)=(10,11)$ and give a short proof independent of the census. Section 5 certifies minimality by exhaustive computation. Up to lattice symmetry, the only strict gaps through size eight occur on $H_1,H_2,B(8),K$. Even chains (systems with cell adjacency a path) give counterexamples, starting at nine cells. For every $n\ge1$ we prove

```math
 \max_{\text{chains of size }n}\Delta=\left\lfloor\frac{n-1}{7}\right\rfloor,\qquad
 \max_{\mathcal F\text{-free chains of size }n}\Delta=\left\lfloor\frac{n-1}{8}\right\rfloor .
```

There are arbitrarily large chains with a strict gap and no proper hexagonal subsystem with a strict gap. Sections 6–9 prove these infinite statements.

## 2. Geometry and the example

Use axial coordinates, with unit basis vectors at angles $0^\circ,60^\circ$. Adjacent centers differ by one of
```math
 d_0=(1,0),\ d_1=(0,1),\ d_2=(-1,1),\
 d_3=(-1,0),\ d_4=(0,-1),\ d_5=(1,-1).
```
The vertices at center $p$, in cyclic order, are $p+(d_{j-1}+d_j)/3$ with indices modulo six. Take the union of the six sides of each cell. Every pair of distinct tiles that meet shares a side, since the three tiles at any tiling vertex are pairwise adjacent.

Take these centers for $K$, in order from cell 1 to cell 8,
```math
 (0,0),\ (1,0),\ (1,1),\ (2,1),\ (3,1),\ (4,1),\ (4,2),\ (5,0).
```
The first six form a path and the last two are both leaves on cell 6. This follows by subtracting the listed centers. Attaching a new hexagon along just one existing boundary edge replaces that edge on the perimeter by a five-edge path with four new vertices. This preserves a simple perimeter through every vertex, hence 2-connectivity, and adds just that bounded face. Thus $K$ is catacondensed and has 34 vertices and 41 edges. It has one branching cell.

Here is a labeling for checking the result by hand. Each row gives one cyclic boundary including the closing edge. The same labels index the corners in `eight.json`, given there in thirds of a basis unit.

~~~text
1      0   2   3   4   5   1
2      3   6   7   8   9   4
3      6  10  11  12  13   7
4     12  14  15  16  17  13
5     15  18  19  20  21  16
6     19  22  23  24  25  20
7     22  26  27  28  29  23
8     24  30  31  32  33  25
~~~

Reading neighbors in the rows gives the following dominating set $D$ and independent dominating set $I$.
```math
 D=\{0,4,7,11,15,16,22,25,28,31\},\qquad
 I=\{0,4,6,8,12,16,18,23,25,27,31\}.
```

## 3. Excluding the forbidden graphs

For a graph $G$ let $U_0$ be the vertices of degree at least three. For $j=0,1$ let $U_{j+1}$ be the vertices of $U_j$ with at least two neighbors in $U_j$. Each stage is invariant under isomorphism. Even under an injective edge-preserving map, every survivor maps to a survivor, by induction.

A chain of $n\ge2$ cells has $n-1$ disjoint shared edges. Their endpoints are precisely $U_0$. Write a word of length $n-2$ from the center path, using $A$ for a $60^\circ$ counterclockwise turn, $R$ for a $60^\circ$ clockwise turn, $S$ for straight. This omits the two terminal cells. In a straight cell the two shared edges are opposite, so there is no edge between their endpoint pairs. In an angular cell exactly one edge joins the pairs. Two successive opposite turns use different endpoints of their common shared edge for these joins.

In [Figure 30, p. 20](https://mdpi-res.com/d_attachment/mathematics/mathematics-10-00067/article_deploy/mathematics-10-00067.pdf#page=20), reading left to right and reflecting across a horizontal line, the step indices are $0,1,0,0,0,1,0$ and $0,1,0,0,0,5,0$. These give $ARSSAR$ and $ARSSRA$. Thus in both graphs the subgraph on $U_0$ is two six-vertex paths and one isolated edge. Each six-vertex path loses both endpoints at each round, leaving $|U_2|=4$.

For $B(8)$, use [pp. 17–18, Figures 25–27](https://mdpi-res.com/d_attachment/mathematics/mathematics-10-00067/article_deploy/mathematics-10-00067.pdf#page=18) with $S(3)$, truncating the long arm in Figure 26. The four horizontal centers are $(j,0)$ for $0\le j\le3$, with leaves $(-1,1),(0,-1),(3,1),(4,-1)$. Both branching cells have all six vertices of degree three. Both disjoint cycles survive both rounds, giving at least 12 vertices. This argument needs only the two disjoint branching cells.

In $K$, the subgraph on $U_0$ consists of the path $4,3,6,7,13,12$, the edge $15,16$ and the cycle of cell 6. Exactly 8 vertices survive. All four graphs have 34 vertices, so any induced embedding into $K$ would be an isomorphism. The unequal survivor counts rule this out.

## 4. Exact lower bounds on $K$

We give the small local calculation explicitly. It will also serve to prove the chain formulas. On a shared edge with ordered endpoints $(x,y)$ record each endpoint as $u$ (unselected and uncovered), $c$ (unselected and covered), or $x$ in the state alphabet (selected). Coverage here uses the part processed so far, including the shared edge. The order of states is
```math
 uu,\ uc,\ cu,\ cc,\ xc,\ cx,\ xx.
```
Independence deletes the last state. Each step processes one hexagon $(x,a,b,c,d,y)$ in cyclic order, with $a,b,c,d$ fresh. For $A,S,R$ the next ordered edge is respectively $(a,b),(b,c),(c,d)$. For example, on entering from the west, take $x$ to be the upper western endpoint and go around the upper side first. Rotating this convention with the step gives the stated ordering at the next cell.

Let $M_z(s,t)$ be the minimum number of fresh selections from state $s$ to state $t$ for letter $z$. Require every vertex outside the outgoing pair to be covered, and in independent mode reject any selected edge. If no choice works the entry is infinite. Here are the matrices, written as rows of single digits with a dash for infinity.

~~~text
           ordinary              independent
           A        S            A       S
uu         ----2-3  ---2334      ----2-  ---2--
uc         ----2-3  ---2323      ----2-  ---2-2
cu         12--223  ---2233      1---22  ---22-
cc         11--223  ---2222      11--22  ---222
xc         --11223  -1-2212      --11-2  -1--21
cx         11--212  --12122      -1--21  --1-12
xx         --11212  0112112
~~~

For $R$ reverse both endpoint orders in $A$, exchanging $uc,cu$ and $xc,cx$ in both rows and columns. For clarity, the following exhaustive rule derives every entry. For each row start all entries at infinity. Try each of the sixteen subsets $J$ of $\{a,b,c,d\}$. Put $W=J$ together with the selected incoming endpoints. In independent mode skip $W$ if it contains two consecutive vertices of the cycle. Mark $W$, all its cycle neighbors and the incoming endpoints tagged $c$. Skip if any unmarked vertex lies outside the outgoing pair. The outgoing tags are selected for members of $W$, covered for other marked vertices, uncovered otherwise. Minimize the corresponding entry with $|J|$. For example in row $uu$ of $A$, both $a$ and $d$ are forced, so $(a,b)$ is $xc$ at cost two or $xx$ at cost three, the latter only without independence.

The first cap (one hexagon with only an outgoing edge) costs
```math
 L_\gamma=(2,2,2,2,2,2,3),\qquad L_i=(\infty,2,2,2,2,2).
```
The last cap (only an incoming edge, cost counts the four fresh vertices) costs
```math
 V_\gamma=(2,2,2,2,1,1,1),\qquad V_i=(2,2,2,2,1,1).
```
Use the same marking rule, trying all six bits with no incoming data for the first cap, or requiring all marks with no outgoing pair for the last. For a column $v$ of remaining costs, adjoining a preceding cell replaces $v$ by
```math
 (M_z v)_s=\min_t\big(M_z(s,t)+v_t\big).
```
This is exact on chains. At a cut the two pieces share only the endpoints and their edge. Every uncovered endpoint must receive coverage from the remaining piece. All other past vertices have no future neighbors, and compatibility for independence only requires the selections on the shared endpoints. Thus each feasible set splits into consistent local choices and conversely they glue, counting each vertex once.

For $K$ process cells 1–5 only. Each of cells 7 and 8 must contain at least two chosen vertices because its four nonshared vertices have no neighbors outside that cell and one selection in the cell covers at most three of them. These two entire cells are disjoint from each other and together constitute the twelve vertices outside cells 1–5. We may relax all further requirements at the last cut and start the remaining cost at four for every state. Computing backwards gives the following lower bounds.

~~~text
                               ordinary   independent
after cell 5                   4444444    444444
include 5 (S)                  6666554    666655
include 4 (S)                  8776666    877766
include 3 (R)                  8888777    888878
include 2 (A)                  9999988    999999
minimum after adding L            10        11
~~~

Together with $D,I$ these give $\gamma(K)=10$ and $i(K)=11$. This already disproves Conjecture 2.

The bound $\gamma(K)\ge10$ also follows from a theorem of Bermudo, Higuita and Rada ([J. Math. Chem. 59 (2021), 1348–1367](https://doi.org/10.1007/s10910-021-01243-5), quoted as Theorem 1 in the source): $`\gamma\ge n+1+\lceil a_3/2\rceil`$ when no two of the $a_3$ branching cells are adjacent. Here $n=8$ and $a_3=1$.

## 5. An exhaustive certificate through eight cells

We justify both the generation domain and the computational certificate.

In a catacondensed system the outer boundary is a simple cycle by 2-connectivity, containing every vertex. Its disk is tiled by the bounded faces. Joining interior points by curves in the interior of the disk avoiding vertices and crossing edges transversally shows that adjacency of bounded faces is connected. Starting from one face, its neighbors and then all others are forced into the regular tiling by reflection in the common sides. If there are $v$ vertices, the perimeter has $v$ edges. Euler's formula gives $v+n-1$ total edges. The remaining $n-1$ edges are shared, so the adjacency graph of cells is a tree. In particular the total side count gives $6n=v+2(n-1)$, hence $v=4n+2$.

Conversely any finite nonempty set of tiles with adjacency a tree gives a catacondensed system. Remove a leaf, induct and reattach it as in §2. Any extra contact would give another neighbor. This also shows that a connected subtree of cells gives an induced subgraph on the union of its vertices. Grow outwards from the subtree, each attachment adding no new edge between old vertices.

The file `small.json` lists triples of a center set and two sets of vertex labels. The vertices are indexed from zero in lexicographic order of their scaled coordinates. The finite verification in `check_small.py` gives

| Cells | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Lattice symmetry classes | 1 | 1 | 2 | 5 | 12 | 36 | 118 | 411 |
| Classes with a strict gap | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 4 |

Here are the verification details.

1. For each entry verify a tree, reconstruct the graph by the corner rule and enter all lattice images in a lookup table, rejecting overlap between different representatives. The basis can go to any ordered pair of consecutive directions in either orientation, giving all 12 possibilities. Translate the lexicographically first center to the origin.
2. Require the singleton and, for every listed shape of size below eight, every extension by a tile with exactly one neighbor. The checker scans the bounding box enlarged by one in each coordinate and tests squared axial distance $x^2+xy+y^2=1$. This box contains all candidate sites. By removing a leaf of any larger tree, moving its remainder to the listed representative, then restoring the image of the leaf, induction proves coverage through eight cells.
3. Verify both supplied sets, the second also for independence. For a proposed optimum $k$ try to cover the graph using at most $k-1$ choices. For each uncovered vertex take the intersection of its closed neighborhood with the still permitted choices. An empty intersection rules out completion. So does a pairwise disjoint subfamily of these intersections larger than the remaining budget, since they need distinct choices. The greedy disjoint family used here need not be maximum.
4. Otherwise branch on a smallest intersection. In each branch choose one of its elements, remove its closed neighborhood from the uncovered set and remove the choice from the permitted set. In independent mode remove its neighbors from the latter as well. Exclude earlier alternatives in later branches, which partitions all completions by their first chosen element of this intersection. Exhaustion proves the lower bound. When the two verified sizes agree, the ordinary lower bound already suffices for both.
5. Match the four strict-gap entries against the orbits from Sections 2–3. They are precisely $H_1,H_2,B(8),K$, all with minima 10 and 11. The first three contain themselves. This proves that eight is minimum, and $K$ is the only minimum counterexample up to tiling symmetries.

## 6. A word calculation for both minima

Earlier work on $\gamma$ for chains is due to Bermudo, Higuita and Rada ([Domination in hexagonal chains, Appl. Math. Comput. 369 (2020), 124817](https://doi.org/10.1016/j.amc.2019.124817)); the source quotes their exact value for zigzag chains as Proposition 1. Theorem 6 of the source gives $\gamma=i$ on linear, zigzag and relaxed zigzag chains.

For $n=1$ opposite vertices dominate independently and no singleton dominates. Assume $n\ge2$. The weak dual is a path. The two edges shared by an internal cell must be disjoint because a triple meeting would give an internal vertex. Hence the three letters of §3 are exhaustive.

Use the matrices of §4 on a suffix column. For mode $m$ (ordinary or independent) set
```math
 b(v)=\min_s(L_m(s)+v_s)-2.
```
Write $v=b(v)\mathbf 1+r$. The possible normalized vectors $r$ needed for the calculation are in the next table. The state labels in the left column name groups of vectors. In the vector column the final minus sign means **minus one**. For independence omit $T$ and the second vector at $D$, then delete the last coordinate of all retained vectors. Use the same moves with the single change that $C$ on $S$ goes to $0$ in independent mode.

| State | Ordinary vectors | $S$ | $A$ | $R$ |
|---|---|---|---|---|
| $0$ | 1111000, 2111000 | 0 | A | B |
| $A$ | 1111100, 2211100 | B | A | C+ |
| $B$ | 1111010, 2121010 | A | C+ | B |
| $C$ | 0000000 | T | L | R |
| $T$ | 111100− | D | A | B |
| $L$ | 1100000 | 0 | 0 | D |
| $R$ | 1010000 | 0 | D | 0 |
| $D$ | 1110000, 2110000 | 0 | 0 | 0 |

Each move adds one to $b$, with a further one for a marked move (a plus sign). Here are explicit verification instructions for the table, also implemented independently of the search in `check_tables.py`. Every displayed vector in its mode has $\min_s(L_m(s)+r_s)=2$. For each vector and each column $z$, let $e$ be 1 for a plus sign and 0 otherwise. The list
```math
 \left(\min_t(M_z(s,t)+r_t)-1-e\right)_s
```
is one of the vectors of the indicated destination. These componentwise identities follow by row minima in §4. For example, ordinary $C$ on $S$ gives row minima $(2,2,2,2,1,1,0)$ and subtracting one yields $T$. The independent row minima are $(2,2,2,2,1,1)$, giving state $0$. This difference is what permits a gap.

The last cap has $b=1$ and the first vector at state $0$. Since a constant added to a column passes unchanged through the minima, induction proves that the answer after adding the first cap is $3+(n-2)$ plus the number of marked moves. This computes from right to left. We may equivalently feed the word **from left to right** into the same machine. Indeed reversing traversal interchanges $A,R$ and reverses the word. Reflecting the drawing then interchanges $A,R$ again. Thus the reversed word represents an isomorphic graph.

In particular start both states at $00$, ordinary first. If $g$ and $h$ count their respective marks, then
```math
 \gamma=n+1+g,\qquad i=n+1+h,\qquad \Delta=h-g.
```
For $ARSSASA$ the states after successive letters are
```math
 AA,\ CC,\ T0,\ D0,\ 0A,\ 0B,\ AC.
```
Both score on the second step and only the independent mode scores on the last. This gives $(11,12)$ on nine cells. Its geometry and freeness also follow from §8. The finite witness in `witness.json` is independently checked by branching and in Lean.

## 7. Sharp upper bounds

We first identify a necessary word exclusion. Every occurrence of one of
```math
 ARSSAR,\quad ARSSRA,\quad RASSAR,\quad RASSRA\qquad\text{(1)}
```
gives one of the Figure 30 graphs up to reflection, on the eight consecutive cells including a terminal cell at each end of the six letters. The induced-subgraph observation in §5 applies. Thus an $\mathcal F$-free chain avoids all four words.

For $k=7,8$ use the following integer potential $p_k$ on pairs of states. The table is completed by simultaneously exchanging $A,B$ and $L,R$ in state names. This symmetry corresponds to exchanging **input letters** $A,R$. Read each group of three columns separately.

~~~text
pair   p7  p8       pair   p7  p8       pair   p7  p8
 00     0   0        A0     0   0        LA     9  10
 AA     1   1        CL     7   8        DA     9  10
 CC     2   2        AL     0   0        0L     3   3
 T0     3   3        L0     8   9        DC     3   3
 LL     3   3        CD     8   9        0C     3   3
 D0     4   4        CA     8   9        DL     3   3
 DD     4   4        LD     8   9        0D     4   4
 0A     5   5        TA     9  10        AD     4   4
 AC    -1  -1        LC     2   2        C0    12  13
~~~

For a move $P\to Q$, put $d=$ independent mark minus ordinary mark. The rows are closed under moves, and
```math
 p_k(P)+1-kd-p_k(Q)\ \ge\ 0\qquad\text{(2)}
```
except for $k=8$ on $0A\xrightarrow{R}BC$ and its reflection. There the left hand side is $-1$. To verify these finite inequalities take each displayed pair, read the two destinations in each of the three columns of §6, and subtract the destination potential as in (2). For example $0A$ on $R$ gives $5+1-k-(-1)=7-k$. The entire equality-predecessor list needed for $k=8$ is below. Each entry $P,z$ means that from $P$ the input $z$ reaches the specified pair with equality in (2). Use also the reflected rows.

| Destination | All equality predecessors and letters |
|---|---|
| $0A$ | $D0,A$ |
| $D0$ | $T0,S$ |
| $T0$ | $CC,S$ |
| $CC$ | $AA,R$ or $BB,A$ |
| $AA$ | $00,A$ or $A0,A$ |

These checks are direct substitutions in the two small tables. `check_tables.py` checks closure, inequalities and exact predecessor lists, including the reflections.

After $j$ inputs, with current pair $P$ and running difference $\delta=h-g$, claim
```math
 j-k\delta\ \ge\ p_k(P).
```
For 7 this follows immediately by induction from (2) and the initial potential zero. For 8 assume (1) is avoided. At a first violation only an exceptional move is possible, and integrality forces equality in the claim immediately before the move. Suppose this is at $0A$. Tracing back an equality at any of the destinations in the predecessor list forces a tight move and equality at the preceding pair. Indeed none of those destinations receives an exceptional move and no earlier claim failed. None is initial either. Thus the last five letters reaching $0A$ must be $ARSSA$ or $RASSA$. Appending $R$ violates (1). The reflected exception is excluded in the same manner. This proves the claim.

Every listed potential is at least $-1$. Taking $j=n-2$ gives $k\Delta\le n-1$, proving both upper bounds.

## 8. Copies in chains and equality constructions

**Window lemma.** In a catacondensed system the only simple six-cycles are cell boundaries. To see this, attach a leaf as in §2. A simple six-cycle using any new edge must use the entire five-edge new path, so must close along the shared edge. All other six-cycles are in the old graph. Induct from a single hexagon.

Consequently even an ordinary subgraph embedding of a hexagonal system into a chain maps its cells to distinct cells. Shared edges stay shared, so the images form a connected interval in the host path. The source has connected cell adjacency by the disk argument of §5, which applies also if it has internal vertices. Its adjacency graph, a connected subgraph of a path, must itself be a path with all the consecutive links. Every edge lies on a bounded face by 2-connectivity. Thus the copy is the entire union of an interval. In particular $B(8)$ cannot embed. A straight or angular internal position is intrinsic to the copy, since opposite versus nonopposite shared edges of a six-cycle are preserved. So any Figure 30 copy must have the pattern
```math
 \text{turn, turn, straight, straight, turn, turn}\qquad\text{(3)}
```
on its internal positions, in either traversal direction.

**Attainment.** Let $r=\lfloor(n-1)/k\rfloor$. For $r=0$ use a straight chain, treating the single cell separately. For $r\ge1$ concatenate $r$ blocks of length $k-1$, putting a single $S$ between every two blocks and padding on the right by $n-1-kr$ copies of $S$. This gives word length $n-2$.

* For $k=7$ take every block equal to $ARSSAR$.
* For $k=8$ alternate $ARSSASA$ and $RASSRSR$, beginning with the former.

These words give actual chains. Starting at direction 0, the first type of block returns to 0 through directions 0 and 1. For 8 the two blocks go from 0 to 2 and from 2 to 0, staying within directions $0,1,2$. Separators and padding maintain the direction. Every step projects at least $1/2$ onto the unit vector $d_1$, so two centers at least three steps apart have distance greater than one. Two consecutive steps differ by at most $60^\circ$, so their sum has length at least $\sqrt3$. This rules out all accidental contacts and overlaps. For 8 the pair of consecutive straights within each block is followed by a turn and a straight. No other consecutive straights have turns on both sides. Thus (3) is absent and these chains are $\mathcal F$-free.

For 7 the first block sends $00$ to $BC$. Each further $S\,ARSSAR$ sends $BC$ back to $BC$. For 8 the first block sends $00$ to $AC$, and the separator with the next block takes $AC$ to $BC$, then $BC$ to $AC$, alternately. Each of these transitions over a whole block, including any preceding separator, contributes $(1,2)$ marks by §6. Straight padding contributes none. Hence the constructed values are $(n+1+r,n+1+2r)$, giving both claimed maxima.

## 9. No finite list of strict-gap hexagonal systems suffices

For every $t\ge0$ take the chain with code
```math
 ARSSA\, S^t X_t,\qquad X_t=
 \begin{cases}
 R & t\text{ even},\\
 A & t\text{ odd}.
 \end{cases}
```
It has $n=8+t$ cells. Again directions stay in $0,1,2$, so §8 proves realizability. The first five inputs give $0A$ with one mark in each mode. Each subsequent $S$ interchanges $0A,0B$ without scoring. The stated final input scores only in independent mode. Thus $(\gamma,i)=(n+2,n+3)$. For $t>0$ the chain avoids (3), since it has just four turns and the last two are separated. This includes the nine-cell witness at $t=1$. The proof of Theorem 7 of the source already has a system with these two values for every $n\ge8$, namely the branching system $B(n)$. What the present examples add is that they are chains, are $\mathcal F$-free for $n\ge9$, and have no proper hexagonal subsystem with a strict gap.

Every code with at most three turns gives equality. Indeed until the first mark only $00,AA,BB$ can occur, and the first mark needs two turns and occurs simultaneously in both modes, giving $CC$. With at most one turn remaining, a straight from $CC$ gives $T0$, a second straight $D0$, a third $00$. A turn from $CC$ gives $LL$ or $RR$, from $T0$ or $00$ gives $AA$ or $BB$, and from $D0$ gives $0A$ or $0B$. None of these moves scores, and any further straights cannot score. This proves the assertion.

By the window lemma a proper hexagonal subsystem is a shorter interval, so its word loses at least one of the two outermost letters, both turns. It therefore has equality, including the trivial single-cell case. Given any finite family of hexagonal systems each satisfying $\gamma<i$, choose $t$ large enough that the displayed chain has more cells than any member. No member even embeds as a subgraph, yet the chain has a strict gap. Thus no such finite family can replace $\mathcal F$ in the conjecture. The restriction to strict-gap hexagonal systems is essential to the scope of this conclusion.
