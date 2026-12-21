# Cubic neighbourhood designs

**Theorem.** For $n\ge10$ with $n\equiv4\pmod6$ there is a simple cubic graph $G$ of girth at least five on $n$ vertices for which $\overline{G^2}$ admits a $K_4$-decomposition if and only if
$$ n=10 \quad\text{or}\quad n\ge34. $$
The contribution here is a computer-assisted exclusion of 28. The neighbourhoods are required blocks throughout.

## Scope and reduction

The object is exactly the construction of [Forbes and Rutherford, §2](https://arxiv.org/pdf/2409.10159#page=2). On a simple cubic graph of girth at least five the blocks consisting of each vertex and its neighbours cover each edge twice (at the two ends), each distance-two pair once (at the unique common neighbour), and nothing else. A completion therefore partitions the edges of the complement H of the square into copies of the complete graph on four points. Conversely any such partition supplies a completion. The closed neighbourhoods are distinct since adjacent centres with the same closed neighbourhood would make a triangle, and all further blocks are distinct by pair coverage.

[Theorem 5.2](https://arxiv.org/pdf/2409.10159#page=9) gives the positive orders 10 and all admissible orders from 40 onwards, and rules out 16 and 22. The [order 34 construction](base/proof.md) and [certificate](base/cert/34.txt) supply the other known positive order. To see 10 directly, take the graph of two-subsets of a five-set joined when disjoint. It is cubic. Adjacent vertices have no common neighbour, while any two nonadjacent distinct vertices have exactly one, the complement of their union. Its girth is at least five and its square is complete, so the remainder is empty.

## A counting inequality and the exclusions at 16 and 22

These two known exclusions also follow directly. For any admissible order the residual degree is $n-10$, since the three neighbours and the six vertices at distance two are all distinct. The residual replication is $r=(n-10)/3$ and the number of remainder blocks is $b=nr/4$. For a vertex set $S$ of size $k$, let $e$ count internal cubic edges, $d(v)$ count neighbours of $v$ in $S$, and $h$ count internal $H$-edges. Put

$$ D(S)=h-rk+b=\binom k2-rk+b-e-\sum_v\binom{d(v)}2
=\sum_C (|S\cap C|-1)(|S\cap C|-2)/2, $$

where $C$ ranges over remainder blocks. The middle equality uses unique paths of length two between distance-two vertices, with the sum extending over **all** vertices. The last equality counts pairs and incidences. In particular $D$ is nonnegative. At zero all intersection sizes are one or two. At one there is a unique exceptional block meeting the set in zero or three points, all others meeting it in one or two. If $D(S)=1$ and $D(S\cup\{x\})=0$ for some $x$ outside $S$, then this exceptional block must miss $S$ and contain $x$.

For a cycle of length $k$ the internal square-edge count $e+\sum_v\binom{d(v)}2$ is at least $2k$. At 16 we have $(r,b)=(2,8)$. A five- or six-cycle would give $D\le -2$ or $D\le-1$ respectively. Girth at least seven would require 22 vertices just in one radius-three ball, by the tree of nonbacktracking walks.

At 22 we have $(r,b)=(4,22)$. A cycle of length five or six gives $D\le2$ or $D\le1$, respectively. There is no chord by girth. If an external vertex is adjacent to $t\ge1$ cycle vertices, adjoining it costs at least $3t$ more square edges, from the $t$ new edges and two new paths through each attachment point. Thus $D$ increases by at most $k-4-3t$. A multiple attachment is impossible, so the $k$ external neighbours are distinct. For $k=5$, adjoin two of them successively. The bound on the first increase is $-2$, and the second is at most $6-4-3=-1$ since the second attachment point still has its two cycle neighbours. This contradicts nonnegativity. For $k=6$, each single addition gives $D=0$, so the cycle has $D=1$ and the exceptional block must contain all six external neighbours. This too is impossible.

Finally if the girth is at least seven at order 22, every radius-three ball is a tree up to the last layer, with all 22 vertices reached uniquely by nonbacktracking walks of length at most three. Thus for adjacency matrix $A$ we have
$$J=I+A+(A^2-3I)+(A^3-5A).$$
Indeed the length-three walks with an immediate reversal are counted by $3A+3A-A$, correcting for a reversal at both positions. On the rational subspace orthogonal to the all-ones vector, $A$ satisfies $x^3+x^2-4x-2=0$. This polynomial is irreducible over the rationals by the rational root test. Hence the characteristic polynomial there is its seventh power by dimension and rationality. The trace on the full space would be $3-7=-4$, contradicting the zero diagonal.

## Order 28

At 28, H is regular of degree 18. A partition uses 42 blocks with replication 6. Write A for the cubic adjacency matrix. Then the point-by-remainder-block incidence matrix M satisfies

$$B=MM^t=6I+H=8I+J-A-A^2.$$

Here $A^2$ has diagonal 3 and its off-diagonal entries give the distance-two indicator. Thus, identifying $H$ with its adjacency matrix, $H=J+2I-A-A^2$. On a disconnected graph a nonzero vector constant on components with zero sum gives eigenvalue -4 for B, impossible. Throughout the rest we assume a connected graph.

## Local obstructions at 28

Use the preceding counting inequality with $(r,b)=(6,42)$.

Consider a set T of k vertices supporting a subgraph of minimum degree two with k+1 edges. Its internal degrees in that subgraph are two threes and k−2 twos. Thus e plus the displayed sum of binomials is at least 2k+5. For k=7,8,9 this gives D at most 2,1,1 respectively. If an induced chord is added between degree-two vertices it costs at least five, so no chord is possible. There are k−2 remaining attachment edges from distinct degree-two vertices. When adding an outside neighbour attached once, e increases by one and the sum of binomials by at least two. With two or more attachments these increases sum to at least six. Thus D increases by at most k−9 for a single attachment, and by at most k−12 for multiple attachments. In particular a multiple attachment is impossible in all three cases.

For k=7 adding one neighbour gives D at most zero. Adding another gives a negative value, since its attachment point still has degree two in the enlarged set. For k=8 the six distinct neighbours all give D at most zero on addition. Then D(T)=1 is required. The unique exceptional block cannot meet T three times and must contain all six neighbours to avoid missing an enlarged set, impossible.

For k=9 the seven outside neighbours must also be independent. Indeed D(T)=1 by the absence of multiple attachments and chords. If two outside neighbours b,c are adjacent, adjoining b costs at least four in the internal square-edge count (including the new path via c). Hence T with b adjoined is tight. The same holds with c adjoined instead. The exceptional block for T must avoid T and contain both b and c, impossible since bc is an edge.

For k at most six the lower bound 2k+5 exceeds the total number of pairs. In particular every theta (three internally disjoint paths with common distinct ends) on at most eight vertices is forbidden. Every theta on nine must have distinct, independent outside neighbours on its seven internal vertices. These obstructions persist under further edge additions in a cubic completion of the required girth.

In fact these local obstructions are necessary even for a fractional cover. In that relaxation the clique weights are nonnegative and sum to one on every residual edge. Their total is 42 and each point has weighted replication six by the same counts. Use weights on the summands defining $D$. At zero every positive-weight block meets the set once or twice. When $D(T)=1$ and a single addition gives zero, some positive-weight block is exceptional for $T$, and **every** such block must miss $T$ and contain the added point. This gives the same contradictions as before. The following cover search concerns integer solutions only.

## Generating the surviving graphs of girth five and six

Use [gen.cpp](gen.cpp) and [defs.hpp](defs.hpp). For either girth g, label a shortest cycle 0 through g−1 and the outside neighbour of i by g+i. These outside neighbours are distinct since any equality would give a cycle of length at most floor(g/2)+2 below g. This fixes only a part of the edge set. There is no restriction on the automorphisms of the final graph or blocks.

The search adds edges as follows.

1. A vertex is open if its degree is less than three. Labels below fresh have been used. Choose an open used vertex x, preferring degree two, and fill its remaining slots by increasing labels. If only unused labels are open there cannot be a connected completion. The possible other end j must be open and at distance at least g−1 from x (infinite allowed), by the girth test on adding one edge. Testing for enough choices before branching only uses this necessary condition.
2. All unused vertices are interchangeable. Only the next unused label need be tried when choosing one. The other unused neighbours that may be required in the same row can be assigned consecutive labels. Among eligible degree-one vertices with the same neighbour only the first need be tried. Swapping two such vertices preserves every edge already fixed, even if the common neighbour lies on the initial cycle. If the smallest eligible one is omitted in a proposed completion we may swap it with the chosen one, preserving the order constraint on all previously added neighbours in this row. This proves coverage by induction on vacant slots. In the full run every prefix at depth 16 is processed.
3. Keep all simple cycles of lengths through eight. When joining old vertices x,y, `extend` lists simple paths from x to y of length at most seven before the edge insertion. It avoids already used vertices and stops an extension when even a walk to y cannot fit. The masks in reach are balls of the indicated radii or the entire set, and at remaining length one the last step must reach y. Each new cycle has exactly one such path oriented from x to y. The only initial cycle is the prescribed one. A fresh vertex cannot close a cycle.
4. For two distinct cycles whose vertex union T has at most nine points the cycles must intersect, since each has at least five vertices. Their union is connected of minimum degree two and has at least k+1 edges, k=|T|. Indeed a connected graph with just one edge beyond a tree has a unique cycle. For k+q edges the internal degree counts give a lower bound 2k+5q in the preceding calculation. Thus q≥2 is impossible for k≤9. The local test rules out k<9, and for k=9 requires that there are exactly ten induced edges, all external attachments have distinct endpoints and those endpoints are independent. In the partial graph the sum of degrees on T must already equal 20 plus the number of distinct outside neighbours. Any excess persists. This is `check`, performed after each edge and on every recorded union of size nine, including the newly created ones. In particular the pentagon restrictions needed here are tested before the graph is complete.
5. At a leaf all degrees are three. Use a 64-bit signature only for finding possible matches. For any duplicate dropped, `iso` has actually found a bijection carrying every edge to an edge. It considers successive labels, using only unused images adjacent to the images of all earlier neighbours. Equal edge counts give an isomorphism. Even a false negative on the duplicate test would only add work. The stored representatives suffice. Unsigned wraparound in the colours and hash does not affect correctness.

| g | prefixes | recursive nodes | leaves | stored |
|---|---:|---:|---:|---:|
| 5 | 83 | 815161370 | 52276730 | 825840 |
| 6 | 1398 | 1138185363 | 47755445 | 319821 |

See [g5.log](g5.log) and [g6.log](g6.log). Representatives are in discovery order as 28 decimal neighbour masks per line, bit i for vertex i. Numbered files split after each 10,000 rows.

## A conditional matrix test for individual block choices

This test does not need B to be nonsingular. Write X for the 28-by-r incidence matrix of the remaining blocks in a hypothetical solution at a search node. Work with integer matrices, taking L=2^20, S=L² and P=2^18. Maintain the following invariant for a symmetric 28-by-28 matrix W.

$$X^t W X \preceq S I_r.$$

The order denotes nonnegative quadratic form for the difference. Initially XXᵗ=B. For **any** integer matrix R of size 28 by 28 choose

$$W=L(R+R^t)-RBR^t.$$

The difference $S I_r-X^t W X$ is then the product of the transpose of $L I_r-X^t R^t X$ with itself. The program uses an approximate inverse to propose R, but validity is independent of its accuracy.

For a possible next block with indicator x put $s=S-x^tWx$. A negative value rules it out by the diagonal entry of the difference. Suppose a solution has X=[x,Y]. Write y=Wx. For all real vectors a of length r−1 and real t we have

$$ a^t(SI-Y^t W Y)a \ge 2t y^t Y a - s t^2.$$

Let q be a positive integer satisfying $q^2-s>q^2/32768$ and find an integer vector z with $|y_i-qz_i|\le q/2$ throughout. Then the new matrix

$$ W'=W+zz^t-P I$$

satisfies the invariant with Y. Indeed, for b=Ya, the displayed quadratic in t bounds the left side from below by $(y^t b)^2/s$ when s>0. By weighted Cauchy–Schwarz,

$$
(z^tb)^2\le (y^tb)^2/s + ((qz-y)^tb)^2/(q^2-s)
\le (y^tb)^2/s + 7\cdot32768\,\|b\|^2 .
$$

Here $\|qz-y\|^2\le28 q^2/4$ by the rounding test. The second coefficient is smaller than $P$, so the bound implies $a^t(SI-Y^tW\,Y)a\ge(z^tb)^2-P\|b\|^2$ as required. When s=0 the inequality for all t forces $y^tb=0$, giving the same conclusion with the first term omitted. If the desired rounding or bounds fail, z=0 is always safe by the principal submatrix inequality. Thus the test proves infeasibility of branches with integer operations even for singular matrices.

The search keeps an upper bound on each row's slack in units of $2^{22}$, initially rounding upward. A new selection decreases the true slack for any block u by exactly $(u^tz)^2-4P$. Subtracting this quantity rounded **down** in the same units keeps the upper bound valid. Negative upper bounds allow permanent deletion within the branch.

## Exact-cover implementation

[lower.hpp](lower.hpp) constructs H as bit sets. For each i it deletes the neighbours and the union of their neighbour sets, the latter including i. It numbers each unordered residual edge once and enumerates the cliques by successively intersecting earlier neighbours, so each quadruple i>j>k>l appears once exactly when admissible. A retained row contains the four vertices and six indices. The initial calculation of R uses ordinary approximate elimination. Each entry is clamped to [−2L,2L] after scaling, taking zero for nonfinite entries. The subsequent calculation of W, and all tests concerning its quadratic forms, are integral.

[exact.cpp](exact.cpp) and [ix.cpp](ix.cpp) use the same recursion. An uncovered column is an H-edge. The score of a column is a sum over its surviving rows of positive integer weights, using the upper slack bounds only as a branching heuristic. Select an uncovered column of minimum score, breaking ties by index. If its score is zero there is no cover. Otherwise try every surviving row containing its endpoints. For each such row, `Step::build` checks the exact diagonal inequality and chooses an update as above. It checks both the rounding residual and a size limit for every proposed entry. The program subtracts the rounded-down slack changes, using the C++20 arithmetic right shift, and deletes any row with a negative new bound or two or more common vertices with the choice. The latter test is whether the mask intersection has at least two bits set. The program writes each tested row to the next slot of a separate child buffer and advances the length exactly for survivors. A child with fewer rows than blocks required cannot succeed. The six chosen columns are marked and restored on return. The matrix update itself is deferred to entry to the next nontrivial node. The step holding its parameters is still alive there.

At depth d the selected rows cover 6d distinct edges. The global covered flags are restored after each unsuccessful choice, including on both early exits from a child in the skip version. Any extension must include exactly one of the choices through the pivot, since the pivot pair needs coverage once. The matrix invariant proves that each row of an actual extension survives the numerical tests along its branch. The edge test only deletes rows sharing a covered edge. Thus recursion is exhaustive by induction. Depth 42 gives a complete cover and the driver then reports the graph and all rows and exits with error, without emitting a negative record. No search has a depth or time cutoff short of the full problem.

Implementation bounds, with assertions enabled, are as follows.

* The array sizes allow all $\binom{28}4=20475$ rows, and a particular edge admits at most $\binom{17}2=136$ rows by the residual degree. The maximum row weight is 65536+1400. At depth $d$ the weight is $\lfloor\min(u,2^{18})/2^{10}\rfloor^2$ plus 300 for $d<5$ or 1400 otherwise, where $u$ is the stored nonnegative slack bound. The score is below $2^{24}$, so the second implementation can pack the score and the 8-bit tie index in an unsigned 32-bit word. Both use the all-ones word to mask covered columns. Their only other differences are loop unrolling and diagnostic counting.
* For initial W, the absolute values of entries and their partial sums in the formula are at most $(4+28\cdot24\cdot4)S=2692S$ by the row sum 24 of B. Subsequent steps use $|z_i|\le8L$ so all entries remain below $5400S$ in absolute value, even with 42 diagonal penalties. The dot products for y use four entries and the slack at most 16, well within signed 64 bits. For a selected row the initial slack is checked to be at most 4096S and can only increase by 4P per step. The code proposes $q=1+\lfloor\sqrt{s+S/2^{14}}\rfloor$ using binary64. The square root has input at least $S/2^{14}$ and at most $4096S+42\cdot 4P+S/2^{14}$. On the IEEE arithmetic used, $L/128\le q<66L$. Thus even $q^2$ fits signed 64 bits. The proposed quotient for each entry of z has magnitude at most $4\cdot5400 S/(L/128)+1$ which fits signed 64 bits. Only proposals within the size bound enter the residual test, and the array is replaced by zero if any test fails. The proposals only need to be in the stated arithmetic ranges. Rejection uses the integer tests.
* For updating slack, the sum of four z entries is at most 32L in absolute value so its square fits signed 64 bits. The stored upper bounds in units of $2^{22}$ start at most $2^{30}$ and increase by at most one per step. A single decrement is at most $2^{28}$. Thus even a negative result fits signed 32 bits. The sign bit in the unsigned conversion detects precisely negativity.
* The [driver](driver.hpp) checks graph validity on every row processed. The [batch script](batches.py) uses zero-based half-open intervals of up to 200 inputs per file. The printed hash and node totals are diagnostics only. A full replay can regenerate representatives and process them all. It does not infer coverage from equality of hashes.

The [skip variant](skip.cpp) also tracks 64 edge indices with the lowest starting scores, breaking any ties arbitrarily. Each row has a mask of tracked edges. In a child with fewer than 300 rows it forms the union of the masks of all chosen rows (including the current choice) and all surviving rows. A missing bit implies an uncovered edge with no remaining option. This just anticipates a zero pivot. Consequently `skip` may count fewer nodes even with identical pivot ordering.

## Independent generation checks

The two counts to compare are of connected labelled graphs containing the prescribed cycle and outside attachments. In [mass.cpp](mass.cpp) every stored representative is checked again by enumerating all simple cycles up to length eight with smallest vertex first and first neighbour smaller than last. The length test checks girth, with a cycle of length g required. The prescribed cycle and its attachments are checked explicitly. Iterated union with all neighbours for 27 steps checks connectedness. All pair unions of at most nine vertices are tested for size nine with seven distinct independent external neighbours. Distinctness of representatives and automorphism counts are checked by partial bijections. The buckets use invariant sums of refined closed-walk colours, with wraparound in unsigned arithmetic. Genuine automorphisms and isomorphisms preserve these colours and are never missed. For an isomorphism type with c cycles of length g and automorphism order h its contributed labelled count is

$$\frac{2g c\,(28-2g)!}{h}.$$

Indeed an oriented cycle with a start fixes all 2g specified labels, including the outside neighbours. The rest can be labelled arbitrarily. A labelled result is obtained exactly h times by precomposition with the automorphisms.

[tally.cpp](tally.cpp) counts labelled graphs directly, using bit sets of vertices requiring two more edges and one more edge. It fills a row in increasing order, respecting the degree and girth bounds. Every legal old neighbour is accounted for, with eligible degree-one vertices having a common neighbour grouped with multiplicity, since at most one of them can be chosen in a row (no square). The members of this group are interchangeable at that stage. More explicitly, using another such member in the same row would be forbidden regardless of its place in the ordering. The groups are consecutive in label order. Initially each is a singleton. Every new degree-one vertex appears in a consecutive group of one or two fresh vertices attached to a vertex whose row has just been finished. Subsequent rows can only remove members of these groups. Consequently there is no intervening eligible choice outside the group, even if the current row has another slot left. Swapping the chosen member with another in the group gives equal continuation counts. When all remaining slots of the row are filled with fresh vertices the branch has multiplicity the corresponding binomial coefficient, since relabelling fresh vertices gives bijections. This includes the case of one fresh vertex after a choice of an old neighbour. If no vertices of positive degree have slots left, success requires all labels used, by connectedness.

Here the detection of new short cycles works from the opposite ends of the inserted edge. The masks u,v,w,t together cover distances one through four from y (each contains the corresponding exact layer). The girth test first excludes distances through g−2. Now any path from x to y forming a cycle of length through eight has at least four and at most seven steps. The first three form a nonbacktracking path with distinct vertices by girth, not yet reaching y. Its current end must lie within four steps of y. The remaining one to four steps are enumerated with explicit vertex exclusions, including all possible last edges. Every pair of distinct cycles is tested as the later one is added. The routine `good` tests every recorded union of size nine by counting internal degree-three vertices and checking for distinct independent attachments. For either girth $g$ there are $84-4g$ unpaired edge ends after prescribing the cycle and its attachments. The number of completions of the initial prescription is at most
$$
 (83-4g)!!/(2^{g}6^{28-2g}),
$$
by pairing the remaining ends and dividing by the permutations at each vertex of its remaining ends. This bound is below $2^{128}$ for both girths. The counts from any viable prefix are bounded by the same quantity, since its labelled completions are a subset. Each running subtotal is nonnegative. An automorphism has at most $28\cdot6\cdot 2^{27}$ choices, since after mapping a root and its neighbours, the neighbours of every subsequently processed vertex have at most two orders in a connected traversal. The same bound applies to isomorphisms between two connected graphs. On the orbit side partial sums are also bounded by the total number of such labelled graphs since duplicates are checked.

## Vector implementation and controls

The portable [skip.cpp](skip.cpp) implements every operation needed for a replay of the later batches. [sve.cpp](sve.cpp) computes the same filter four rows at a time on the test machine (Arm SVE2 with 16-byte vector length, checked at runtime). The column and recursion code uses parallel arrays in place of the array of pairs. Each row stores its id, slack, mask and four lookup indices. For each byte position of a signed update $z_i$ viewed modulo $2^{32}$, make a 32-byte table with that byte at position $i$, padding by zeros. A deinterleaving load places even positions before odd ones, so the lookup index is $16(i\bmod 2)+\lfloor i/2\rfloor$. In each 32-bit lane the four byte lookups are summed by an unsigned dot product with ones. Processing byte positions from high to low with left shifts by eight gives the same four-entry sum modulo $2^{32}$ as in the scalar code. The signed result fits, so reinterpretation is exact.

Widening signed products separately square the even and odd lanes. After subtraction of $4P$, the two shift-and-narrow operations interleave the results, selecting bits 22 through 53. These are precisely the bits of the signed 32-bit decrement by the scalar bounds. The keep predicate requires a valid lane, no two common points and nonnegative updated slack. Each of the four arrays is compacted with that predicate and the shared output position advances by the number of true lanes. There are four extra initialized slots per array, enough for full-width loads and stores at the end. Extra lanes never enter the valid prefix. The two implementations agreed in node totals separately on the [girth-five](strat5) and [girth-six](strat6) samples of 248 and 96 graphs, respectively. See [scalar](skipbench.log) and [vector](veccheck.log) logs. Such matches are diagnostics only.

[positive.py](positive.py) exercises all four solvers on eight known decomposable residual graphs of degree 18, bypassing only the conversion from cubic input and its validation, and changing the proposal for the initial matrix on the first control. The first graph comes from seven parallel classes of a transversal design with one class deleted. In particular the difference of the indicators of two groups has zero sum on each block and lies in the kernel of its Gram matrix. The other seven use six randomly constructed pair-disjoint parallel classes each. On the first graph the unmodified inverse approximation gave a slack exceeding the asserted implementation limit and stopped with an assertion. This is a singular example outside the census. For this control the program proposes the inverse with the diagonal increased by $1/2$ instead of $10^{-6}$. The suite verifies the returned blocks by checking every pair. See [positive.log](positive.log). Assertions are enabled throughout the proof run. An assertion failure cannot produce a negative record.

## High girth and the role of the controls

We use the [girth-seven proof in the base](base/proof.md#1-graphs-of-girth-at-least-seven) for coverage. Here is the argument to specify the dependency. Each radius-three ball in a cubic graph of girth at least seven has 22 distinct vertices in its rooted tree. The converse holds since the midpoint of an even cycle of length at most six, or the endpoints of the opposite edge of an odd cycle of length at most five, would cause repeated vertices among such walks from a cycle vertex (on the odd cycle take the two walks to the same endpoint). Prescribe this tree on the first 22 labels. Each type with automorphism group of order $h$ contributes $28\cdot 6\cdot 2^9\cdot6!/h$ labelled extensions. Choose the root, order its three children, order the pairs of children at depths one and two, then label the remaining six vertices. The [base verifier](base/verify7.cpp) checks the balls, counts all adjacency-preserving bijections to test distinctness and determine $h$, and directly counts tree extensions by filling rows in label order. Existing endpoints must be at distance at least six. Remaining fresh neighbours of a row are interchangeable, with multiplicity the binomial coefficient for their number among unused labels. A disconnected component on those six or fewer labels is impossible. Both counts are 486144000, with 21 types in [the list](base/cert/g7.txt).

[controls.sh](controls.sh) regenerates and compares both the high-girth and the bipartite lists with the base. [recheck.sh](recheck.sh) keeps the base coverage checks and replaces the cover call in each verifier by output of that graph. It then runs the unrestricted solver ix on those outputs. All 21 high-girth types fail. The bipartite check, redundant for the full search, also passes. It checks integer prices on 11228 types and excludes the remaining 188 by cover search. The log includes the direct order-34 check against [the certificate](base/cert/34.txt). See [recheck.log](recheck.log). No argument here uses the base computation concerning symmetry of the completed block set.

## Labelled counts

The connectedness and prescribed cycle labels are also checked by the final version of [mass.cpp](mass.cpp). Here are the results of the two independent counts.

| Girth | Stored types | Orbit sum | Direct count | Calls to walk |
|---|---:|---:|---:|---:|
| 5 | 825840 | 78804289006192189440000 | 78804289006192189440000 | 885712723 |
| 6 | 319821 | 519508123445735424000 | 519508123445735424000 | 1220873945 |

See [orbit sums](connected.log), [direct count at girth five](tally5.log) and [direct count at girth six](tally6.log). These counts apply to exactly the cycle-pair restrictions in the generator, without requiring an actual cover. Since every connected type of the specified girth admits at least one labelling of this kind, equality leaves no omitted type passing those restrictions. In particular this check does not require an external census or the duplicate detection in gen.cpp to be correct.

The clean [generation replay](generation-check.log) separately rebuilt and compared both lists byte for byte and repeated both labelled counts. It also repeated the control checks. [first-scalar.log](first-scalar.log) is a separate scalar replay of the first 200 graphs of file g6-0031. It matches the vector batch there, including the 19453622 search nodes.

## Verified search at girths five and six

The files below are numbered separately for each girth, starting at 0000. The table specifies the recorded search implementation for each file range. Each recursive node is a call of the cover procedure, so the counts need not be the same with different valid pruning orders.

| Girth | Files, inclusive | Implementation | Batches | Types | Cover nodes | Covers found |
|---|---|---|---:|---:|---:|---:|
| 5 | 0000–0019 | exact | 1000 | 200000 | 6306148858 | 0 |
| 5 | 0020–0039 | ix | 1000 | 200000 | 8207531501 | 0 |
| 5 | 0040–0082 | sve | 2130 | 425840 | 14857967392 | 0 |
| 6 | 0000–0003 | exact | 200 | 40000 | 2003215006 | 0 |
| 6 | 0004–0031 | sve | 1400 | 279821 | 17400656125 | 0 |
| **Total** | | | **5730** | **1145661** | **48775518882** | **0** |

[The batch index](index.txt) contains an OK marker, input name, zero-based inclusive start and exclusive end, a 64-bit diagnostic checksum over the actual masks processed, the number of recursive nodes and CPU seconds. [batches.py](batches.py) handles the early ranges and [continue.py](continue.py) handled the later ranges using the executable named skip, which was the vector program for the recorded run. Workers created a temporary file and committed a record only on successful exit. A scheduling deadline guarded the start of late batches. It did not truncate any batch, and every required interval completed.

[certify.py](certify.py) reconstructed the expected file and interval list from the type counts and the file size of 10000 graphs. It verified exact agreement of the set of log names, one record per interval, all boundaries, all 28 entries per input line, end of input, checksums and basic count consistency. No index line is inferred from any other line. The total in [finish.log](finish.log) is 48775518882 nodes in 61888.413 summed CPU seconds for these 1145661 graphs. The 21 high-girth types are additional. The [cross-check](cross.log) repeated a 200-graph interval per file, 23000 inputs in total, using a different implementation variant. [crosscheck.py](crosscheck.py) matched all 115 records in range, checksum, node count and verdict. The variants share the mathematical test and some code.

The negative certificates consist of the exhaustive programs, their arithmetic and coverage proofs and the run records. The index permits checking the partition and reconstructing the individual searches. Checking all negative decisions from scratch requires rerunning the searches. [Replay instructions](REPLAY.md) give the commands. No isomorphism fingerprint, checksum, convergence assumption or external census establishes a negative decision.

## Conclusion

For a putative order-28 solution, the incidence identity forces connectedness. Girth at least seven is excluded by the high-girth replay. At girth five or six the counting inequality forces every local restriction used by the generator. The matching labelled counts show that some stored representative is isomorphic to the graph. The isomorphism transports any decomposition of the complement of the square. The exhaustive search on that representative failed, a contradiction.

Thus 28 is impossible. Together with the two smaller exclusions, the constructions at 10 and 34, and the published existence theorem from 40 onwards, this gives the claimed spectrum.
