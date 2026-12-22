# One source on the square lattice

## Statement and notation

Chang and Shrock, [arXiv:1810.07357v1, p. 24](https://arxiv.org/pdf/1810.07357#page=24), write the following conjectured inequality and specialization (mathematical typography transcribed).

> $`\alpha_0(\Lambda)<\alpha_{0,u,w}(\Lambda)`$  (4.12)
>
> $`\alpha_{0,u,w}(sq)=3`$  (4.19)

As on pp. 3–4, fix one vertex in advance. Write $`A(G)`$ for the number of acyclic orientations with that vertex as **only** source. On a singleton take the count to be one. Use $`B(m,n)=A(P_m\square P_n)`$, where the indices count vertices, both positive. The root choice is immaterial by Lemma 1 below. The limit convention is (1.11), (3.2), (3.4), (4.2), using positive counts.

**Theorem.** The joint limit of $`B(m,n)^{1/(mn)}`$ as $`\min(m,n)\to\infty`$ and the two iterated strip limits exist and agree, including with ordinary periodic conditions on either or both axes. Their common value satisfies

```math
\alpha_0(sq)\le 79^{1/4}<3,
\qquad
\alpha_0(sq)\le 930550^{1/13}<\frac{287829}{100000}.
```

The first estimate is elementary. It holds even for every individual free rectangle. Only the second estimate uses the width-14 certificate. Neither proof uses extrapolation from strip ratios. In particular this does not prove the upper endpoint in (5.10).

## 1. What information is retained by a face

For a walk with a chosen traversal, record the number of its steps that agree with the arrows, counting multiplicity. Call this the forward count. Use the same traversal whenever comparing two orientations. Fix an arbitrary reference direction per edge. Write $`d_e`$ for the indicator of agreement with the reference in the first orientation minus that in the second. Extend $`d`$ to reversed directions by antisymmetry. The difference of forward counts on a walk is the sum of $`d`$ along the walk.

**Lemma 1.** On a connected finite loopless graph, the number of different systems of forward counts on all closed walks realized by acyclic orientations is $`A(G)`$, for any choice of root $`r`$.

*Proof.* Flipping all arrows at a source makes it a sink, preserves acyclicity and leaves every closed-walk count unchanged. Indeed every visit has one agreeing and one disagreeing step through that source. Repeatedly flip any source other than $`r`$ when possible. Between two flips of a vertex each neighbor must flip at least once, by inspection of their edge. The root never flips, so in any prefix each vertex flips at most its distance to $`r`$, by induction along a shortest path. The process terminates. A finite acyclic orientation has at least one source, so now $`r`$ is the unique one.

For uniqueness, if all counts agree, $`d`$ sums to zero on every closed walk. Define $`p(x)`$ as its sum on a path from $`r`$ to $`x`$. Reversing a second path proves independence of path and
$`p(y)-p(x)=d(x,y)`$ on every edge. Along the arrows of the first orientation $`p`$ is nondecreasing, and along the second it is nonincreasing. In a finite acyclic orientation with a unique source every vertex is reachable from it, by following predecessors backwards. If both have unique source $`r`$, we have both $`p(x)\ge p(r)`$ and $`p(x)\le p(r)`$. Hence $`d=0`$. ∎

This is the source-flip or flow-difference description of orientation classes. See the [prior-work discussion](PRIOR.md) for antecedents. It also works componentwise if we define $`A`$ for a disconnected graph as the product of the counts in its components. This extension will only be used for counting classes. Adding vertices or edges to a simple graph cannot decrease this count. Every acyclic orientation extends by ordering the vertices topologically, inserting any new vertices, and directing new edges forward. Distinct old systems remain distinct.

**Lemma 2.** In a free rectangle the vector of forward counts on the unit squares, each traversed counterclockwise, suffices. Thus $`B(m,n)`$ is exactly the number of such vectors realized by *arbitrary* acyclic orientations.

*Proof.* If these vectors agree then the sum of $`d`$ around each square is zero. Define $`p(x,y)`$ by moving east along the bottom from $`(0,0)`$ and then north to $`(x,y)`$. Its northward differences equal $`d`$ by construction. Its eastward differences equal $`d`$ along the bottom, and the square identities propagate this one row at a time. Thus $`d`$ sums to zero on all closed walks. Apply Lemma 1. ∎

In particular, the unit squares can be partitioned into rectangular blocks. The number of possible vectors is at most the product of the counts for the blocks, where a block of $`i`$ by $`j`$ **faces** contributes $`B(i+1,j+1)`$. Restrict any realizing orientation to the edges in the block. It is still acyclic, so Lemma 2 applies regardless of the new local sources. Shared boundary edges cause no overcount problem in this upper bound. The full vector can be read back from the tuple.

## 2. Four faces suffice for strictness

Every face count belongs to $`\{1,2,3\}`$. In a two-by-two block the sum of the four counts is **four plus the forward count around the outer rim**, since the four internal edges each contribute one. The rim is a cycle of length eight, so its count is between one and seven. Thus the two constant patterns of all ones and all threes are forbidden. There are at most $`3^4-2=79`$ choices. No assertion about realizability of the remaining patterns is needed.

Pad the array of $`m-1`$ by $`n-1`$ faces to even side lengths with entries 2. The same exclusions hold in any block meeting the padding. Partition into two-by-two blocks. By the injection in Lemma 2,

```math
B(m,n)\le 79^{\lfloor m/2\rfloor\lfloor n/2\rfloor},
\qquad B(m,n)^4\le 79^{mn}.
```

This proves the desired strict gap since $`79<3^4`$. The [local checker](checks/block.py) additionally establishes that all 79 patterns really occur on the three-by-three vertex grid, with witnesses in [the block certificate](certs/block.txt).

## 3. Limits and boundary conditions

Put $`b(m,n)=\log B(m,n)`$. It is nonnegative and bounded by $`2mn\log 2`$ by counting edges. It is superadditive in either vertex dimension. Indeed two disjoint adjacent rectangles form a spanning subgraph of the larger one, and we use componentwise multiplication and monotonicity from Lemma 1. Alternatively choose the bottom left root in each, and direct every joining edge into the second rectangle, with the second root incident to one such edge. No cycle is introduced and only the first root remains.

Let $`s=\sup_{u,v\ge1} b(u,v)/(uv)`$. For fixed $`u,v`$, disjoint copies give
```math
b(m,n)\ge \lfloor m/u\rfloor\lfloor n/v\rfloor b(u,v).
```
Divide by $`mn`$, take the lower limit, then the supremum. This proves joint convergence to $`s`$. For fixed $`m`$, the same division in one direction shows that $`\lim_n b(m,n)/n=\sup_v b(m,v)/v`$. These limits are themselves superadditive in $`m`$ by taking limits in the superadditivity inequalities. The same one-dimensional argument gives the outer limit $`s`$ after normalization by $`m`$. Interchange the two axes for the other order. Exponentiation gives the claimed limits of rates.

For a periodic width $`m\ge3`$ add the $`n`$ wrap edges. For each, record also the count on the length-$`m`$ cycle it completes along its row. Do likewise with columns for periodic length $`n\ge3`$. If the free face counts agree then we have the potential on the free edges as in Lemma 2. Agreement on each extra cycle extends the difference identity to its wrap edge by telescoping. Thus we still have an injection by Lemma 1. The free-rectangle count is a lower bound by monotonicity. An upper bound is
```math
B(m,n)(m-1)^n(n-1)^m,
```
omitting the respective factor for each unwrapped axis. Indeed the free signatures are among those counted by $`B(m,n)`$, and each cycle of length $`k`$ has at most $`k-1`$ possible counts. The extra terms after logarithm and normalization tend to zero jointly. For fixed $`m`$, with or without the width wrap, the free-length strip has a limit by superadditivity in length as above. Adding the length wrap alone to that graph costs at most $`(n-1)^m`$ by the same potential argument, recording all old closed-walk counts and just the new column cycles. This factor disappears in the length limit. The width wrap costs at most $`\log(m-1)/m`$ in normalized log, which disappears in the outer limit. This covers both orders. Counting all possible choices of the unique source multiplies the count by $`mn`$, immaterial in the same limits.

## 4. Reducing the stronger bound to a matrix inequality

Write $`F_L=B(14,L)`$. For $`m=13j+1`$ partition the faces into $`j`$ strips, each 13 faces across. Lemma 2 gives
```math
B(13j+1,L)\le F_L^j.
```
Consequently if $`F_L\le C R^{L-1}`$ for a constant $`C`$ independent of $`L`$, taking the length limit and then $`j\to\infty`$ gives $`\alpha_0(sq)\le R^{1/13}`$. We will take $`R=930550`$.

Here is an elementary counting rule for computing $`A`$ on **connected** graphs, allowing multiple edges. A pair of oppositely oriented parallel edges counts as a directed cycle, so copies in an acyclic orientation must agree. A loop kills the count. In this rule only, use zero for a disconnected graph, since one source cannot suffice.

For any non-loop edge $`e=ru`$ of a loopless connected graph $`G`$,
```math
A(G)=A(G-e)+A(G/e).
```
Choose $`r`$ as source using Lemma 1. Then $`e`$ points from $`r`$ to $`u`$. After deletion either the sole source remains $`r`$, or precisely $`r,u`$ are sources. The first case is bijective with the orientations counted by the deletion term, since the edge can always be restored out of the source. In the second case merge the two sources to get one source. Splitting the merged source is inverse, as every incident edge points away and every other vertex keeps an incoming edge. Restoring $`e`$ gives no cycle. A parallel copy of $`e`$ makes the second case impossible and produces a loop in the contraction. This also covers bridges with the disconnected convention above. The terminal count with no edges is one exactly for a single vertex.

Equivalently expand edges in any fixed order, making a delete and a contract branch for a non-loop, killing the whole branch for a loop, and requiring a single vertex at the end. Any disconnected intermediate graph has no successful descendant, so does not need an explicit connectivity test. This rule uses only nonnegative integers. It is also the deletion-contraction rule for the signed linear chromatic coefficient in (1.4).

### A row step

At the start of a row the vertices in that row have been introduced, and all horizontal edges of that row are still pending. Contractions so far induce a partition of its 14 sites. All components must still touch these sites, since the only remaining edges to old vertices meet the row. Adjacent sites in the same block mean a pending loop and that state is dropped. Start with the vector $`e_*`$ of mass one at the all-singleton state. Define $`T`$ on column vectors of state weights by the following operations, accumulating multiplicities.

1. Process the 13 horizontal edges from left to right. Equal blocks kill the branch. For different blocks leave them separate on deletion, and unite them on contraction.
2. Introduce a fresh row of singletons. Process the 14 vertical edges from right to left, replacing the old site by the new one in that position. Contraction keeps the partition. Deletion detaches that position as a fresh singleton, unless its old block was a singleton, in which case that component would be stranded and the branch dies.
3. Remove any state with equal adjacent sites of the new row. This test can be made as soon as both sites are new, since a loop cannot become a non-loop by subsequent contractions.

For the final row apply only step 1, and retain the one-block state. Denote this nonnegative linear functional by $`D`$. The invariant is exactly the equivalence relation on active vertices after the preceding contractions. Forgetting the last representative of a component before the end would leave it with no unprocessed incident edge, apart from any loops that already give zero. Conversely every surviving one-block finish merges all vertices. Thus $`F_L=D T^{L-1}e_*`$ for $`L\ge1`$.

### Certificate and exact comparison

The [vector file](certs/strip.txt) contains one positive integer per listed partition. A word gives the blocks in order, equal letters for equal blocks, new letters introduced alphabetically from the left. Unlisted coordinates are zero. The [standalone checker](checks/strip.cpp) establishes
```math
e_*\le v,\qquad T v\le 930550\,v.
```
It reads 41,835 distinct positive coordinates, including the initial partition. It checks all nonzero outputs for containment in the listed support and the strict comparison there. A zero output satisfies the weak inequality automatically. No assumption about exhaustive state generation, planarity of partitions, spectral dominance or irreducibility is required. Positivity gives $`F_L\le (Dv)930550^{L-1}`$, which suffices by the first paragraph of this section. Finally
```math
930550\cdot 100000^{13}<287829^{13}.
```
This integer comparison is checked both by Python and in [Lean](lean/Powers.lean).

**Implementation details for audit.** The C++ verifier stores the least site of each block in four bits per position. Uniting blocks changes the larger representative to the smaller throughout its block. Detaching the least member relabels the rest with their new minimum. The all-zero key (one block) can never result from a successful detachment at width 14, so it can signal failure there. Input numbers have at most 26 digits and accepted weights are at most $`10^{25}`$. Both parsing and multiplication by $`R`$ therefore fit unsigned 128-bit integers. Every accumulated addition checks for overflow before adding. The extra compile-time comparison with $`95/33`$ also fits since both integer sides are below $`10^{27}`$.

The generator uses arbitrary-precision Python integers and a different order. It processes one old site at a time, its horizontal edge to the right if present, then its vertical edge. This allows early loop tests in both pending horizontal chains. It rounds the coordinates of an iterate upwards after division by a common integer to compress the witness. Neither that derivation nor any floating-point diagnostic is used in accepting the certificate. The direct verifier works on the supplied integers.


**Independent signed check.** [The Python verifier](checks/signed.py) stores sets of positions as bit masks. It works in pairs of columns starting at the right. Before replacing the pair it processes the internal horizontal edge and any remaining edge to the left, so no forgotten site has an unprocessed incident edge. An old horizontal edge acts by the identity minus block union. A loop gives cancellation. A vertical edge acts by detachment minus the identity, with a stranded block again contributing zero. A future horizontal loop may be pruned because equality persists until that edge is processed. With input partition $`P`$ and output $`Q`$, each surviving term has contracted $`|P|+14-|Q|`$ edges, where bars here count blocks. Indeed each of the 14 new sites initially adds one block, each contraction joins distinct blocks, and no block closes. Multiplying the input by $`(-1)^{|P|}`$ and the output by $`(-1)^{14-|Q|}`$ cancels this sign term by term. The resulting vector is exactly $`Tv`$, checked against the same comparison using unbounded integers.
