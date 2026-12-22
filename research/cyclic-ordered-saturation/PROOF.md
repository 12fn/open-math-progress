# Cyclic saturation of linked matchings: proofs

The [README](README.md) explains the question in plain language and has the credits and the checking status. In short:

* **Section 2 (hand proof).** Bounded cyclic saturation for $`\Gamma_{\{a,a,0\}}`$, $`a\ge1`$, and the value 35 at ten vertices for the matching $`04,12,38,56,79`$, which is the case $`a=1`$.
* **Section 3 (computer search).** The value 31 at eleven vertices, and a host with 31 edges for every larger size.
* **Section 4 (hand proof).** A family with at least five links. Its linear half is partly known.

For fewer than ten vertices the number is $`\binom n2`$. For all $`n\ge11`$ it is between 4 and 31. Nothing here is checked in Lean and no human expert has reviewed it.

## 1. Source and conventions [citation]

Vladimir Bošković and Balázs Keszegh, [Saturation of Ordered Graphs](https://doi.org/10.1137/22M1485735), SIAM J. Discrete Math. 37 (2023), 1118–1141. Numbering here follows [arXiv:2203.05307v1](https://arxiv.org/pdf/2203.05307). In [Section 5, p. 29](https://arxiv.org/pdf/2203.05307#page=29) the authors explain that their ordered witness for $`\Gamma_{\{1,1,0\}}`$ already contains a cyclic copy and conclude

> so for this graph we do not know the answer in the cyclic case.

[Problem 42, p. 30](https://arxiv.org/pdf/2203.05307#page=30), with a circle subscript for the cyclic symbol, asks

> Is it true for every ordered graph $`G`$ that $`\operatorname{sat}_{\circ}(n,G)=O(\operatorname{sat}_{<}(n,G))`$?

By pp. 2–3 and 23, the host must avoid the pattern as an order-preserving subgraph and every missing edge must create a copy. Minimize its edge count. We use simple graphs and clockwise order, allowing rotations of the selected vertices. Copies may have extra edges. Reflection of both pattern and host preserves the answer.

Definitions 14–15 (p. 13) give this word for a linked matching on $`k\ge3`$ links. For $`i=1,\dots,k`$ write the opening of link $`i`$, the closing of $`i-1`$ if present, then $`m_i`$ consecutive disjoint pairs (minedges). Finish by closing $`k`$. Thus the target has word $`1\,f\,f\,2\,1\,g\,g\,3\,2\,3`$, with the edges above in zero-based coordinates. Two chords cross if their ends alternate. The crossing graph on the links is a path and the minedges cross nothing.

**Known before.** Theorem 20 and Claim 23 give bounded **linear-order** saturation for the target. Section 5 already gives cyclic boundedness for $`(0,1,0)`$ and $`(1,0,1)`$. Theorem 41 gives bounded semisaturation here, allowing existing copies. Theorem 30 gives the cyclic dichotomy and the duplication of adjacent isolates. Theorem 39 uses greedy completion. We use both ideas. In particular, a pattern-free finite core with a gap of isolates suffices if adding any edge touching the gap creates a copy. Fill in core edges greedily while avoiding the pattern. For matchings one need only check one or two isolates, since all unused isolates can be ignored. All bounds for a fixed pattern concern large enough hosts. Any pattern with at least two edges has ordered saturation at least one for large hosts, so cyclic boundedness implies the comparison for every cut.

## 2. A core with a range of distances deleted [hand]

Take $`\Gamma_{\{a,a,0\}}`$, $`a\ge1`$. Put $`L=2a+3`$, so the pattern has $`2L`$ vertices. Write its links as $`AC,BE,DF`$ in the clockwise order $`A,B,C,D,E,F`$ with the two sets of minedges between $`A,B`$ and $`C,D`$. The forward lengths of the links are $`L-1,L,2`$. Use a core of $`C_0=3L-5`$ vertices and keep exactly the pairs at cyclic distance 1 or at least $`L-2`$ **measured on the core**. Insert any number of consecutive isolates in one gap.

A copy must use core vertices only. It skips $`L-5`$ of them, so the forward length of $`DF`$ would be between 2 and $`L-3`$, impossible. Conversely any deleted core edge can play $`DF`$. Orient it along its shorter arc of length $`d`$, skip $`d-2`$ vertices between $`D,E`$ and the remaining $`L-5-(d-2)`$ between $`F,A`$. Both arcs of either long link still have length at least $`L-1`$, and minedges are intact. Describing skips in pattern gaps specifies a placement by walking around the core from the prescribed endpoint.

For one isolate, temporarily count it in the circle of size $`3L-4`$. We must skip $`w=L-4`$ core vertices. Let $`d`$ be the smaller distance between the new endpoints in this circle. In the following placements the isolate occupies whichever endpoint the indicated clockwise arc requires. Every surviving long link has both arcs of core length at least $`L-2`$, since removing the isolate loses at most one step.

* For $`d=1`$ use a minedge. Skip all $`w`$ between $`D,E`$.
* For $`2\le d\le L-2`$ use $`DF`$ as above with $`d-2`$ skips between $`D,E`$ and all remaining skips between $`F,A`$.
* For $`d=L-1`$ use $`AC`$ with all skips between $`D,E`$.
* For $`L\le d\le\lfloor(3L-4)/2\rfloor`$ use $`BE`$, **always putting the isolate at $`B`$**. The clockwise distance from the isolate to its partner is some $`z\in[L,2L-4]`$. Put $`z-L`$ skips between $`D,E`$ and the rest between $`E,F`$.

Whenever $`DF`$ is retained, its forward length is $`2+w=L-2`$ and the other arc is longer. No skip splits a minedge. For two isolates use them as a minedge, skipping $`L-3`$ core vertices between $`D,E`$. Now $`DF`$ has forward length $`L-1`$. Choose a minedge between $`C,D`$. The short arc $`A`$ to $`C`$ loses nothing, the other gains all skips, and the arc $`B`$ to $`E`$ has length at least $`L-2`$ even after the loss. The other arc of $`BE`$ loses nothing. This proves saturation.

For $`a=1`$ this is the complete graph on ten vertices with exactly the ten distance-two pairs deleted. Thus 35 edges suffice from ten onward. The lower bound 4 follows by completing a five-edge pattern with one addition. For fewer than ten vertices only a complete host works. At ten there are at most ten rotated copies in the complete host. Each missing edge needs a different copy in which it alone is missing. This gives $`45-10=35`$ as a lower bound.

## 3. Eleven vertices [exact finite computation]

The minimum is 31. Both bounds rest on computer checks: the upper bound on a direct test of one host, the lower bound on an exhaustive search. [check.py](check.py) lists the 24 missing edges of a witness and checks the definition by assigning the selected vertices in increasing order for every rotation. It rejects any existing copy and requires a copy missing just each requested edge. It also checks the small cores and samples from Section 4. See [check.out](check.out).

**The same 31 edges work for every larger size.** Take that eleven-vertex witness on labels 0 through 10. Insert a gap of isolates after 10. Original core additions work as before. Here are placements for an isolate labeled 11 and a partner in the core. Omit the indicated labels from 0 through 11 and rotate the remaining increasing list left by the stated number of places. Use the five edges on zero-based positions in the resulting list.

| partner | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| omit | 8,9 | 5,10 | 1,10 | 8,9 | 8,9 | 4,9 | 1,5 | 9,10 | 7,10 | 7,8 | 2,4 |
| rotate | 4 | 2 | 2 | 9 | 1 | 1 | 1 | 0 | 0 | 0 | 3 |

For two isolates label them 11 and 12 in order, omit 2, 7 and 9, and rotate left by 3. Other isolates play no role. The checker verifies all additions at 11, 12 and 13 vertices independently of this table. This proves the upper bound 31 for all larger sizes. No optimality beyond eleven is inferred.

Here is the entire lower bound algorithm in [exact.cpp](exact.cpp). Number the pairs lexicographically. For each ten-subset and rotation, store for each edge $`e`$ of the resulting copy the set of its four companions, called a support. Represent sets by unsigned 128-bit masks. Use disjoint sets $`P,M`$ of forced present and missing edges. Initially assign the eleven edges of distance three in all ways up to rotation by keeping the least cyclic binary strings. Every graph has a representative. No reflection reduction is used.

1. Ignore supports meeting $`M`$. An edge outside $`P`$ with no remaining support must be present. Reject a conflict. A support contained in $`P`$ forces the corresponding edge absent. For any forced missing edge every member of the intersection of its remaining supports is forced present.
2. Repeat until stable. These steps only assign previously undecided bits, except for detecting conflicts. A missing edge with an already complete support needs no additional assignments. If $`|P|`$ reaches the best verified size, prune.
3. Split on an undecided edge of least remaining support count, considering both choices. At full assignments check every present edge for a fully present support and reject if found. Missing edges have already passed saturation, since all remaining supports now lie in $`P`$.

The recursion covers every possible improvement by induction on the number of free bits. [exact.out](exact.out) gives 1,550,682 calls at eleven and 32,594 at ten. The cap aborts with a nonzero exit and no optimum if reached. No floating-point computation or solver is needed.

## 4. Longer paths of links [hand]

Let

```math
 k\ge5,\qquad (m_1,m_2,m_3)=(0,0,1),\qquad m_{k-1}=m_k=0,
```

with all other entries arbitrary nonnegative integers. Then the linear and the cyclic saturation are both bounded.

**What was known.** For at least eight links with $`m_{k-2}\in\{0,1\}`$, and for the reflections, the linear half is Corollary 29 of the authors. The linear half is an addition only for five to seven links, or for $`m_{k-2}\ge2`$. We found no earlier proof of the cyclic half. With it, both families of Corollary 29 satisfy Problem 42.

The construction below adapts Definition 24 and the witness in Theorem 27, Figure 11. We specify the two deletions and the three added edges explicitly and give a separate verification. The new cyclic issue is a copy across the cut.

Let $`p`$ be the number of pattern vertices. Use zero-based coordinates before inserting isolates. Place a left copy $`L`$ with the **last** link and its ends removed on $`0,\ldots,T=p-3`$, and a right copy $`R`$ with the **first** link and its ends removed on $`x=T-1,\ldots,x+p-3`$. Denote surviving links by their original indices. Write $`u`$ for the right endpoint of $`L_{k-3}`$, and $`z`$ for the right endpoint of $`R_4`$. These are the local coordinates, with $`s=m_{k-2}`$. For $`k=5`$ the links $`L_{k-3}`$ and $`L_2`$ are the same and $`s=m_3=1`$, so $`u=4`$ and the formulas agree.

```math
\begin{aligned}
 L_1&=(0,2), &L_2&=(1,4),\\
 u&=T-3-2s, &L_{k-2}&=(u-1,x), &L_{k-1}&=(T-2,T),\\
 R_2&=(x,x+2), &R_3&=(T,x+6), &R_4&=(x+5,z).
\end{aligned}
```

In particular $`R`$ has a minedge $`(x+3,x+4)`$. Add

```math
 a=(1,T-2),\qquad b=(u,x+3),\qquad c=(x+2,z).
```

Insert a block of isolates strictly between $`x`$ and $`T`$.

**New edges touching the block.** For an isolate $`v`$ and $`w<x`$, use $`wv`$ as the first link with $`R`$ supplying the rest. For $`w>T`$ use the last link and $`L`$. If $`w`$ is $`x,T`$ or another isolate, use $`vw`$ as the minedge in link three. Use $`L_1,a,b,c`$ as links one through four and retain from $`R`$ all subsequent links and the decorations from link four onward. Indeed the first nine selected vertices are $`0,1,2,u,T-2`$, the two new endpoints in order, then $`x+2,x+3`$. They have exactly the required order, and the remaining selected vertices start after $`x+3`$.

**Avoidance in linear order.** Ignore isolates. Without $`b`$ the only crossing between the two sides is $`L_{k-1}`$ with $`R_2`$. If both occur, their neighbors $`L_{k-2}, R_3`$ are blocked by shared endpoints, as are $`a,c`$. Thus the crossing component has just two links. Otherwise the connected path of links lies on one side. All minedges of a linear copy must lie within its link span, and neither side has $`p`$ vertices.

With $`b`$ present, $`L_{k-3}`$ is blocked. If $`a`$ is absent, only $`L_{k-2}`$ can precede $`b`$ as a link in its crossing component. All earlier left links have lost their only route to it. Thus $`b`$ would be link one or two (it crosses $`L_{k-2}`$ if that link is used). It cannot be a minedge either, since then a containing link would have to span both sides, which no other edge does from before $`u`$ to beyond $`x+3`$. Only $`p-6`$ vertices follow its end, fewer than the $`p-5`$ needed even for link two.

If $`a,b`$ are both present they cross, so are consecutive links. As only one vertex precedes $`a`$, and $`b`$ cannot be link two, they must be links two and three. Link four must start strictly between $`T-2`$ and $`x+3`$ and end after $`x+3`$. The only choices are $`R_3`$ and $`c`$. In neither case is there an edge strictly between $`T-2`$ and the start of link four to play the required minedge. This proves linear avoidance.

**Avoidance across the cut.** Mark the ends of the original links on both sides and also $`x+3`$. Only marked vertices can serve as link endpoints, since all other vertices are incident only to a consecutive pair or isolated. Every host edge other than $`a`$ has at most four marked vertices strictly between its ends. Indeed ordinary links contain at most two other link ends on their side plus the extra mark, and the overlap is just the two already marked vertices. Between the ends of $`b`$ the only possible marks are $`T-2,x,T,x+2`$. Between those of $`c`$ there are only $`x+3`$, the start of $`R_4`$, the end of $`R_3`$ and the start of $`R_5`$.

Every gap of the pattern except the final-to-initial gap is inside the forward span of a link. If that span wraps across the host cut, the opposite, nonwrapping arc of the link contains at least $`2k-4`$ other link ends, since at most two are on its forward arc. Hence only $`a`$ could wrap. The cut then passes through just one link, so is outside every overlap with adjacent links. If this is a terminal link or an undecorated internal link, its opposite arc has length at least $`p-3`$ in pattern steps. But $`a`$ has length $`p-6`$ in the host with unused isolates removed.

For a decorated internal link $`i`$, the gap of the cut must lie between the closing of $`i-1`$ and the opening of $`i+1`$. If the cut splits a minedge, its second end and the opening of $`i+1`$ would both have to precede vertex 1, which is impossible. After the cut and before vertex 1 there must therefore be the opening of $`i+1`$, before the closing of $`i`$ at vertex 1. It must use vertex 0, whose only edge is $`L_1=(0,2)`$. Its only possible crossing in the selected matching is $`a`$, because every crossing requires the endpoint 1. Thus $`i+1=k`$, contradicting $`m_{k-1}=0`$. This excludes every rotation.

Greedy completion on the $`2p-6`$ core vertices now proves the assertion in both orders. Reflection also works. Problem 42 for arbitrary ordered graphs stays open.
