# Counting face circulations on the truncated square lattice

## Statement

For a finite connected graph $G$ and a specified vertex $r$, let $a_0(G,r)$ count acyclic orientations with **exactly** $r$ as source. This is the convention of Chang and Shrock, [§I, pp. 2–3, (1.3)](https://arxiv.org/pdf/1810.11322#page=3). They write $a_0(G)$ because the count is independent of $r$. In [§V, (5.5) and (5.19)](https://arxiv.org/pdf/1810.11322#page=13) the displayed statements are

> $`\alpha_0(\Lambda)<\alpha_{0,u,w}(\Lambda)`$
>
> $\alpha_{0,u,w}((4\cdot8^2))=3^{1/4}\times7^{1/4}=2.140695143$.

The decimal is rounded. The first line is a conjecture of Chang and Shrock. For this lattice the strict inequality already follows from the periodic-tiling corollary on our square-grid page ([`tilings.md`](../acyclic-orientations-square-lattice/tilings.md)). Here we give an explicit constant and a self-contained proof.

**Theorem.** For $m,n\ge1$ let $G_{m,n}$ be the free rectangle of $m$ by $n$ cells of the truncated square tiling. For every root,
```math
a_0(G_{m,n},r)\le
435^{\lfloor m/2\rfloor n}\,3^{(m\bmod 2)n}
\le 435^{mn/2}.
```
The joint limit as $m,n\to\infty$ of the $1/(4mn)$ powers exists, agrees with either iterated limit, and is unchanged by periodic boundary conditions in either or both directions. In particular
```math
\boxed{\alpha_0((4\cdot8^2))\le435^{1/8}<441^{1/8}=21^{1/4}.}
```
This leaves the sharper strip inference in their (4.2) unproved here.

## 1. Why counts around cycles suffice

Fix a reference direction on each edge of a finite connected graph. Write $f_e=1$ for agreement and $0$ for disagreement with the reference. The **record** of a traversed cycle is the number of edges pointing along the traversal. For two orientations the difference of the records is the signed sum of $f-g$ along the cycle, with signs from the reference directions.

The cycle invariants and rooted representatives used here are classical. See Gioan, *Enumerating degree sequences in digraphs and a cycle-cocycle reversing system* (2007), [Macauley and Mortveit, p. 14](https://arxiv.org/pdf/0802.4412#page=14), and the [discussion of cycle bases and $c$-orientations](https://link.springer.com/article/10.1007/s00453-020-00751-1). We give the argument to specify precisely what happens at cuts and seams.

Two orientations have identical cycle records if and only if their difference is a gradient,
```math
f_{uv}-g_{uv}=t(v)-t(u)
```
on every reference edge $uv$. One direction telescopes. In the other, define $t$ by integrating the difference on a path from a fixed vertex. This is well-defined since closed walks split into simple cycles and canceling backtracks. For a plane graph the sums on bounded faces suffice. The sum on any simple cycle is, up to sign, the sum on the faces inside, with opposite contributions on every internal edge. This argument also works with boundary walks if edges repeat.

If $f$ and $g$ are acyclic with unique source $r$, each vertex is reachable from $r$ in each orientation. Indeed, following predecessors must terminate at a source. The gradient formula makes $t$ nondecreasing along arrows of $f$ and nonincreasing along arrows of $g$. Both reachabilities give $t(v)=t(r)$ for all $v$, proving $f=g$.

Conversely, every cycle record vector of an acyclic orientation has a representative with unique source $r$. Let $R$ be the vertices reachable from $r$, including $r$. If $R$ is proper, all edges crossing the cut enter $R$. Reverse them all. The orientation remains acyclic because all crossing edges now leave $R$, and each cycle has equally many crossings in both directions along its traversal. Thus all records are unchanged. Every old path from $r$ stays within $R$ and survives. By connectedness a new vertex becomes reachable. Iterate until all vertices are reachable. Acyclicity then makes $r$ the only source. This proves existence, uniqueness and root independence.

We will also use a consequence for disjoint pieces. For pairwise vertex-disjoint connected subgraphs of a connected graph $G$, the product of their $a_0$ counts is at most $a_0(G)$. Select a rooted orientation in each, choose a total order extending each acyclic orientation, concatenate the orders, and include the remaining vertices in any order. Orient all edges forward, then take the rooted representative on $G$. The records of cycles internal to each piece recover its chosen orientation. This gives an injection, including when extra edges join vertices already in a piece.

## 2. A forbidden pair of extreme records

Truncating each vertex of the ordinary square grid leaves a cell with four ports $N,W,S,E$ in counterclockwise order, joined in that cycle. For $`0\le x<m`$, $`0\le y<n`$ use one such cell at $(x,y)$. Join $E_{x,y}$ to $W_{x+1,y}$ and $N_{x,y}$ to $S_{x,y+1}$ whenever both cells are present. These are all edges. Each old unit plaquette gives an octagon, since each corner is cut off by one square edge. Thus the bounded faces are the $mn$ squares and the $(m-1)(n-1)$ octagons. No constraint or record on the exterior face is required.

Use counterclockwise records throughout. Let $S_{x,y}$ now denote the square record and $O_{x,y}$ the octagon record indexed by its southwest cell. Acyclicity gives
```math
1\le S_{x,y}\le3,\qquad 1\le O_{x,y}\le7
```
since both extremes $0$ and the full face length would be directed cycles.

Consider the square at $(x+1,y)$ and the octagons at $(x,y)$ and $(x+1,y)$ when both exist. They meet at the north port of the square. The octagons share the vertical link there, and each shares one of the two square edges incident there. These are all three shared edges. Each contributes once to the sum of the three records, whichever way it points. The other $4+8+8-2\cdot3=14$ edges form the outer boundary, traversed consistently. Indeed, removing the two sides incident at the common port from each face leaves three paths connecting the three neighbors of that port in a ring. The boundary cannot be directed in either sense. Hence
```math
3<S_{x+1,y}+O_{x,y}+O_{x+1,y}<17.\qquad\text{(1)}
```
Equivalently, the two triples $(1,1,1)$ and $(3,7,7)$ are excluded from the box of $3\cdot7^2$ potential records. This gives **at most** 145 triples. No sufficiency assertion about local constraints is needed.

For an alternative verification, take an integer topological ranking $h$ of the vertices with range of length less than $M$. On an edge traversed from $u$ to $v$, replace its indicator of agreement by that indicator plus $(h(u)-h(v))/M$. The result is strictly between zero and one, opposite traversals add to one, and cycle records are unchanged. This gives (1) by summing over the uncanceled edges. This is the version formalized in Lean.

## 3. Packing the exclusions

Pad the octagon array to the full cell rectangle with the value $4$ for every missing entry, namely the last row or last column. With a padded entry neither excluded triple is possible, so (1) still holds for any adjacent pair of cells in a row.

Pair the columns $0,1$ then $2,3$ and so on. For each pair $x,x+1$ and each row $y$, encode the two square and two padded octagon records by the left square record and the triple in (1). The number of choices is at most
```math
3(3\cdot7^2-2)=435.
```
If $m$ is odd the unpaired last column has only square records to store, at cost at most $3^n$. Every bounded face has been recorded, so §1 gives the first inequality of the theorem. Since $3^2\le435$ it gives the second as well. The saving is exponential in area even though only one family of local constraints was used.

**The constant is not optimised.** Using (1) at every interior square of a row, and not only at every second one, gives for $m\ge2$

```math
a_0(G_{m,n})\le\bigl(9\cdot\mathbf 1^{T}M^{m-2}\mathbf 1\bigr)^{n-1}\,3^m,
```

where $M$ is the $7\times7$ matrix with all entries 3 except the two diagonal entries for a pair of equal extreme records (both 1 or both 7), which are 2. Its characteristic polynomial is $`x^4(x+1)(x^2-20x-15)`$, so $`\alpha_0\le(10+\sqrt{115})^{1/4}<2.13363`$. This variant is due to the AI referee and is not part of the Lean proof.

## 4. The limit and the ends

Write $A(m,n)=a_0(G_{m,n})$. By §1, packing disjoint copies of an $a$ by $b$ rectangle gives
```math
A(m,n)\ \ge\ A(a,b)^{\lfloor m/a\rfloor\lfloor n/b\rfloor}.
```
For each fixed $a,b$ this bounds the joint lower limit of $A(m,n)^{1/(4mn)}$ from below by $A(a,b)^{1/(4ab)}$. The supremum of those lower bounds also bounds every term from above. This proves convergence, with no requirement on the aspect ratio. The same argument with one dimension fixed gives the one-dimensional strip limit and identifies it with the supremum over lengths. The free iterated limits therefore equal the joint one. All normalizations use the four actual vertices per cell.

For periodic boundaries, add the missing links from the last column to the first, or from the last row to the first, or both. We may assume a wrapped dimension is at least three. The following comparison works for **any** connected spanning subgraph $H$ of a graph $G$. For each extra edge $e$, choose a path of length $d_e$ in $H$ between its ends. Then
```math
a_0(H)\le a_0(G)\le a_0(H)\prod_{e\in E(G)\setminus E(H)} (d_e+1).
```
The lower bound is the one-piece construction in §1. For the upper bound, record all cycle data on $H$ and the record of each path closed by its extra edge. The former have at most $a_0(H)$ possibilities by normalization, and each new cycle of length $d_e+1$ has at most $d_e$ possibilities, so the displayed slightly looser bound holds. Agreement on $H$ supplies a potential on all vertices, and agreement on each new cycle forces that same potential difference on the extra edge. Hence the data are injective on rooted orientations. On a wrapped graph the bounded-face records alone do not determine the orientation, which is why the extra seam cycles are recorded.

For a horizontal wrap there is a path in its row with $m-1$ links and two edges per cell, of length $3m-1$. The vertical analogue has length $3n-1$. The multiplicative cost over the free rectangle is at most $(3m)^n(3n)^m$, whose logarithm divided by $4mn$ tends to zero. This proves the same joint limit.

For the iterated limit take length $m$ first. With either transverse boundary condition and open ends, the packing argument with fixed $n$ still works because transverse links are internal to each piece. The normalized terms are bounded, for example by the trivial $2^{3/2}$ from maximum degree three. Closing the ends multiplies the count by at most $(3m)^n$, negligible as $m\to\infty$ even at fixed $n$. The transverse wrap alone costs at most $(3n)^m$, so its effect on the per-vertex rate is at most the factor $(3n)^{1/(4n)}$ tending to one in the second limit. Exchange the axes for the other order. These comparisons treat sources on the seam exactly as elsewhere. If one sums over all choices of the unique source, the extra factor $4mn$ has limiting per-vertex factor one.

Thus the strict inequality holds for the lattice limit in the sense of [Chang and Shrock, §§II–III](https://arxiv.org/pdf/1810.11322#page=5). No ratio monotonicity or inference from a finite list of widths enters the proof.

## 5. Other planar cut shapes

For completeness, the same limit holds for finite connected subgraphs of the infinite tiling whose number of vertices of degree less than three is little-oh of their order. This allows partial cells along slanted cuts. Here is a block comparison that avoids any assumption on the number of holes.

Fix an integer $k$ and partition the infinite lattice into $k$ by $k$ cell boxes. Use every box contained in the subgraph with all internal edges present. Put all remaining vertices in singleton pieces. Write $N$ for the order, $B$ for the number of full boxes and $U=N-4k^2 B$. For fixed $k$, each box contributing to $U$ contains a deficient vertex. Indeed a missing internal edge with both endpoints present witnesses deficiency, and if some vertices are missing use a path in the box from a present vertex to a missing one. Thus $U=o(N)$.

For each full box store its cycle data, with at most $A(k,k)$ possibilities. Fix one representative for each possible data vector. The restricted orientation minus its representative is a gradient by §1. Normalize the potential to zero at a fixed port. Its absolute value is at most $4k^2$ by integration on simple paths. Store its values at the at most $4k$ ports with external links, and also store the arrows on all edges between pieces. There are at most $4kB+3U$ such edges. This encoding is injective on rooted acyclic orientations. In fact two orientations with identical data differ by a gradient on each box with potential zero on the indicated ports. Take potential zero on singletons. The potentials fit globally since all edges between pieces have zero difference. Apply §1.

Consequently the subgraph count lies between
```math
A(k,k)^B \quad\text{and}\quad
A(k,k)^B (8k^2+1)^{4kB} 2^{4kB+3U}.
```
The lower bound again follows by packing. First let $N$ tend to infinity at fixed $k$. The upper and lower normalized logarithmic bounds differ in the limit by at most $\log(2(8k^2+1))/k$. Letting $k$ tend to infinity gives the claimed limit by §4.
