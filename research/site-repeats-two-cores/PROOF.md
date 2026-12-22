# Splitting alignment sites between a fixed number of cores: proofs

The [README](README.md) explains the question in plain language and has the credits and the checking status. In short:

* **Section 2:** a gadget and an exact formula for the load of a core.
* **Section 3:** Minimum Bisection, the source of the hardness, and a small repair of the citation.
* **Section 4, Theorem 1:** two cores.
* **Section 5, Theorem 2:** every fixed number of cores.
* **Section 6, Theorem 3:** the number of cores as part of the input. This is the easy case.
* **Section 7:** few rows. This is standard and not new.
* **Section 8:** a small gadget with all numbers, and remarks.

All proofs are by hand. Nothing here is checked in Lean, and no human expert has reviewed it.

## 1. The problem

An *alignment* is a table of letters. Its rows are the taxa and its columns are the *sites*. A rooted binary tree is given whose leaves are the rows. For an inner node q, the *partial site* of a site at q is its column restricted to the rows below q. Two sites are *repeats* of one another at q if their partial sites at q are equal. For a set B of sites let

```math
\mathrm{load}(B)=\sum_{q\ \text{inner node}}\bigl(\text{number of different partial sites at } q \text{ among the sites in } B\bigr).
```

The root is an inner node and is counted.

> **SITE DISTRIBUTION.** *Given:* an alignment, a rooted binary tree on its rows, a number c of cores, and a number T. *Question:* can the sites be split into c blocks, each with load at most T?

This is the decision version of the problem in Sections II and III of Baar and coauthors, for a single partition of the alignment and a given tree. There is no condition on the number of sites in a block. In the source every block must be nonempty. In Sections 4 to 6 it makes no difference whether empty blocks are allowed, because the proofs show that all blocks have the same size.

The problem is in NP: the split is the certificate, and its loads can be computed in polynomial time.

The tree is part of the input: it is given and is not to be searched for. This does not mean one tree for all inputs. For one tree the number of rows is fixed too, and if the set of letters is also fixed, Section 7 applies.

## 2. The gadget

Let the sites be 0, 1, …, N − 1 with $`N\ge2`$, and let $`T_1,\dots,T_L`$ be a list of sets of sites, repetitions allowed. Put $`b=\lceil\log_2N\rceil`$ and

```math
R=N(b-1)+1 .
```

Build an alignment with the two letters A and C, and a tree, as follows.

* **Code part.** Take b rows. Row i has C at the sites whose i-th binary digit is 1, and A elsewhere. Join them one after another along a path, with b − 1 inner nodes. The binary numbers of the sites are different. So **at the top of the code part, and at every node above it, all sites have different partial sites.**
* **Test part.** Go through the list $`T_1,\dots,T_L`$ and repeat the whole list R times. For each set T take one row with C on T and A elsewhere, and one row with A everywhere. Join the two in a *cherry*, that is, under a common parent. Then join the current root and the cherry under a new root.

The tree is a long path with cherries hanging from it. The alignment has $`b+2LR`$ rows and N columns, and all columns are different.

Take a block B with $`s\ge1`$ sites. (An empty block has load 0.) The nodes contribute as follows.

* Each new root contributes s, because the code part separates all sites.
* The cherry of T contributes 1 if B lies inside T or misses T, and 2 if B meets T but does not lie inside it.
* The code nodes contribute in total between 0 and $`s(b-1)\le N(b-1)=R-1`$.

Hence

```math
\mathrm{load}(B)=R\,\bigl(Ls+L+t(B)\bigr)+r(B),\qquad 0\le r(B)\le R-1, \qquad(1)
```

where $`t(B)`$ is the number of sets on the list that meet B and do not contain it. The factor R only serves to make the code part negligible.

**Lists from graphs.** Let H be a graph on the N sites whose edges e have positive integer weights $`w(e)`$. Let $`d(v)`$ be the weighted degree of v, and let D be an integer with $`D\ge d(v)`$ for all v. Put on the list

* each edge e, as a set of two sites, $`2w(e)`$ times,
* each single site $`\{v\}`$, $`D-d(v)`$ times.

Since $`\sum_e 2w(e)=\sum_v d(v)`$, the list has length $`L=ND`$. Let $`\mathrm{cut}(B)`$ be the total weight of the edges with exactly one end in B.

**Lemma 1.** If B has $`s\ge3`$ sites, then

```math
\mathrm{load}(B)=R\,\bigl(L(s+1)+Ds+\mathrm{cut}(B)\bigr)+r(B),\qquad 0\le r(B)\le R-1 .
```

*Proof.* No set on the list has more than two sites, so none contains B. Therefore $`t(B)`$ counts the sets that meet B. The single sites give $`\sum_{v\in B}(D-d(v))=Ds-\sum_{v\in B}d(v)`$. The edges give twice the total weight of the edges that touch B. The sum $`\sum_{v\in B}d(v)`$ counts edges inside B twice and edges leaving B once, so

```math
2\,w(\text{edges touching }B)=\sum_{v\in B}d(v)+\mathrm{cut}(B).
```

Together $`t(B)=Ds+\mathrm{cut}(B)`$. Insert this in (1). ∎

So for blocks of equal size the load measures the cut, up to a small remainder. The single sites on the list are there to cancel the degrees.

## 3. Minimum Bisection

> **MINIMUM BISECTION.** *Given:* a simple graph G with an even number n of vertices, and a number k. *Question:* can the vertices be split into two halves of size n/2 with at most k edges between them?

This is NP-complete. The usual reference is Garey, Johnson and Stockmeyer 1976, Theorem 1.3 (p. 242). **Their statement has two distinguished vertices s and t that must lie in different halves.** The version without them follows from the same proof. We write it out.

Garey, Johnson and Stockmeyer prove (Theorem 1.2, p. 240) that SIMPLE MAX CUT is NP-complete: given a simple graph G and a number W, can its vertices be split into two sets with at least W edges between them? Let G have n vertices. Add n isolated vertices and take the complement G′ of the result, a simple graph with 2n vertices. Split the vertices of G′ into two halves, and let S be the set of vertices of G in the first half. Among the n² pairs with one vertex in each half, the pairs that are not edges of G′ are the edges of G between S and the other vertices of G. So

```math
\text{edges of }G'\text{ between the halves}=n^2-\mathrm{cut}_G(S).
```

Every set S of vertices of G occurs, because one can fill up the first half with $`n-|S|`$ of the added vertices. Hence G has a cut with at least W edges exactly if G′ has a bisection with at most $`n^2-W`$ edges.

We may assume two things in what follows. First, $`n\ge6`$, since smaller graphs can be decided directly. Second, $`k\le n^2/4`$, since no bisection has more than n²/4 edges between the halves, so k may be replaced by $`\min(k,n^2/4)`$, rounded down.

## 4. Two cores

**Theorem 1.** SITE DISTRIBUTION is NP-complete for $`c=2`$ cores and alignments with two letters.

*Proof.* Let G and k be an instance of Minimum Bisection with $`n\ge6`$ and $`k\le n^2/4`$. Put $`h=n/2`$. Use the gadget with the vertices as sites, $`N=n`$, with the graph $`H=G`$, all weights 1, and $`D=n`$. Then $`L=n^2`$. Put

```math
M=L(h+1)+Dh=n^2(h+1)+nh,\qquad T=R\,(M+k+1)-1 .
```

*A bisection gives a split.* Let the two blocks be the halves of a bisection with at most k edges between them. Both have $`h\ge3`$ sites. By Lemma 1 both loads are at most $`R(M+k)+R-1=T`$.

*A split gives a bisection.* Let both loads be at most T. Suppose that the blocks have different sizes. Then one of them has $`s\ge h+1`$ sites, and by Lemma 1 its load is at least

```math
R\,\bigl(L(h+2)+D(h+1)\bigr)=R\,(M+L+D)=R\,(M+n^2+n)>R\,(M+k+1)-1=T,
```

a contradiction. So both blocks have h sites. Then $`R(M+\mathrm{cut}(B))\le T<R(M+k+1)`$, and therefore $`\mathrm{cut}(B)\le k`$.

*Size.* There are n sites and $`b+2n^2R=O(n^3\log n)`$ rows. ∎

It follows that the optimisation version, to find a split with the smallest possible largest load, is NP-hard for two cores.

## 5. Every fixed number of cores

**Theorem 2.** For every fixed $`c\ge2`$, SITE DISTRIBUTION with c cores and two letters is NP-complete.

*Proof.* Let $`c\ge3`$, and let G, k, n, h be as before. Let H consist of G, with all weights 1, and of $`c-2`$ separate cliques on h new vertices each, in which every edge has the weight $`k+1`$. So H has $`N=ch`$ vertices. Take

```math
D=\max\bigl(n,\ (h-1)(k+1)\bigr),\qquad L=ND,\qquad M=L(h+1)+Dh,\qquad T=R\,(M+k+1)-1 .
```

No weighted degree is larger than D, so the gadget can be built. All numbers are polynomial in n.

*A bisection gives a split.* Take the two halves of G and the $`c-2`$ cliques as blocks. All have $`h\ge3`$ sites. The halves have a cut of at most k, the cliques have cut 0. By Lemma 1 all loads are at most T.

*A split gives a bisection.* Let all loads be at most T. If the c blocks do not all have h sites, one has at least $`h+1`$, and its load is at least $`R(M+L+D)`$. Here $`L=chD\ge n^2>k`$, so this is more than T. Hence every block has h sites, and as before $`\mathrm{cut}(B)\le k`$ for every block B. If a block contained some but not all vertices of one of the cliques, its cut would be at least $`k+1`$. So each clique lies in one block and fills it. The other two blocks split the vertices of G into halves with at most k edges between them. ∎

## 6. The number of cores in the input

If c is part of the input, as in the source, hardness has a shorter proof, which uses only single sites as tests. It does not give Theorems 1 and 2, because the numbers below are written in unary and the number of cores grows.

> **3-PARTITION.** *Given:* a positive whole number B and 3m positive whole numbers $`a_1,\dots,a_{3m}`$ with $`B/4<a_i<B/2`$ and sum mB. *Question:* can they be divided into m triples, each with sum B?

This is NP-complete even if all numbers are bounded by a polynomial in m, that is, *strongly* NP-complete (a standard fact from the textbook of Garey and Johnson).

**Theorem 3.** SITE DISTRIBUTION with two letters and with c in the input is NP-complete.

*Proof.* We may assume $`m\ge2`$. Take c = m cores, one site for each of the 3m numbers, and the gadget with the set $`\{i\}`$ on the list $`a_i`$ times. The list has length $`L=mB`$. By (1) a block Z with $`s\ge2`$ sites has the load

```math
R\,\Bigl(L(s+1)+\sum_{i\in Z}a_i\Bigr)+r(Z),\qquad 0\le r(Z)\le R-1.
```

Put $`T=R(4L+B)+R-1`$. If the numbers can be divided as required, the triples are blocks with load at most T. Conversely let all loads be at most T. A block with at least 4 sites has load at least $`5RL`$, and this is more than T because $`L=mB\ge B+1`$. So every block has at most 3 sites. There are 3m sites and m blocks, so every block has exactly 3, and its sum is at most B. The sums add up to mB, so each is B.

*Size.* There are 3m sites and $`b+2mBR`$ rows with $`R=3m(b-1)+1`$. This is polynomial in m, because B may be assumed to be bounded by a polynomial in m. ∎

## 7. Few rows

**Remark (not new).** If the number r of rows and the number a of letters are fixed, the problem is polynomial.

Copies of a column can stay together: choose for each kind of column one block that contains it, and move all its copies there. No load goes up. So only the kinds of columns have to be assigned. There are at most $`a^r`$ kinds, a constant, and hence at most $`c^{a^r}`$ assignments to try. If every block must be nonempty (and there are at least c sites), repair the result at the end: while a block is empty, some other block has two or more sites, and one of them can be moved into the empty block. A block with a single site has the smallest load that a nonempty block can have, so the maximum does not grow.

Merging equal columns ("site pattern compression") is what likelihood programs do anyway.

The proofs above therefore need many rows. In them the number of rows is much larger than the number of sites, while in real data it is usually the other way round.

## 8. A small gadget, and remarks

**A gadget to check by hand.** Take six sites 1 to 6 and the graph with the seven edges 12, 13, 23, 34, 45, 46, 56: two triangles joined by the edge 34. To keep it small, put every edge on the list once, leave out the single sites, and take one round. (The degrees need no correction here: in both splits below, the degrees add up to 7 in each block.) With site v written as the binary number v − 1, the code part is

| | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|
| row 1 | A | C | A | C | A | C |
| row 2 | A | A | C | C | A | A |
| row 3 | A | A | A | A | C | C |

It has two inner nodes: one for the rows 1 and 2, where the sites 1 and 5 agree and the sites 2 and 6 agree, and one for the rows 1 to 3, where all sites differ. Then come seven cherries, for example for the edge 34

| | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|
| test row | A | A | C | C | A | A |
| filler row | A | A | A | A | A | A |

There are 17 rows. Compare two splits into halves:

| Block | code part | 7 new roots | cherries: 7 + edges touched | load |
|---|---:|---:|---:|---:|
| 1, 2, 3 | 3 + 3 | 21 | 7 + 4 | **38** |
| 4, 5, 6 | 3 + 3 | 21 | 7 + 4 | **38** |
| 1, 2, 4 | 3 + 3 | 21 | 7 + 6 | **40** |
| 3, 5, 6 | 3 + 3 | 21 | 7 + 6 | **40** |

The first split cuts one edge, the second cuts five. A block with degree sum 7 and cut x touches (7 + x)/2 edges, so 4 and 6. The program [example.py](example.py) confirms that 38 is the smallest possible largest load.

**The root.** If the root is not counted, every load goes down by the size of the block. Theorems 1 and 2 hold with the threshold $`T-h`$. For a block with $`s\ge h+1`$ sites the load is still too large, since $`R(M+L+D)-s>T-h`$.

**Why the tree is no obstacle.** Baar and coauthors mention "the unclear restrictions that the structure of the phylogenetic tree induces". The classes of repeats cannot be chosen freely: going up the tree they can only split. But a cherry gives any division {T, not T} of the sites, whatever happens elsewhere. The nodes above it cost only the size of the block, once the code part has separated all sites. This is all the proof needs.

**Without cherries the problem is easy.** Suppose that all inner nodes lie on one path $`q_1,\dots,q_{r-1}`$ from the lowest inner node $`q_1`$ up to the root $`q_{r-1}`$, where r is the number of rows. Then for every fixed number c of cores the problem can be solved in polynomial time, for any number of rows and letters. This is routine, and we did not search for it in the literature.

*Proof.* Let n be the number of sites. The rows below $`q_i`$ are also below $`q_{i+1}`$. So two sites that are repeats at $`q_{i+1}`$ are repeats at $`q_i`$, and every class of repeats at $`q_i`$ is a disjoint union of classes at $`q_{i+1}`$. Take all pairs v = (inner node, class at this node), and call the pairs $`(q_{i+1},K')`$ with $`K'\subseteq K`$ the children of $`(q_i,K)`$. This gives a forest with at most $`n(r-1)`$ nodes. Its roots are the classes at $`q_1`$. The load of a block is the number of nodes of the forest whose class meets the block.

For a node v = (q, K) consider all ways to give the sites in K to the c cores. For each way let $`x_j`$ be the number of nodes in the subtree of v, with v itself, whose class contains a site of core j. Let F(v) be the set of all vectors $`(x_1,\dots,x_c)`$ that occur. It is found from the leaves of the forest to its roots:

* If q is the root of the tree, then v has no children, and F(v) consists of all vectors with entries 0 and 1 that have at least one and at most |K| entries 1.
* Otherwise K is the disjoint union of the classes of the children, and the sites of different children are given away independently. So F(v) consists of all sums of one vector for each child, where afterwards every positive entry is raised by 1. This counts v itself, because core j has a site in K exactly if its entry was already positive.

Finally add one vector for each root of the forest in all possible ways, without raising. The results are exactly the possible vectors of the c loads. The answer is yes if one of them has all entries at most T. If blocks must be nonempty, ask also that all entries are positive.

All entries are whole numbers from 0 to $`n(r-1)`$, so no set has more than $`(n(r-1)+1)^c`$ vectors. If the children are added one after another, there are at most $`n(r-1)`$ additions of two sets, each with at most $`(n(r-1)+1)^{2c}`$ sums of vectors. For fixed c this is polynomial. ∎

It is important that the path goes down from the root. In the tree ((a,b),(c,d)) the classes at the two lower nodes need not be nested. In the gadget it is the cherries whose classes cross those of the other nodes.

**Limits.**

* Almost half of the rows consist of the letter A only, and every test row occurs at least R times. Many programs remove identical sequences before they start. We do not know whether the problem stays hard if all rows must be different.
* The tree is a path with cherries. Apart from the path without cherries, we did not study other shapes.
* Nothing follows about approximation. For two cores, one more edge in the cut changes the load only by a fraction of the order 1/n³.
