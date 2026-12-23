# Proof: which graphs are BQP completable?

## 1. Words

$`BQP^n`$ is the convex hull of the matrices $`xx^T`$ with $`x\in\{0,1\}^n`$. A point X of it is the same as the table of the numbers $`X_{ii}=P(x_i=1)`$ and $`X_{ij}=P(x_i=x_j=1)`$ for some probability distribution on $`\{0,1\}^n`$.

Let G be a graph on 1, …, n. A *partial matrix* for G has given entries on the diagonal and for the edges of G, such that for every clique C the block on C lies in $`BQP^C`$. The graph is *BQP completable* if every such partial matrix can be completed to a matrix in $`BQP^n`$. (The preprint uses these words without writing out a definition, and refers to a book for completion problems. This is the usual meaning, and the one that fits the proofs of Propositions 4 and 5 there.)

**Theorem.** For a graph G the following are equivalent.

1. G is BQP completable.
2. G is chordal, and any two maximal cliques of G share at most 2 nodes.
3. G is chordal, and G has no induced subgraph $`K_5`$ minus an edge.

That a completable graph is chordal, and that (2) implies (1), are Propositions 4 and 5 of Bettiol, Bomze, Létocart, Rinaldi and Traversi (preprint, 2020).

## 2. The example: $`K_5`$ minus the edge 45 is not completable

Block on 1, 2, 3, 4: the average of $`xx^T`$ over $`(x_1,x_2,x_3,x_4)`$ = 1000, 0100, 0010, 1111.

Block on 1, 2, 3, 5: the average of $`xx^T`$ over $`(x_1,x_2,x_3,x_5)`$ = 0001, 1100, 1010, 0110.

For i, j in {1, 2, 3}, i ≠ j, both have $`X_{ii}=\frac12`$ and $`X_{ij}=\frac14`$. So they fit together to a partial matrix. Moreover $`X_{44}=X_{i4}=\frac14`$, $`X_{55}=\frac14`$ and $`X_{i5}=0`$.

Suppose that there is a completion, and let P be a distribution on $`\{0,1\}^5`$ that belongs to it.

- $`P(x_4=1,x_i=0)=X_{44}-X_{i4}=0`$ for i = 1, 2, 3. So $`P(x_1=x_2=x_3=1)\ge P(x_4=1)=\frac14`$.
- $`P(x_5=1,x_i=1)=X_{i5}=0`$ for i = 1, 2, 3. So $`P(x_1=x_2=x_3=0)\ge P(x_5=1)=\frac14`$.
- Let $`s=x_1+x_2+x_3`$. The number $`1-s+\binom s2`$ is 1, 0, 0, 1 for s = 0, 1, 2, 3. Its expected value is

```math
P(s=0)+P(s=3)=1-(X_{11}+X_{22}+X_{33})+(X_{12}+X_{13}+X_{23})=1-\tfrac32+\tfrac34=\tfrac14 .
```

So $`\frac14\ge\frac12`$, a contradiction. ∎

**The same as an inequality.** For all x in $`\{0,1\}^5`$

```math
f(x)=1-s+(x_1x_2+x_1x_3+x_2x_3)-x_4(s-2)-x_5(1-s)\ \ge\ 0,
```

since for s = 0, 1, 2, 3 this is $`1+2x_4-x_5`$, $`x_4`$, $`x_5`$, $`1-x_4+2x_5`$. The product $`x_4x_5`$ does not occur. So f is a linear function of the given entries, and it is ≥ 0 for every matrix that has a completion. On the partial matrix above its value is −1/4. The program also shows that f = 0 at 14 affinely independent points, so f ≥ 0 defines a facet of the 14-dimensional polytope of all completable partial matrices. If one minimises f over the blocks, the bound is at most −1/4, and the true minimum is 0. This is the difference between formulations (9) and (3) in the preprint.

## 3. (1) implies (2)

Let G be completable. Then G is chordal (Proposition 4 of the preprint). Suppose that two different maximal cliques C and D share three nodes 1, 2, 3. Choose d in D but not in C. As C is maximal, some a in C is not joined to d. Then a is not in D, and a, d are different from 1, 2, 3. The nodes 1, 2, 3, a, d induce $`K_5`$ minus the edge ad.

Put the partial matrix of Section 2 on these five nodes (a in the place of 4 and d in the place of 5), and 0 on all other diagonal entries and edges. This is a partial matrix for G: a clique contains at most one of a and d. So its block is a block of the example, or a part of one, with zeros added, and this is an average of matrices $`xx^T`$ with some more $`x_i=0`$. A completion would contain a completion of the example. There is none, so G is not completable, a contradiction. ∎

## 4. (2) is equivalent to (3)

Section 3 shows that two maximal cliques with three common nodes give an induced $`K_5`$ minus an edge. Conversely, let 1, 2, 3, a, d induce $`K_5`$ minus the edge ad. Extend {1, 2, 3, a} and {1, 2, 3, d} to maximal cliques. They are different, since a and d are not joined, and they share 1, 2, 3. ∎

## 5. (2) implies (1)

This is Proposition 5 of the preprint. Here is the reason in terms of probabilities. For an overlap S of at most two nodes, the given entries determine the whole distribution on S: for S = {i, j} we have $`P(1,1)=X_{ij}`$, $`P(1,0)=X_{ii}-X_{ij}`$, $`P(0,1)=X_{jj}-X_{ij}`$, and P(0, 0) is the rest. So the distributions on two cliques agree on their overlap, and they can be glued: choose the values on S first, and then the rest of the two cliques independently of each other. The maximal cliques of a chordal graph can be ordered so that each one meets the union of the earlier ones in a part of a single earlier clique. So one can glue one clique after the other. For three common nodes this fails, because $`P(x_1=x_2=x_3=1)`$ is not determined by the given entries. ∎

## 6. The translation to cut polytopes

A known linear map (the covariance map) sends the boolean quadric polytope of a graph G to the cut polytope of the graph G⁺, which has one more node joined to all nodes of G. Three common nodes in G become four common nodes in G⁺, and $`K_5`$ minus an edge becomes $`K_6`$ minus an edge.

- Barahona's theorem, quoted as Theorem 2.1 in arXiv 1903.01817: if two graphs are glued along a complete graph with k ≤ 3 nodes, then the facets of the cut polytope are those of the two parts. This corresponds to Section 5.
- At the end of the same paper the authors say that this rests on the fact that the cut polytope of $`K_k`$ is a simplex for k ≤ 3, that this does not hold for k ≥ 4, and ask for a description of the case k = 4 (Question 2).
- Kaparis, Letchford and Mourtos show by computer that the cut polytope of $`K_6`$ minus an edge is a projection: take all points of the space for the complete graph $`K_6`$ that satisfy the valid inequalities on at most five nodes, and leave out the coordinate of the missing edge (this is contained in Lemma 3 and used in the proof of Theorem 2). So the inequality f of Section 2 is in effect contained in their description.
