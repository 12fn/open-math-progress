# Quadratic Gröbner bases on both full binary trees with seven vertices

## Statement and model

Nicholas Eriksson, [*Toric Ideals of Homogeneous Phylogenetic Models*, §2, Conjecture 2](https://arxiv.org/pdf/math/0401175#page=2), writes

> There exists a quadratic Gröbner basis for the toric ideal of a binary tree.

We prove the restriction to **seven vertices**, the size discussed immediately after the conjecture. We use [equation (1) and the definition of the configuration in §1](https://arxiv.org/pdf/math/0401175#page=1). Every vertex is observed. The same four indeterminates occur on all edges. There is no root parameter and we impose no stochastic equations on these indeterminates.

**Theorem.** Let \(T\) be a rooted tree with seven vertices in which every nonleaf has two children. For a labeling \(u\in\{0,1\}^7\), let \(a(u)\) count edges from parent state to child state, in order \(00,01,10,11\). Over any field \(K\), put
\[
 \phi_T:K[p_u:u\in\{0,1\}^7]\longrightarrow K[t_{00},t_{01},t_{10},t_{11}],
 \qquad p_u\longmapsto t^{a(u)} .
\]
The kernel has a reduced Gröbner basis in degrees one and two. Identifying variables with the same column gives a toric ideal with a reduced Gröbner basis consisting entirely of quadratics.

There are six edges, hence three internal vertices. The two subtrees at the root split the remaining internal vertices as \(2+0\) or \(1+1\) up to order. Each subtree with at most two internal vertices is unique up to rooted isomorphism for its given number of internal vertices. Thus it suffices to use the following parents of vertices 1 through 6, with vertex 0 the root.

| Shape | Parents |
|---|---|
| Comb | 0 0 1 1 3 3 |
| Balanced | 0 0 1 1 2 2 |

A rooted isomorphism transports the labeling variables and the order by a permutation.

## Explicit orders and bases

Sort the distinct columns \(a_i\) in increasing lexicographic order of
\((a_{00}+a_{01},a_{00},a_{10})\), starting at index 0. This key recovers all four coordinates because their sum is six. Let \(x_i\) be the variable for column \(a_i\). Use these weights \(w_i\) in that order.

**Comb**

    28 14  1 17 16 31 15 13 25 29 23  6
     6 12 26 21 11 31 37 17  8 15 11  4
     6  3 28 12 12 24 15 25 12 13 10 35

**Balanced**

    41 43 44 44 43  1 14 18
    33 36 36 21 37 19 27 25
    32 24 29 29 43 23 20 16
    19 20  6 41 53 37 54 32

Compare monomials by total weight, then lexicographically by exponent vector in any fixed variable order. The larger monomial leads. Positivity makes this a well-order since each bounded weight interval contains only finitely many monomials. Both comparisons respect multiplication.

For every unordered pair \(i\le j\), repetitions allowed, group \(x_ix_j\) by \(a_i+a_j\). The finite check below establishes a unique pair of minimum weight in each group. For every other pair, include
\[
                         x_ix_j-x_kx_l
\]
where \(x_kx_l\) is that minimum. For example, on the comb \(x_0x_2-x_1^2\) has weights 29 and 28. The [comb](certificates/comb.json) and [balanced](certificates/balanced.json) files give all the columns, weights and quadratics. A row in **columns** contains the four coordinates followed by the weight. A row in **reductions** is \([i,j,k,l]\) as above.

A product is *normal* if it contains no left side of these rules. Write \(A m\) for the sum of columns with multiplicities in a monomial \(m\), and \(w(m)\) for its weight. The main task is to prove that every normal \(m\) is the **unique minimum** among all products \(n\) with \(An=Am\). Checking degree-three overlaps alone would leave open whether the rules generate the entire kernel.

## The all-degree certificate

Make a simple graph on the column indices. Distinct indices are adjacent if their pair is normal. Mark each index whose square is normal. The support of any normal monomial is a clique and extends to a maximal clique \(C\). Split \(C=F\sqcup B\) into the marked and unmarked vertices respectively. Multiplicity is unrestricted on \(F\) and at most one on \(B\). Thus every normal product supported there divides
\[
                f b,\qquad b=\prod_{i\in B} x_i,
\]
where \(f\) is a product on \(F\). We can take \(f\) to be exactly the part of the normal product on \(F\).

**Lemma.** Suppose for this \(F,B\) we have the following data and checks.

1. The columns on \(F\) are linearly independent over \(\mathbb Q\).
2. There are an integer vector \(h\in\mathbb Z^4\) and an integer \(D>0\) such that
   \[
                s_i=h\cdot a_i+D w_i
   \]
   vanishes on \(F\) and is strictly positive everywhere else.
3. Put \(S=\sum_{i\in B}s_i\). Among all monomials \(y\) on the complement of \(F\) with \(\sum_i s_i y_i\le S\), where \(y_i\) denotes multiplicity, the only one satisfying
   \[
                    Ab-Ay \in \sum_{i\in F}\mathbb Z a_i
   \]
   is \(b\).

Then every divisor \(m\) of any such \(fb\) is the unique minimum in its fiber.

**Proof.** First compare \(fb\) to a monomial \(n\) of the same image and at most its weight. Write \(n=g y\) with \(g\) on \(F\) and \(y\) on its complement. Summing the cost \(s_i\) over \(n\) gives at most its sum over \(fb\), since the \(h\)-terms agree and \(D>0\). The two sums are the cost of \(y\) and \(S\). Also \(Ab-Ay=Ag-Af\). Condition 3 forces \(y=b\). Now \(Ag=Af\) gives \(g=f\) by condition 1. This proves the assertion for \(fb\). If \(mq=fb\), multiply any competitor of \(m\) by \(q\), apply the assertion for \(fb\), and cancel \(q\). \(\square\)

Condition 3 is finite, even for cliques supporting products of unbounded degree. A nonzero multiplicity off \(F\) costs at least one. This bound uses the integer costs of the actual certificate and requires no degree cutoff for a Markov basis.

**Example.** In the second comb chart,
\(F=\{0,1,20,23\}\), \(B=\{11\}\),
\(h=(10,-2,28,-14)\) and \(D=3\).
The budget is 12. Outside \(F\) only indices 2 and 11 cost at most 12, with costs 3 and 12. The competitors other than \(x_{11}\) are \(x_2^j\) for \(0\le j\le4\). The functional \(3a_{00}-a_{01}\) vanishes modulo four on \(F\) and on \(a_2\), but gives two modulo four on \(a_{11}\). It therefore excludes every competitor.

## Exact finite verification

Each **charts** row is \([F,B,[h_{00},h_{01},h_{10},h_{11},D]]\). The finite part of the proof is the included data checked by [check.py](check.py). It has no search dependencies. Here is the full verification method.

* Count the transitions of all seven-bit words on the specified forks. Compare the distinct columns with the data. Check each proposed rule for equal image, strict decrease, distinct left side, and a right side outside the left sides. Check that the remaining quadratic products have different images from each other. Each fiber is represented because every removed pair has a remaining target. Every removed pair weighs strictly more than that target.
* Find all maximal cliques by the Bron–Kerbosch recursion. At a node \(R,P,X\) the clique is \(R\), its possible extensions are in \(P\), and already processed extensions in \(X\). The root uses all vertices for \(P\) and empty \(R,X\). If \(P=X=\varnothing\), output \(R\). Otherwise choose a pivot \(u\) from \(P\cup X\) and branch on \(v\in P\setminus N(u)\), intersecting both extension sets with \(N(v)\) and adjoining \(v\) to \(R\). Move \(v\) from \(P\) to \(X\) after its branch. Indeed, any still required maximal extension either contains \(u\) or a nonneighbor of \(u\), since otherwise one could add \(u\). A vertex is its own nonneighbor here. The first such branch covers that extension and the move to \(X\) avoids duplication. Check exact coverage by the charts and the split by marked squares.
* For each chart check condition 2 by dot products. For condition 1 select a nonsingular square row minor with all the columns of \(F\). For condition 3 disregard indices of cost greater than \(S\), then iterate the multiplicity of each remaining outside index from zero to the floor of the remaining budget divided by its cost, deducting the cost as one descends. This enumerates every eligible multiset exactly once. Solve for the coefficients of \(Ab-Ay\) on the minor by Cramer's rule. Check integrality by exact division and substitute into **all four** rows. This is equivalent to lattice membership because the minor gives the only possible rational solution. Require exactly the prescribed \(b\) to pass.

The following are the checker results. The last column counts all budget-eligible outside multisets, summed over charts and including each prescribed target.

| Tree | Distinct columns | Linear rules | Quadratic rules | Maximal cliques | Outside multisets |
|---|---:|---:|---:|---:|---:|
| Comb | 36 | 92 | 469 | 62 | 565 |
| Balanced | 32 | 96 | 345 | 46 | 6,533 |

The [Lean formalization](lean/faithfulness.md) instead checks a tree of support exclusions and annihilating congruences. Its soundness proofs include the step from finite computations to all degrees.

## The whole toric kernel

All the displayed binomials are in the kernel. In any nonzero polynomial of the kernel, collect the terms by image. The coefficients in each group sum to zero because the distinct target monomials are linearly independent over \(K\). In particular the leading term has a distinct companion with the same image, of at most its weight. By the lemma the leading monomial cannot be normal. It is therefore divisible by a leading quadratic. This proves equality of the initial ideals and hence the Gröbner basis property. Equivalently, successively canceling such leading terms stays in the kernel and terminates by the well-order, necessarily at zero. No prior computation of generators is used.

For the original ring choose the lexicographically first word \(r_i\) of each column (vertex 0 first, \(0<1\)). Interpret \(x_i=p_{r_i}\). Give this representative weight \(w_i\) and every other word of that column weight \(w_i+1\). Add the linear rule \(p_u-p_{r_i}\) for every other word. Any monomial containing such a word is now reducible. A normal monomial uses representatives alone. Replacing all variables of a competitor by their representatives preserves its image and strictly decreases weight if any substitution was needed. The unique-minimum property thus carries over, and the leading-term argument applies verbatim.

In each ring the rules are monic. The leading monomials are distinct and none divides another, since all quadratic rules use only representatives. Every tail is normal. These are reduced bases. In the original ring the presence of degree-one kernel elements precludes any basis consisting exclusively of homogeneous quadratics. The quotient by the linear identifications has the asserted purely quadratic basis. \(\square\)
