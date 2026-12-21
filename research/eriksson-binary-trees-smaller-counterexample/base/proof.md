# Quadratic Gröbner bases for the three nine-vertex trees

## Statement

Let \(T\) be a full rooted binary tree with nine vertices, so every vertex has either zero or two children. Direct the edges away from the root. For a binary word \(u\) on **all** vertices, write
\[
 a(u)_{ij}=\#\{(v,z)\in E(T):u_v=i,\ u_z=j\},\qquad i,j\in\{0,1\}.
\]
We use coordinate order \(00,01,10,11\). For an arbitrary field \(K\), form
\[
 \phi_T:K[p_u:u\in\{0,1\}^9]\longrightarrow K[t_{00},t_{01},t_{10},t_{11}],
 \qquad p_u\longmapsto t^{a(u)} .
\]
This is [Eriksson's equation (1)](https://arxiv.org/pdf/math/0401175#page=1). The same four indeterminates occur on every edge. There is no root parameter, normalization factor or stochastic constraint. In particular the map is defined in characteristic two.

**Theorem.** For every such \(T\), the kernel of \(\phi_T\) has a reduced Gröbner basis in degrees one and two. After identifying equal columns the kernel has a reduced Gröbner basis consisting entirely of quadratics. This proves [Conjecture 2, §2](https://arxiv.org/pdf/math/0401175#page=2) for nine vertices, in the degree convention of the [seven-vertex result](base/README.md).

### Exhaustion of the shapes

There are eight edges, so four vertices have children. Up to swapping children, the root divides the other three internal vertices between its two subtrees as \(3+0\) or \(2+1\). A subtree with zero, one or two internal vertices is unique for that number. A subtree with three internal vertices has two possibilities, distinguished by \(2+0\) versus \(1+1\) at its own root. These give the comb and fork in the first case, and the second case gives the split tree. In the following table vertex 0 is the root and the entries are the parents of vertices 1 through 8 in order.

| Tree | Parents |
|---|---|
| Comb | 0 0 1 1 3 3 5 5 |
| Fork | 0 0 1 1 3 3 4 4 |
| Split | 0 0 1 1 2 2 3 3 |

A rooted isomorphism transports words and preserves their transition counts. It thereby transports the ideal, term order and basis. This covers arbitrary vertex names and all choices of left and right children.

## Explicit orders and rules

First use one variable \(x_i\) per distinct column \(a_i\). Index them from zero in increasing lexicographic order of
\[
 (a_{00}+a_{01},\,a_{00},\,a_{10}).
\]
This determines the column because the four entries sum to eight. The following positive integers are the weights \(w_i\) in that order.

**Comb**

     70  53  35  32  48 105  80  46  33  36  48
     68  55  25  16  11  21  77  16   9   1  49
    104  55  53  67  57  34  24  24  50  33  21
     11  10  29  25  16   5   6  58  55   6  33
     77  94  50  18  14  35   4   2  44   3  21
    109  18  47  61 118  36  17  13  36  76 103

**Fork**

     85  78  69  89  97 121  80  72  62  77  83
    105 125  68  47  36  34  50  59  47   9   4
     98  82 107  55  45  32  44  52  47  31   1
      8  25  40   6   5 116  14  30 100  61  32
     34  19  33  23   6  47  40   5  60  54  27
     82 105 111  67  87 104 130 155

**Split**

     63  43  38  31  17   1  33  37  32  31  26
     12  44  44  35  24  15  56  54  46  37  62
     45  50  49  30  37  32  33  38  24  35  30
     30  43  16  34  21  25  58  52  58  71  71
     77  26  48  44  12  37  34  19  35  46  25
     31  56  79  18  17  18  18  29  36

The greater total weight leads. Break ties by lexicographic order on exponent vectors in increasing variable index order, with the larger exponent at the first difference leading. Both comparisons respect multiplication. The identity is least, and each weight bound allows only finitely many monomials, so this is a monomial order. The proof works with any fixed monomial order for ties.

Group the pairs \(i\le j\), including squares, by the sum \(a_i+a_j\). The certificates verify that each group has a unique pair \(k\le l\) of least weight. Use the following rule for each other pair in that group, with its leading monomial first.
\[
                         x_i x_j-x_k x_l .
\]
For instance, on the comb, \(x_0x_3-x_1x_2\) compares 102 with 88. The JSON files for the [comb](certificates/comb.json), [fork](certificates/fork.json) and [split](certificates/split.json) give the columns with their weights in `columns` and the rows \([i,j,k,l]\) in `reductions`.

Write \(A m\) for the sum of columns of a product \(m\), with multiplicities, and \(w(m)\) for its weight. Its **fiber** consists of products with the same column sum. Call \(m\) **normal** if it contains no leading pair. Every product reduces to a normal one by strict weight descent within a fiber. It remains to show uniqueness in every degree. The search only optimized cubics, and the following certificate supplies the unrestricted argument.

## A finite test for all normal products

We use the chart lemma of the [seven-vertex proof](base/proof.md), restated here. Join two distinct indices if their pair is normal. Mark a vertex if its square is normal. Every normal support is a clique in this finite simple graph, hence lies in a maximal clique \(C\). Split \(C=F\sqcup B\) into marked and unmarked vertices, respectively. The letters of \(F\) have unrestricted multiplicities. Each letter of \(B\) occurs at most once. Thus any normal product supported in \(C\) divides \(fb\) for some product \(f\) on \(F\), where
\[
                              b=\prod_{i\in B} x_i .
\]

**Lemma.** Fix such a split. The following three conditions suffice for every divisor of every \(fb\) to be the unique weight minimum in its fiber.

1. The columns indexed by \(F\) are linearly independent over \(\mathbb Q\).
2. For some \(h\in\mathbb Z^4\) and \(D\in\mathbb Z_{>0}\), the prices \(s_i=h\cdot a_i+D w_i\) vanish on \(F\) and are strictly positive off \(F\).
3. Write \(S=\sum_{i\in B}s_i\). Among all products \(y=\prod_{i\notin F}x_i^{y_i}\) with \(\sum_{i\notin F}s_i y_i\le S\), the only one satisfying
   \[
                       A b-A y\in\sum_{i\in F}\mathbb Z a_i
   \]
   is \(b\).

**Proof.** If \(n\) competes with \(fb\), so \(An=A(fb)\) and \(w(n)\le w(fb)\), factor \(n=gy\) with \(g\) supported on \(F\) and \(y\) off \(F\). The price of a product \(m\) is \(h\cdot Am+D w(m)\). Consequently the price of \(n\) is at most that of \(fb\). Since \(f,g\) cost zero, \(y\) costs at most \(S\). Also \(Ab-Ay=Ag-Af\), an integer combination of the free columns. Condition 3 gives \(y=b\), and then condition 1 forces \(g=f\) by equality of their column sums. Thus \(n=fb\).

For any \(m q=fb\), multiply a competitor of \(m\) by \(q\). This gives a competitor of \(fb\), so cancellation proves the claim for \(m\). \(\square\)

All prices outside \(F\) are positive integers. Condition 3 therefore has a finite search space even when the degrees of \(f\) and \(g\) are unbounded. Allowing arbitrary integer coefficients on \(F\) is important because the two free products enter with opposite signs.

### A worked chart

In row 6 of the comb's `charts`, counting from zero,
\[
 F=\{0,13,18,31\},\qquad B=\{12\},\qquad
 h=(20,-16,71,-35),\quad D=4.
\]
The absolute determinant on \(F\) is 32. The budget is 14. The only indices of positive price at most 14 are 12 and 36, with prices 14 and 4. Besides \(x_{12}\) the possibilities are \(x_{36}^j\) for \(0\le j\le3\). The form \(a_{00}+a_{01}+2a_{10}\) vanishes modulo four on the columns of \(F\) and on \(a_{36}\), whereas it gives two on \(a_{12}\). Hence every alternative fails the lattice test.

## Verification of the finite claims

Run `python3 -B check.py --proof` at the workspace root. [The checker](check.py) uses standard-library integer arithmetic. It performs these steps for each shape.

1. Count transitions on all 512 words. Verify the exact column set, indexing and positive weights. Check each rule for a distinct valid left side, equal column sum and strict weight decrease. Verify that no right side is a left side and that the remaining pairs have distinct images. Every removed pair therefore points to the unique remaining pair in its group, proving the asserted strict minima.
2. Enumerate the maximal cliques by the Bron–Kerbosch algorithm. At a node \(R,P,X\), \(R\) is the current clique, \(P\) holds candidate extensions and \(X\) holds already processed extensions. Start with all vertices in \(P\) and \(R,X\) empty. Output \(R\) precisely when \(P=X=\varnothing\). Otherwise choose a pivot \(u\in P\cup X\) and branch on \(v\in P\setminus N(u)\). Adjoin \(v\) to \(R\), intersect both extension sets with \(N(v)\), and after returning move \(v\) from \(P\) to \(X\). Every still required maximal extension must include a vertex from this branch set. If it omitted the pivot and used only neighbors of the pivot, it could be enlarged by the pivot. If it includes the pivot, the pivot is its own nonneighbor. Moving each processed vertex to \(X\) prevents duplicate outputs.
3. Each `charts` row is \([F,B,[h_{00},h_{01},h_{10},h_{11},D]]\). Check exact coverage of the maximal cliques and the split according to normal squares. Compute all prices and check condition 2. Select a nonsingular square minor using all free columns. This proves condition 1. For each positive price at most \(S\) in turn, try every multiplicity from zero through the remaining budget divided by that price, rounded down. Subtract the price of the copies chosen before recursing. This lists every eligible \(y\) exactly once. Solve for \(Ab-Ay\) on the minor by Cramer's rule. Require integral quotients and substitute into **all four** rows to test lattice membership. Nonsingularity makes this equivalent to membership since there is at most one rational solution. Require exactly \(b\) to pass.
4. With `--proof` the checker additionally enumerates rooted types by recursively pairing smaller types in sorted order, compares these types to the three displayed trees, compares the parent arrays against transition counts on every word, compares the printed weights and counts below, checks the numerical example and verifies the expanded files against the rules.

The last column counts all outside products enumerated across the charts of that tree, including the prescribed products \(b\).

| Tree | Columns | Linear rules | Quadratic rules | Maximal cliques | Outside products |
|---|---:|---:|---:|---:|---:|
| Comb | 66 | 446 | 1,820 | 154 | 1,576 |
| Fork | 63 | 449 | 1,619 | 110 | 1,105 |
| Split | 64 | 448 | 1,693 | 149 | 18,323 |

This is the finite computational part of the proof. The [Lean proof](lean/faithfulness.md) uses a branching proof of support coverage and modular obstructions in place of maximal-clique enumeration and the minor test.

## From minima to the entire kernel

All rules lie in the kernel. In any nonzero kernel polynomial, collect the terms by image. Coefficients sum to zero separately in each fiber since target monomials are linearly independent over \(K\). In particular, the leading monomial has a distinct companion of the same image and of at most its weight. By the lemma and coverage it cannot be normal. A leading pair thus divides it, proving that the leading pairs generate the full initial ideal. This also proves generation by the rules, since successive cancellation of the leading term stays in the kernel and terminates at zero by the well-order.

To return to the original ring, take \(r_i\) to be the lexicographically first nine-bit word for \(a_i\), reading vertices 0 through 8 with \(0<1\). Set \(x_i=p_{r_i}\). Keep its weight \(w_i\), give every other word of the same column weight \(w_i+1\), and add
\[
                      p_u-p_{r_i}\qquad (a(u)=a_i,\ u\ne r_i).
\]
Use total weight with lexicographic ties in increasing word order. Every normal monomial uses representatives alone. Replacing a competitor's variables by representatives preserves the image and decreases the weight strictly if any replacement is needed. Thus the unique-minimum property carries over, and the same leading-term proof applies. The complete bases and weights are in [comb.txt](bases/comb.txt), [fork.txt](bases/fork.txt) and [split.txt](bases/split.txt).

All binomials are monic with distinct leading monomials. None of these divides another, since the quadratics use only representatives. Every tail is normal. This proves reducedness in both rings. The original kernel has nonzero homogeneous linear elements, so homogeneous quadratics alone cannot generate it before identification. The argument uses no characteristic assumption or previous list of generators. \(\square\)

