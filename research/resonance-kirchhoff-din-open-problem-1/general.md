# A six-state formula for arbitrary cell trees

This extension of [the starphene result](proof.md) works for any finite tree of hexagons fused along disjoint edges of each cell, with only the prescribed identifications. In particular it allows every turn pattern in a chain, including abstract helicene-type graphs. Geometrically overlapping drawings are interpreted by their prescribed graph alone. The formula needs no reflection symmetry.

The cell-tree property and the rooted ratio rule are proved in [maximum.md, opening and §1](maximum.md). Those arguments precede and are independent of the maximum theorem. Here are the inputs explicitly. For each orientation of each adjacency, take the ratio $R$ on the sender's side of the cut by placing edge 0 at that cut, then taking
$$
 1+\frac{\prod_{j\text{ odd}}R_j}{\prod_{j\text{ even},\ j\ne0}R_j}
$$
on the other incident edges of that cell, with missing factors one. This is a finite nested expression on a tree. An unshared edge on a cell has conductance equal to the product of incoming ratios on its alternating class divided by the sum of both class products. A shared edge has conductance $1/(R_1+R_2-1)$ from its two oriented ratios. All conductances are positive. To compute every ratio once, root the tree, first send from children to parents, then from parents to children using the other incoming ratios. Each operation has bounded size.

## Finite product and sum

Root at any cell. Allocate each vertex and each edge to the nearest cell to the root containing it. On each cell $f$, order its six vertices with the two parent terminals last for a nonroot cell. Keep a common relative order for the endpoints of every shared edge (for example, sort each of the two blocks according to a global numbering). Form
$$
 W_f(t)=\sum_{uv\text{ allocated to }f}p_{uv}(e_u-e_v)(e_u-e_v)^T+
 t\sum_{v\text{ allocated to }f}e_v e_v^T
$$
in those six coordinates. All polynomials may be truncated modulo $t^3$.

For each tree edge assign a state $(I,J)$ consisting of two subsets of the two shared vertices with $|I|=|J|$. This gives $1+4+1=6$ possibilities. For every simultaneous assignment form one factor per cell as follows.

1. On a nonroot cell let $D$ be the four vertices outside its parent interface. Make ordered lists $U=D\cup I$, $V=D\cup J$ with its parent state, using the cell order. At the root use all six for both lists.
2. For the children let $I_*$ be the union of their row subsets and $J_*$ the union of their column subsets. Make row list $U'$ by concatenating the child row subsets in a fixed child order and then the unused part $U\setminus I_*$. Keep the inherited order inside each part. Make $V'$ the same way using columns and the same child order.
3. The factor is
$$
 w_f=\mathrm{sgn}(U\to U')\,\mathrm{sgn}(V\to V')
 \det W_f[U\setminus I_*, V\setminus J_*].
$$
Use determinant one for the empty minor. Child interfaces are disjoint from each other and from the parent interface, so the rule always applies.

**Theorem.** For $h$ cells and $n=4h+2$ vertices put
$$
 Z(t)=\sum_{\text{edge states}}\prod_f w_f.
 \qquad\qquad
 K=n\,\frac{[t^2]Z(t)}{[t]Z(t)}.
$$
On a chain rooted at an end this sum is an ordinary product of a six-entry row, six-by-six matrices, and a six-entry column when $h\ge2$. For a single cell just use its determinant. On any tree sum from the leaves, retaining six partial sums per parent interface. Thus the formula takes $O(h)$ arithmetic operations. All local determinants have order at most six. No bit complexity assertion is made.

**Proof.** Work first over rational functions of $t$. For a nonroot subtree sum its allocated matrices by identifying shared coordinates and padding other entries by zero. Partition the result into all interior coordinates and its two parent terminals. The interior block $B$ is invertible already at zero. The allocated edges within the subtree connect every interior vertex to a terminal, since only the parent shared edge is excluded from that whole subtree. Thus its grounded energy is positive definite. Denote the two-terminal Schur complement by $S$.

The partial sum with parent state $(I,J)$ equals $\det B\det S[I,J]$. This is the minor retaining all interior rows and columns and just $I,J$ at the interface, ordered with interior first. Indeed simultaneous elimination of the interior gives the displayed product by block triangular factorization. For an induction, eliminate first each child's interior. This gives a factor $\prod_c\det B_c$ and on the current cell leaves $W_f+\sum_c S_c$ with each child term supported on its own two terminals. The remaining ordered lists are exactly $U,V$ since the parent terminals were placed last. This order matters when the row and column singleton subsets differ.

Expand the remaining determinant by selecting for each child the rows and columns using its summand. The two subsets have equal size since the permutation of a determinant pairs them bijectively. The terms with those choices factor into the child minors and the unused local minor, with exactly the two permutation signs in step 3. This follows by grouping those rows and columns first in matching child order in the permutation expansion. Each child minor times its eliminated determinant is its partial sum by induction, and the same argument with no children gives the base case.

At the root all coordinates are retained. The sum is therefore $\det(L_p+tI)$, since every edge and each diagonal shift is allocated exactly once. As the only zero eigenvalue is simple, $[t]Z$ is the product of positive eigenvalues and $[t^2]Z/[t]Z$ is the sum of their reciprocals. Din's index is $n$ times that sum by (4) in the main proof and $\sum_{x<y}(e_x-e_y)(e_x-e_y)^T=nI-\mathbf1\mathbf1^T$. All final factors were polynomial, so truncation is valid throughout the sum of products. $\square$

## Implementation

[general.py](general.py) takes cyclic lists of labeled hexagons with the specified cell-tree structure. It uses a common denominator $C$ of the edge conductances and evaluates $\det(C L_p+tI)$ with integer coefficients through degree two. Each nonzero eigenvalue has been multiplied by $C$, so the final coefficient ratio is multiplied by $nC$. This scaling leaves the reported index unchanged.
