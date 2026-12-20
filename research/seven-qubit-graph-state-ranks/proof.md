# Restrictions on product decompositions of odd graph states

All products and spans are over the complex numbers. One factor is allowed per site. A simple tensor means a tensor product of nonzero local vectors, with any scalar absorbed. Write \(r(G)\) for the least number in a sum representing
\[
 T_G(x)=(-1)^{\sum_{ij\in E(G)} x_i x_j},\qquad x\in\{0,1\}^{V(G)}.
\]
The normalization of the quantum state does not matter. These are the CP rank and the controlled-Z graph state of [Schatzki, Ma, Solomonik and Chitambar, (1), (7)–(8)](https://arxiv.org/pdf/2209.06320). We make no assertion about border rank.

## Results

* The cycle on five sites has rank 6. **Each of Danielsen's seven-site representatives 39, 40, 41, 42, 44 and 45 has rank 12.** Number 40 is a cycle.
* For \(n=2m+1,\ R=2^m,\ m\ge3\), set
\[
 a=\frac{m-1}{3m-1},\quad b=\frac{m-2}{3m-4},\qquad
 D_m=4+2a+2b+16/7.
\]
Then
\[
 \boxed{\quad \frac{3D_m}{2(1+D_m)}R\le r(C_n)\le 3R/2 .\quad}
\]
The lower coefficient tends to \(240/181\). There is an integer strengthening in §4. In particular \(22\le r(C_9)\le24\).
* Among the 158 specified nine-site inputs, 113 have certified lower bound 22, 43 more have lower bound 21. On the remaining two (487, 533) we only get 16. Explicit decompositions give upper bound 24 on 115 inputs, including those two. See §7 for the cross-tabulation. All graph labels refer to the actual edges in `graphs.txt`.

## 1. Checks and cuts

Use the usual Pauli matrices \(X,Z,Y=iXZ\). A check is a word in I, X, Y, Z under which the state is an eigenvector. We ignore the overall sign of the word except when selecting the correct eigenspace. A factor *matches* an axis if it is one of its two eigenrays. A nonzero factor matches at most one Pauli axis. A product eigenvector of a word matches all active axes, by uniqueness of the individual rays of a nonzero simple tensor.

For graph states the commuting involutions \(K_i=X_i\prod_{j\sim i}Z_j\) fix the state, by the sign change when bit \(i\) flips. Their products are distinct up to sign by their X components. The average of their \(2^n\) products is the projector onto the common fixed space (each factor \((I+K_i)/2\) is a commuting projector). It has trace one since every nonidentity Pauli has trace zero. Tracing out the complement of a set S leaves the sum of the stabilizer elements supported in S divided by \(2^{|S|}\). Thus if there is just one nonidentity element in S the flattening has image the corresponding half-dimensional eigenspace. Here and below the flattening image on S is the span of the contractions on all other factors, also the support of the reduced state since its matrix is proportional to \(M M^*\) for the flattening M.

From now on let \(n=2m+1\) and \(R=2^m\). A **paired cut** at c splits the rest into halves A,B of size m. Each half alone has flattening rank R. There is a check P on \(cA\) active at c. There is then one on \(cB\) active in the same axis. Indeed the image on \(cB\) has dimension R by the opposite cut. For a subsystem S with h supported stabilizers including identity the reduced state is a scalar times their average, a projector of trace \(2^{|S|}/h\). Thus \(cB\) has one nonidentity stabilizer, necessarily involving c by fullness on B. Commutation gives the same axis at c. The analogous statement holds on \(cA\). Alternatively the finite checker directly tests both full ranks and the input word, and for the heptagon also tests the paired words used together.

For deriving cuts on cycles, a product indexed by a binary vector x of generator exponents has binary X and Z components \(x_i\) and \(x_{i-1}+x_{i+1}\) (modulo two). A word supported on S requires both components to vanish at every omitted vertex.

## 2. A slice inequality with two possible losses

Consider an r-term decomposition. Put \(q=3R/2-r\). At site c choose **one** eigenray of the common axis of a paired cut. Let M be the indices using that ray, \(k=|M|\). Write U,V for the \(R\times r\) matrices of the A,B factors of the terms. They have rank R by fullness. Let \(e_A,e_B\) denote the dimensions of the coordinate restrictions to M of \(\ker U,\ker V\).

Contract c by a nonzero functional killing the chosen ray. The resulting matrix is \(U D V^t\) where D is diagonal and vanishes exactly on M. It has rank at most \(R/2\), since the check on \(cA\) restricts A to one eigenspace of a nonidentity Pauli. Here both checks are required to act off c. A check acting only at c would force one-site rank one, whereas every vertex with a neighbor has two independent rows by the graph sign formula. More explicitly, the killing functional is a left eigenvector for the other eigenvalue at c. Applying it to the check identity makes the remaining vector an eigenvector on A, or zero.

After deleting M, U has rank \(R-k+e_A\). Its space of relations is exactly the kernel of restriction on \(\ker U\), of dimension \(r-R-e_A\). Likewise for V. The remaining diagonal is invertible, so rank of the product is at least the sum of these two ranks minus \(r-k\), by bounding the dimension lost in the kernel of the left map. Therefore
\[
                   k\ge q+e_A+e_B.                 \tag{1}
\]

In the chosen ray at c, each check specifies a correct parity on its own half. Let \(d_A,d_B\) be the dimensions spanned by the **wrong** parity projections of the M columns on A,B respectively. Then
\[
                  d_A\le e_B,\qquad d_B\le e_A.    \tag{2}
\]
Indeed contract c by the coordinate functional selecting the chosen ray, then project A onto wrong parity. The result is zero. Hence the rows of the projected A matrix weighted by that functional's local values belong to \(\ker V\) (view rows as coefficient vectors). On M the weights are all nonzero. Swap A,B for the other inequality.

Consequences used below follow for *every* such cut with this same ray group.
1. \(k\ge q\). When \(k=q\), every term in M matches both checks. When \(k=q+1\), at least one entire side's check is matched by every term in M.
2. If \(q>0\) and two available words using this axis conflict (different nonidentity letters somewhere), then \(k\ge q+1\). They need not come from the same cut.
3. The correct projection on A of the M columns has rank at least q. Indeed the rank before projection is at least \(k-e_A\), since relations supported in M inject into the restricted relation space. Now use (1)–(2). At **each** active position p on A at least \(q-2d_A\) terms in M match its axis. To prove this, take the columns not matching at p. In the check basis their factors at p have both entries nonzero. Split the rest of A into parity spaces, with the signs labeled so the correct blocks are \(0,+\) and \(1,-\). For these columns each rest component spans dimension at most \(d_A\), as it occurs with a nonzero coefficient in one of the two wrong blocks. Their correct projections thus span at most \(2d_A\). The remaining columns must supply the difference. This proof allows idle qubits.

In particular two conflicting sides with wrong dimensions d and d' for this group satisfy
\[
                   d+d'\ge(q-t)/2,\qquad t=k-q,    \tag{3}
\]
by disjointness at a conflicting position. Two sides paired to one another satisfy \(d+d'\le t\).

## 3. Basic count and small cycles

A site with all three axes available and h of them admitting conflicting pairs gives
\[
         r\ge6q+2h,\qquad 7r\ge9R+2h              \tag{4}
\]
when \(q>0\), by counting the six disjoint ray groups. If \(q\le0\) the target lower bounds already hold for the sizes considered. With fewer axes, sum \(2q\) or \(2(q+1)\) only for the available axes.

For five sites, three axes give at least 6 since \(r\le5\) would give six nonempty groups. This applies to the cycle and to the five-site cores of §6, as certified there. The seven-site rows 42 and 44 have \(h=3\), giving at least 12. For the heptagon, order the sites cyclically from 0. The following pairs on \(0A,0B\) suffice. The letters are in site order.

| A | first word | second word |
|---|---|---|
| 136 | XZIIIIZ | XIXIYYI |
| 146 | XZIIIIZ | XIYYIXI |
| 135 | YYIXIXI | YIXIXIY |
| 134 | ZXIXZII | ZIIIIZX |
| 346 | ZIIZXIX | ZXZIIII |

These are checked in `heptagon.json` and follow from §4. Rotation gives the same implications everywhere. Suppose \(r\le11\). The X and Z words each have a conflict, so (4) forces \(r=11\) and \(q=1\). Each sign of X,Z occurs at least twice and each sign of Y at least once. Thus at least one Y ray occurs just once at every site.

* For an X group of size two, both terms must match Z at both neighbors. Otherwise each of the first two cuts forces its second word, and those conflict.
* The unique term in a singleton Y group must match the pattern YYXXXXY, by the third cut.

Fix any site j. Start from a singleton Y group two steps before j. Its term matches X at j and the next site, so its X group at j cannot have size two. Thus at **every** j some X group has size at least three. The budget of eleven now forces both Y groups to be singletons everywhere. A term with Y at any site must then have Y at the next site and hence also two steps later, where X was required. This proves the lower bound 12.

## 4. Quantitative bound for all odd cycles

Number the vertices \(0,\ldots,2m\), cyclically. Work at c=0, with \(m\ge3\). Reflection means \(i\mapsto2m+1-i\) off 0 and fixes 0. We give the cuts explicitly.

**X and Y cuts.** Whenever A takes one site from each of \((1,2),(3,4),\ldots,(2m-1,2m)\), the crossing adjacency matrix between A and B is invertible over the binary field. Its determinant counts perfect matchings modulo two on the crossing edges of the path from 1 to \(2m\). The displayed pairs are the unique perfect matching, by successively taking the forced end edge. Thus in a word supported on \(0A\), the equations at B uniquely determine the A exponents given \(x_0\), and similarly for \(0B\). This proves fullness on A and B. In the descriptions below all unmentioned letters are I. Each stated word follows by taking the generator product at exactly its X and Y positions.

* With A all odd sites the first word has Y at 0 and 1, X at \(3,5,\ldots,2m-1\). Its partner is the reflection.
* With A consisting of 2 and \(3,5,\ldots,2m-1\), the word H has X at 0, Y at 2 and 3, X at \(5,7,\ldots,2m-1\). Its partner is \(K_0\). Also use the reflected cut.
* For \(1\le j\le m-2\), choose A to be the evens with \(2j+2\) replaced by \(2j+1\). Its word \(L_j\) has X at \(0,2,\ldots,2j\) and Z at \(2j+1,2m\). Its partner is \(\bar L_{m-1-j}\), where a bar denotes reflection.

There are \(m-1\) conflicts using distinct side occurrences of these m X cuts. Pair H with \(L_1\), \(\bar H\) with \(\bar L_1\), and \(L_j\) with \(\bar L_{m-j}\) for \(2\le j\le m-2\). In the last pairs X and Z disagree at \(2j\). Summing (3) and the paired upper bounds for each X ray gives
\[
              (m-1)(q-t)/2\le mt,\qquad t\ge a q.
\]

**Z cuts.** For \(1\le j\le m-1\) take
\[
 A=\{1,3,\ldots,2j-1\}\cup\{2j\}\cup\{2j+3,2j+5,\ldots,2m-1\}.
\]
The partner set B is the reflection of the set for \(m-j\). The first word \(F_j=K_1 K_3\cdots K_{2j-1}\) has Z at 0 and \(2j\), X at \(1,3,\ldots,2j-1\). For uniqueness in \(0A\), the omitted site \(2j+1\) forces \(x_{2j}=0\). The omitted even sites from \(2j+2\) through \(2m\) propagate zero along the trailing odds and to 0. The earlier omitted evens equate all leading odd exponents. This leaves exactly the stated generator product besides identity. Reflection gives the partner \(\bar F_{m-j}\) and fullness on both halves. The \(m-2\) pairs \(F_j,\bar F_{m+1-j}\), \(2\le j\le m-1\), conflict at \(2j\), using distinct sides. Hence for each Z ray
\[
             (m-2)(q-t)/2\le(m-1)t,\qquad t\ge b q.
\]

**Y count.** Put N equal to the number of sites, and let L count occurrences of Y eigenvectors over all sites and terms. Rotate the Y cut to each site i. For each Y ray group at i, the two sides demand at least \(2q-2t=4q-2k\) matches in total to Y at \(i+1\) and X at \(i+2\), by §2. Summing gives at least \(8Nq-2L\) directed matches. For a single term let \(y_i\) indicate a Y factor. Its matches are at most
\[
 \sum_i y_i(y_{i+1}+1-y_{i+2})\le\tfrac32\sum_i y_i .
\]
Indeed each positive contribution to \(\sum y_i(y_{i+1}-y_{i+2})\) starts a pattern 110, whose two ones are disjoint from those of every other such occurrence. Thus \(L\ge16Nq/7\).

Across all sites there are at least \(2N(q+\lceil aq\rceil)\) X occurrences and at least \(2N(q+\lceil bq\rceil)\) Z occurrences. Adding these and L, bounding the sum by Nr and taking an integer ceiling after division by N gives, when \(q>0\),
\[
 r\ \ge\ 4q+2\lceil aq\rceil+2\lceil bq\rceil+\lceil16q/7\rceil
 \ \ge\ D_m q.                                             \tag{5}
\]
Rearrange to get the claimed family bound. If \(q\le0\) the rational bound is immediate. For nine sites, \(r\le21\) gives \(q\ge3\) and the right side of the integer bound is at least 23. This proves \(r\ge22\).

For completeness, the upper bound in [Proposition II.2](https://arxiv.org/pdf/2209.06320) follows by removing the closing edge. Its sign multiplier is \(1-2[x_0=x_{2m}=1]\). The path term has a sum with \(2^m\) products by fixing the m odd sites. In the correction the endpoints are fixed, and the remaining path has a vertex cover of size \(m-1\). Fixing those bits again leaves only one-site factors, including signs from the fixed vertices. This gives \(2^{m-1}\) additional terms.

## 5. Two products on a five-site core

Let A be a five-site state such that on every triple Q the flattening image is one parity eigenspace of a weight-three Pauli word \(P_Q\). Assume that for any two sites i,j, the three triples containing them have three different axes at i. In particular two triples overlapping in two sites have different axes at both. Each pair flattening has rank four. Each axis occurs twice among the six triples at a site, since fixing the other site in four possible ways counts each triple twice and each axis four times. The three axes at any site give \(r(A)\ge6\) by §3 (the two other sites of each triple and its complement form full halves). Also **every nonzero one-site contraction has rank at least four**. Indeed choose a triple containing that site whose axis there has neither eigenray killed by the functional. The entire four-dimensional parity image maps onto the other two sites, since each of their parity basis strings occurs with the uniquely required bit at the contracted site. This is a rank-four flattening of the contracted state.

### Two-product lemma

For any two nonproportional five-site products u,v, there is a triple on which their projections onto the parity *opposite* the image of A are linearly independent. Here we project their triple factors only.

Suppose all ten pairs of projections are dependent. First, if the two products share a ray at i but differ at j, on every triple containing i,j that common factor must match the axis at i. Otherwise both entries are nonzero in the check basis, and the map from the other two factors' tensor space to opposite parity obtained by attaching that factor and projecting is injective. The two tensors on the other sites are not proportional. This requirement on three different axes is impossible, so the two products differ everywhere.

Call a triple hit if at least one of the two products matches all three axes there, regardless of eigenvalue. A product hits at most two triples. Two of its hits cannot meet in two sites, and three triples on five sites cannot all have pairwise intersection one (their complements would be pairwise disjoint pairs).

On an unhit triple both opposite projections are nonzero, since a product entirely of one parity must match all axes. They are proportional, so they have identical supports. In the check basis the support of a product is a subcube with one free coordinate per unmatched factor. If the projected support has one point, each product has at most one free coordinate, leaving a common fixed site with the same bit, impossible. If it has two points they differ exactly on the two free sites of each product, again leaving a common fixed site. Thus both products are free in all three coordinates. Normalize their three local vectors to \((1,z_i)\) and \((1,w_i)\). Proportionality implies that the ratios \(w_i/z_i\) have constant product over the subsets of indices of the given parity. For even parity compare each pair with the empty set, for odd parity compare singletons with the full set. In either case all ratios are the same sign, necessarily minus since the factors differ. Consequently
\[
                v_i\ \propto\ (P_Q)_i u_i
\]
at all three sites of an unhit Q.

If two different unhit axes occur at a site, the two local factors there are eigenvectors of the same third Pauli axis. This follows by multiplying one proportionality by the inverse of the other Pauli, using that two distinct Pauli matrices multiply to a scalar times the third. Three unhit axes at a site are impossible. At least six triples are unhit, giving at least 18 incidences. A site admits at most four such incidences, or at most two if it has only one unhit axis. Thus at least four sites have two unhit axes. At those sites both products match the same axis. Two hits overlapping in two sites would now require different axes at one of these four sites, impossible even between different products. So there are at most two hits in total. Eight unhit triples would require 24 incidences, more than 20. This proves the lemma.

## 6. The three seven-site states with a leaf

For each of 39, 41, 45, vertex 0 is a leaf, adjacent to vertex 1, 4, 6 respectively. A Hadamard on the leaf makes the state, up to a nonzero scalar,
\[
                    |00\rangle A + |11\rangle B.             \tag{6}
\]
The two displayed sites are the leaf and its neighbor. This follows by summing the two leaf signs. The remaining sites are listed in increasing order. A is their induced graph state and B differs by local Z factors on the remaining neighbors of the second displayed vertex.

The following finite hypotheses are checked from the edges and `leaves.json` by `verify.py`. Each core A and B satisfies §5 using the same ten unsigned words. Call a triple affected when its two images together span the full eight dimensions. Among affected triples there are two conflicting words. For clarity, examples of such pairs in increasing core order are ZZIIX and YIIXY for 39, YYIIX and IXYIY for 41, YYXII and XZIZI for 45. The checker only needs existence. The two images on each affected triple are complementary because they are eigenspaces of the same word.

Suppose (6) has a sum of length at most eleven. Minimize its length r, and then minimize the number c of terms with the first two factors not proportional to either 00 or 11. Call these terms mixed. Let a,b count the other terms with first factors 00 and 11 respectively. We cannot have \(c=0\), since both core ranks are at least six.

### At least two terms of each aligned kind

Fix an affected triple Q and let P be its complementary pair of core sites. The matrix of all r triple columns on Q has rank eight, because the image of (6) is full there. Apply to the displayed sites a generic linear functional supported on the coordinates 01 and 10. It annihilates (6). Each mixed term has some nonzero off-diagonal coordinate by the product condition, so a functional can be chosen nonzero on every mixed term (avoid finitely many proper lines). Thus the pair columns on P of the mixed terms span dimension at most \(r-8\le3\). Indeed their matrix rows, scaled by these nonzero coefficients and padded by zeros elsewhere, lie in the relation space of the Q columns.

Take a nonzero functional on P killing those mixed columns. On the 00 slice of (6) the contraction is nonzero by pair rank four of A. Hence \(a\ge1\). If \(a=1\), the sole term must give a triple product in the image on Q, matching every letter. The argument works on every affected Q, contradicting their conflict. Similarly \(b\ge2\). Thus \(a,b\ge2\) and \(c\le7\).

### Why exactly seven mixed terms would be needed

Partition the mixed core products into nonempty blocks whose spans form a direct sum, splitting further until no block can be partitioned into two nonempty parts with disjoint spans. Denote a block size by s. Its core columns are dependent, since the off-diagonal cancellation already holds separately in each block, with the functional above giving a relation with all coefficients nonzero. So the core span has dimension at most \(s-1\).

The following dimension fact is the qubit case of [Lovitz and Petrov, Theorem 4](https://arxiv.org/pdf/2103.15633#page=5). We give a direct proof. In an indecomposable block in this sense, if d sites have varying local rays, its span has dimension at least \(d+1\). More generally each newly added varying site raises the span dimension by at least one, starting from dimension one on the empty set. For proof, at any intermediate subset of sites its columns still cannot split as a direct sum. Such a splitting would persist on tensoring each column with its remaining factors. At the next varying site choose a coordinate system so each factor is proportional to \((1,z_j)\), possible by avoiding finitely many rays. Disregard individual nonzero column scalars. If W is the previous row space in \(\mathbb C^s\), the new one is \(W+W\operatorname{diag}(z_j)\). If there were no increase, W would be invariant under this diagonal and hence under all its spectral projectors, which are polynomials in the diagonal by interpolation. Then W splits across the distinct values of \(z_j\). Its dimension would be the sum of the ranks of the corresponding column groups, giving a forbidden direct sum. This proves the dimension assertion. In particular \(d\le s-2\).

Each block alone represents a sum supported on 00 and 11. For \(s\le3\), at most one core factor varies, so each of the two diagonal slices costs at most one product. For \(s=4\), at most two vary, and each costs at most two by matrix rank. A dependent block has \(s\ge2\). Consequently in all these cases the block could be replaced with at most s aligned terms, contradicting the two minimizations. All blocks have size at least five. Since \(c\le7\) there is exactly one, with \(5\le c\le7\).

Now \(\min(a,b)\le3\). If a core site did not vary across this block, contracting there to kill the common factor would leave at most three terms on the smaller diagonal slice, contrary to the one-site contraction bound in §5. Thus all five sites vary, forcing \(c=7\) and \(a=b=2\). The block has span dimension exactly six. Starting the dimension argument at **any** core pair and adding the other three varying sites shows that the pair columns of the block always span at most three dimensions.

### Final contradiction

For each triple kill the mixed columns on its complementary pair as before. The nonzero contraction of A must be in the span of the two 00 terms' triple products. Thus their opposite parity projections are dependent on every triple. Their full core products are nonproportional by minimality of r, contradicting the two-product lemma. This proves \(r\ge12\) in each leaf case.

## 7. Finite certificates and scope

For every selected input, `cuts.json` supplies a site and up to two words per axis with sets S containing the site. The checker uses the actual amplitude array. It verifies both half ranks by orthogonality, verifies each Pauli action up to scalar, checks conflicts, and applies (4) or the count limited to available axes. The field `lower` records only this count. The heptagon and leaf proofs then upgrade four rows. For `products.json` each local factor is a pair of Gaussian integers, each stored as [real, imaginary]. The checker evaluates the sum at **every** bit string by integer arithmetic and requires one common nonzero ratio to the target. Thus the search method, including its local basis changes, need not be trusted. A dash below means no upper certificate here.

| Sites | proved lower | upper certificate | count |
|---:|---:|---:|---:|
| 5 | 6 | 6 | 1 |
| 7 | 12 | 12 | 6 |
| 9 | 22 | 24 | 70 |
| 9 | 22 | — | 43 |
| 9 | 21 | 24 | 43 |
| 9 | 16 | 24 | 2 |

The five-site input is the standard cycle. Representatives 40 and 288 are connected 2-regular graphs, checked directly. Local invertible changes and permutations preserve rank because they take products to products in both directions. Thus any asserted orbit extension only needs the equivalence of the representatives to the other members. No enumeration of orbits is required here.

## 8. Reduction for the exceptional nine-site rows

Write p for the rank of the six-site triangular prism graph state, with triangles 012 and 345 and matching 03, 14, 25. For either of 487 and 533, with rank r, we have
\[
                  \min(r,20)=\min(2p,20).
\]
In particular the two rows attain 16 together if \(p=8\), attain 18 together if \(p=9\), and are both in 20–24 otherwise. We do **not** determine p.

Hadamards on leaves 0,1 give \(|000\rangle A+|111\rangle B\) on the leaves, their common neighbor and the remaining six sites. A is the prism state, B a product of local Z operators applied to it. Both are full rank eight across every three-three split. These facts are checked using `prism.json`, listing the common neighbor followed by the core in prism order. The two branches give \(r\le 2p\).

Suppose \(r\le19\). Again choose a shortest sum with as few mixed terms as possible, now taking only 000 and 111 as aligned. For any two displayed sites call a term bad there if its two factors have a nonzero off-diagonal coordinate. The other displayed site together with *any* three core sites has flattening rank 16, by the two independent diagonal blocks of rank eight. As in §6 a generic off-diagonal functional on the selected two sites yields a relation with coefficients nonzero precisely on their bad terms. More precisely, contracting leaves a zero tensor, so the columns of those terms on the other three core sites have span dimension at most \(r-16\le3\), by the same row space argument as in §6.

For each of the three bad sets, even its **whole core** span has dimension at most three. Here is a useful elementary justification. If four product columns are independent, normalize all their individual factors to \((1,z)\) in local bases. On a subset of sites the row space is spanned by the squarefree coordinate monomials evaluated on the four columns, including the constant row. Until its dimension is four, some unused site must increase dimension. Otherwise it is invariant under every unused diagonal, so adjoining all the remaining sites leaves it unchanged. Starting with dimension one, some subset of at most three sites therefore witnesses independence. Padding to three preserves independence by the constant coordinates. This contradicts the preceding bound.

Split the mixed core columns into indecomposable blocks as in §6. The off-diagonal cancellation on each displayed pair holds separately in each block, including after contraction of the third displayed site. Thus each block by itself is supported on 000 and 111. In a block of rank h, count the h basis columns belonging to the three bad sets. Each belongs to at least two, because two good pairs force all three bits fixed and equal. Each set contains at most three basis columns, so \(2h\le9\), or \(h\le4\). Moreover the block columns are dependent, by choosing a bad pair for some term and contracting that pair and the third displayed site so the chosen term has nonzero coefficient. The block thus has size \(s\ge h+1\). At most \(h-1\) core sites vary, by the dimension fact in §6.

For \(h=1,2,3\), replacing the two diagonal slices separately costs at most 2, 2, 4 terms respectively, all at most s. For \(h=4\) we have \(s\ge6\). Otherwise s is five and every nonzero relation has full support, since a column absent from the unique relation would split off as an independent block. The bad-pair relation just constructed would force all the block columns to belong to one bad set of rank at most three, impossible. With at most three varying core sites, each slice now costs at most three products. Indeed two independent two-by-two matrix slices span a pencil containing a nonzero singular matrix, since the homogeneous quadratic determinant has a projective zero over the complex numbers. Use that rank-one matrix and a second matrix of rank at most two as a basis. Dependent slices cost at most two. Thus at most six aligned terms replace the block. All cases contradict minimality, so no mixed terms occur. This proves \(r=2p\) whenever \(r\le19\), which together with the upper bound proves the identity.
