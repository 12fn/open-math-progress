# Three auxiliary variables for signed Hultman distributions

## Theorem

Fix the signed circular order \((+1,\ldots,+n)\), \(n\ge1\). Count signed circles on these genes up to rotation and simultaneous reversal of order and all signs. A move changes the pairing of at most \(k\) adjacency edges. Intermediate pairings may have any number of chromosomes.

**Both complete distance rows, for \(k=3,4\), are computable exactly in polynomially many bit operations in \(n\).** More generally we can compute the joint enumerator
\[
 \sum_Q u^{o(Q)} v^{r_1(Q)} w^{r_2(Q)}
\]
in polynomial bit time. Here \(Q\) ranges over one-chromosome circles, \(o\) counts odd breakpoint half-lengths, and \(r_i\) counts half-lengths congruent to \(i\bmod 3\). A specified full cycle type can also be counted in polynomial time.

The proof uses the signed matching contraction of [Kanunnikov and Vassilieva, Theorem 2 and §4.2](https://arxiv.org/abs/1409.4356) and the [base double count](base/proof.md). The choice of three auxiliary variables is motivated by the near-hook support in [Vassilieva (21)–(23)](https://arxiv.org/pdf/1111.6215#page=6). The power sums below are a deformed specialization of the kind used for super Jack polynomials. For related kernels and differential identities see [Hallnäs, §§3–4](https://arxiv.org/abs/0712.1496). We give the reduction directly, including the combinatorics. No symmetric-function theorem or computational complexity assumption about evaluating Jack polynomials is needed.

## 1. Which matching is fixed?

On the \(2n\) distinct gene extremities write \(I\) for the pairing within genes, \(B\) for the fixed circle's black adjacencies, and \(G\) for a variable gray adjacency matching. A two-color union of matchings consists of alternating cycles, with coincident edges retained as parallel edges. The length of a part is half the number of edges in a cycle. Write \(p=p(B,G)\) for the multiset of such lengths. Use \(m_j\) for the multiplicity of \(j\), \(\ell=\sum_j m_j\), and \(z_p=\prod_j j^{m_j}m_j!\).

A one-chromosome \(G\) is characterized by connectivity of \(I\cup G\). Traversal from the tail of gene 1 across that gene recovers exactly one rooted signed word starting with \(+1\), and each such word gives the matching back. Thus the number of circles is
\[
 L_n=2^{n-1}(n-1)!.
\]
Let \(C(p)\) count these circles of type \(p\). For now fix \(B,G\) of type \(p\) without any restriction involving \(I\). Let \(D(p)\) be the number of matchings \(J\) such that both \(B\cup J\) and \(G\cup J\) are connected. Identifying corresponding alternating cycles in color order proves independence from the chosen pair of type \(p\).

For fixed \(B\), distribute its \(n\) labeled edges into blocks of sizes \(p\), and on each size-\(j\) block form a single alternating cycle with a matching, in \(L_j\) ways by the same traversal. There are
\[
 \frac{n!}{\prod_j (j!)^{m_j}m_j!}\prod_j L_j^{m_j}
 =\frac{2^{n-\ell}n!}{z_p}
\]
choices of \(G\). Multiply by \(D(p)\) to count pairs \((G,J)\). Choosing \(J\) first gives \(L_n C(p)\), since the colored cycle \((J,B)\) can be mapped to \((I,B)\) by relabeling the vertices. Consequently
\[
 C(p)=\frac{2n}{2^\ell z_p}D(p).\qquad\text{(1)}
\]

### Contraction

We have \(D((1))=1\). At weight \(n>1\), select any occurrence of a part \(j\) and let \(S\) be the remaining multiset. Commas adjoin parts. Then
\[
 D(p)=(j-1)D(S,j-1)
     +\sum_{a=1}^{j-2}D(S,a,j-1-a)
     +\sum_{k\in S}2k D(S\setminus\{k\},j+k-1).\qquad\text{(2)}
\]
Omit the first term when \(j=1\). Each occurrence in the last sum is used separately.

Indeed fix one vertex on the chosen cycle and choose its partner in \(J\). Neither neighbor in \(B,G\) can be chosen since that would isolate a common edge in a union required to be connected. Remove the two vertices and splice the free ends of each color together. In each union with \(J\) this contracts a three-edge path to an edge, preserving connectivity in both directions. For a given allowed partner the process is invertible. A partner on another cycle of length \(k\) has \(2k\) choices and the two opened cycles join into a cycle of length \(j+k-1\). On the chosen cycle number the positions \(0,\ldots,2j-1\) from the fixed vertex. At an allowed odd position \(2a+1\), the two arcs each have like-colored cut edges at their ends. They close separately with \(2a\) and \(2(j-1-a)\) remaining vertices. At the \(j-1\) nonzero even positions the two cut edges of each arc have opposite colors, so the remaining arcs join. These descriptions also allow opened paths consisting of a single vertex.

## 2. A degree-lowering operator

Let \(t=(x,y,z)\), \(h=(1,1,-2)\), and work over \(\mathbb Q\). Define
\[
 R_j=\sum_{i=1}^3 h_i t_i^j=x^j+y^j-2z^j,\qquad
 R_p=\prod_{j\in p} R_j .
\]
In particular \(R_0=0\). Write \(\partial_i=\partial/\partial t_i\). For \(i<k\) let \(Q_{ik}\) take the polynomial quotient by \(t_i-t_k\) in \(t_i\), discarding the remainder. Equivalently,
\[
 Q_{ik} f=\frac{f-f|_{t_i=t_k}}{t_i-t_k}.
\]
This linear extension is important when computing on individual monomials. Define
\[
 T f=\sum_i\left(\frac{2}{h_i}t_i\partial_i^2 f+h_i\partial_i f\right)
   +2\sum_{i<k}Q_{ik}\left(h_k t_i\partial_i f-h_i t_k\partial_k f\right).
\qquad\text{(3)}
\]
It lowers total degree by one and has integer matrix entries. The numerator inside each quotient on \(R_j\) is \(j h_i h_k(t_i^j-t_k^j)\), divisible by \(t_i-t_k\). By the product rule for the numerator this remains true on products of the \(R_j\). On such products the entire quotient term acts by the ordinary first-order product rule.

**Single factor.** For \(j\ge1\),
\[
 T R_j=j(j-1)R_{j-1}+j\sum_{a=0}^{j-1} R_a R_{j-1-a}.\qquad\text{(4)}
\]
To check this, expand the right-hand sum. For each pair \(i<k\) the two orders of the cross term give
\[
 2j h_i h_k \sum_{a=0}^{j-1}t_i^a t_k^{j-1-a}
   =2j h_i h_k\frac{t_i^j-t_k^j}{t_i-t_k},
\]
as in (3). The diagonal contribution including the first term of (4) is
\[
 \sum_i \big(j(j-1)h_i+j^2 h_i^2\big)t_i^{j-1}
  =\sum_i \big(2j(j-1)+j h_i^2\big)t_i^{j-1},
\]
as \(h_i+h_i^2=2\). This is precisely the first sum in (3) applied to \(R_j\). The endpoint terms involving \(R_0\) vanish, even when \(j=1\).

**Two distinct factors.** The additional terms obtained by differentiating two occurrences, of lengths \(j,k\), give per unordered pair
\[
 \sum_i 2\frac{2}{h_i} t_i(\partial_i R_j)(\partial_i R_k)
    =4jk R_{j+k-1}.\qquad\text{(5)}
\]
The untouched factors multiply (4) and (5). This accounts for every term, including equal lengths at different occurrences.

Thus \(T R_p\) is exactly the formal right side of (2) with each \(D(q)\) replaced by \(R_q\), **summed over choices of the distinguished occurrence with weight \(j\)**. In particular each unordered pair in (5) arises with \(2jk\) from each of the two choices of distinguished occurrence. The sum of the weights of all distinguished occurrences is \(n\).

Define functionals on homogeneous polynomials by
\[
 \lambda_1 f=-[z]f,\qquad \lambda_n f=\lambda_{n-1}(T f)\quad(n\ge2).
\]
Then for every \(p\vdash n\),
\[
 \boxed{\lambda_n R_p=2\,n!\,D(p).}\qquad\text{(6)}
\]
The initial value on \(R_1\) is 2. In the inductive step the smaller terms each supply the common factor \(2(n-1)!\). The weighted sum (2) supplies \(n D(p)\). There is no need to assume linear independence of the products \(R_p\).

For one specified type we can therefore expand just \(R_p\) and compute
\[
 C(p)=\frac{\lambda_n R_p}{(n-1)!\,2^\ell z_p}.\qquad\text{(7)}
\]
The key to all the marked counts is to do the summation over types before applying this functional.

## 3. Marking without generating partitions

Let \(P_j\) be a monomial of coefficient 1 for each part of length \(j\). For the joint enumerator use
\[
 P_j=u^{[j\text{ odd}]}v^{[j\equiv1\bmod3]}w^{[j\equiv2\bmod3]}.
\]
Let \([\,\cdot\,]_n\) select total degree \(n\) in \(t\) only. In the formal series
\[
 K=\exp\left(\sum_{j\ge1}\frac{P_j R_j}{2j}\right),
 \quad
 [K]_n=\sum_{p\vdash n}\frac{R_p\prod_{j\in p}P_j}{2^\ell z_p},
\]
the identity follows by taking the \(m_j\)-th term in each exponential. Every fixed degree is a finite calculation. Extend \(\lambda_n\) coefficientwise over the marks. By (7) the desired polynomial is
\[
 H_n(P)=\sum_{p\vdash n} C(p)\prod_{j\in p}P_j
       =\frac{\lambda_n [K]_n}{(n-1)!}.\qquad\text{(8)}
\]
In particular \(H_n(1)=L_n\).

### The algorithm

Only three univariate series are needed since \(K\) is their product. For \(h=1,-2\) put
\[
 F_m^{(h)}=2^m m!\,[s^m]\exp\left(h\sum_{j\ge1}\frac{P_j s^j}{2j}\right).
\]
Formal differentiation and coefficient comparison give \(F_0^{(h)}=1\) and
\[
 F_m^{(h)}=h\sum_{j=1}^m 2^{j-1}
          \frac{(m-1)!}{(m-j)!}\,P_j F_{m-j}^{(h)}.\qquad\text{(9)}
\]
All scalars are integers. For successive \(j\) the scalar starts at \(h\) and is multiplied by \(2(m-j)\).

Compute \(W_n(e)=\lambda_n(t^e)\) for nonnegative triples \(e\) of sum \(n\). Start at degree 1 with the values \(0,0,-1\) on \(x,y,z\). With \(b_i\) the \(i\)-th unit vector, (3) gives
\[
\begin{aligned}
 W_n(e)={}&\sum_{i:e_i>0}\left(\frac2{h_i}e_i(e_i-1)+h_i e_i\right)
                  W_{n-1}(e-b_i)\\
          &+2\sum_{i<k}(h_k e_i-h_i e_k)
                \sum_{r=0}^{e_i-1} W_{n-1}\big(e-(r+1)b_i+r b_k\big).
\end{aligned}\qquad\text{(10)}
\]
Indeed \(Q_{ik}\) replaces \(t_i^{e_i}\) by the quotient of \(t_i^{e_i}-t_k^{e_i}\) by \(t_i-t_k\). Denote the inner sum by \(S_{ik}(e)\). It is zero when \(e_i=0\), and otherwise
\[
 S_{ik}(e)=W_{n-1}(e-b_i)+S_{ik}(e-b_i+b_k).
\]
In increasing lexicographic order of \(e\) the second entry is already computed. This needs a constant number of integer additions and multiplications per triple.

Substitute the series and these weights into (8). The final formula is
\[
 \boxed{H_n(P)=
  \frac{\displaystyle\sum_{a+b+c=n}
   W_n(a,b,c)\binom{n}{a,b,c}
   F_a^{(1)}F_b^{(1)}F_c^{(-2)}}
       {2^n n!(n-1)!}.}\qquad\text{(11)}
\]
It involves no divisions on polynomials until the final coefficientwise exact division. The \(W_n\) need not be symmetric in \(a,b\). One can combine the two weights for \(a\ne b\) because the other factors are symmetric. In [signed.py](signed.py), `moments` implements (10), `factors` implements (9) and `evaluate` uses \(\binom n c\binom{n-c}a\) in (11), grouping the terms at fixed \(c\) before multiplying by \(F_c^{(-2)}\). All divisions, signs of final coefficients and totals are checked.

## 4. Minimum moves and the two rows

The following is the projection of [Alexeev, Pologova and Alekseyev, equations (2)–(3)](https://arxiv.org/abs/1503.05285), with the proof included to fix move conventions. For \(p\vdash n\) put
\[
 g=\sum_{j\in p}\big(2\lfloor j/3\rfloor+[j\equiv2\bmod 3]\big)
   =\frac{2n-2r_1-r_2}{3}.
\]
The minimum distances are
\[
 \begin{aligned}
 d_3&=\sum_{j\in p}\lfloor j/2\rfloor=(n-o)/2,\\
 d_4&=\lceil g/2\rceil
     =\sum_{j\in p}\lfloor j/3\rfloor+\lceil r_2/2\rceil
     =\left\lceil\frac{n-r_1-\lfloor r_2/2\rfloor}{3}\right\rceil .
 \end{aligned}\qquad\text{(12)}
\]
The last equality follows by writing \(n=3\sum\lfloor j/3\rfloor+r_1+2r_2\) and taking the two parities of \(r_2\).

In a move cutting \(s\) gray edges, each resulting cycle in the affected region needs a reinserted edge, since the cuts left paths. Thus at most \(s\) new cycles occur. For a 3-break, \(o\) can increase by at most three and has the parity of \(n\), so \(d_3\) in (12) drops by at most one. For a 4-break, \(2r_1+r_2\) can increase by at most eight. Since \(g\) is integral, it drops by at most two. Both proposed distances vanish at the target, proving lower bounds.

To attain them, in any cycle of length at least \(k\) cut \(k\) consecutive gray edges, pair across each of the \(k-1\) intervening black edges and join the remaining two ends. This creates \(k-1\) units plus a residual part shortened by \(k-1\). Iterate until all lengths are below \(k\). For \(k=3\) resolve each remaining 2-cycle directly. For \(k=4\) resolve each remaining 3-cycle directly and take the remaining 2-cycles in pairs with a possible last singleton. Direct resolution rematches the indicated edges to black. Each shortening decreases the corresponding floor sum by one and for \(k=4\) preserves \(r_2\). The residual costs agree with (12). The moves permit arbitrary intermediate chromosome counts and also cover \(n<k\).

Hence the joint histogram projects to the two rows. For faster separate computations use \(P_j=s^{\lfloor j/2\rfloor}\) for the first row, and \(P_j=s^{2\lfloor j/3\rfloor+[j\equiv2\bmod3]}\) for the second, grouping exponents \(g\) by \(\lceil g/2\rceil\). Output all cells beginning at 0 and ending at \(\lfloor n/2\rfloor,\lfloor(n+1)/3\rfloor\) respectively. Indeed \(n-3d_4=r_1+2r_2-3\lceil r_2/2\rceil\ge-1\) and the 3-break bound is immediate. The single part \(n\) attains both bounds and has positive count by (1) and the first term of (2) inductively.

## 5. Bit complexity

Write \(d=3\) for joint marks, \(d=1\) for either direct substitution. Each coordinate of a mark exponent for weight \(m\) is between 0 and \(m\), including all products formed in (9) and (11) of total weight \(m\). In the joint case one may encode \((o,r_1,r_2)\) as \(o+(n+1)r_1+(n+1)^2r_2\). Exponent addition has no carries for these products. This index is polynomial in \(n\), and the coefficients are kept separately. There is no evaluation at exponentially large mark values.

Here are explicit size bounds, including cancellation in the intermediate computations. Let \(\|\cdot\|_1\) be the sum of absolute values of the coefficients.

* At degree \(m\ge2\) the sum of absolute multipliers in a row of (10), including repetitions, is at most \(32m^2\). Indeed the local terms contribute at most \(2\sum_i e_i^2\), and each of three pairs contributes at most \(4m^2\). Thus every \(W_m\) has absolute value at most \(32^{m-1}(m!)^2\), and a prefix is bounded by \(m\) times the preceding maximum.
* \(\|F_m^{(h)}\|_1\le 2^m m!\) by induction from (9). Each of the \(m\) terms contributes at most \(2\cdot 2^{j-1}(m-1)!/(m-j)!\cdot 2^{m-j}(m-j)!=2^m(m-1)!\). This bounds partial sums as well.
* By submultiplicativity the norm of a single product in the numerator of (11), including its multinomial but before its \(W_n\), is at most \(2^n n!\). A sum of absolute contributions to the numerator is at most \(\binom{n+2}{2}32^{n-1}(n!)^2 2^n n!\). These estimates also bound intermediate convolutions by expanding absolute contributions before grouping. Factorials, binomials, loop indices and the denominator obey the same \(O(n\log(n+1))\) bit bound. The integer products before cancellation or division have this bit bound as well.
* For (7) alone, multiplying the factors one at a time uses only triples and has norm at most \(4^\ell\). Also \(z_p\le n!\), for instance by counting permutations of cycle type \(p\), or just \(z_p\le n^{2n}\) by direct bounds. So this additional algorithm is polynomial too.

For a single requested size, (10) through degree \(n\) uses \(O(n^3)\) arithmetic operations. There are \(O(n^2)\) terms in (9) through degree \(n\) and each needs \(O((n+1)^d)\) work for a monomial shift and scaling. There are \(O(n^2)\) triples in (11). Each takes at most two schoolbook convolutions on arrays of size \(O((n+1)^d)\). Pascal's triangle and a factorial list suffice for the scalars. Thus a dense implementation uses \(O(n^{2+2d})\) integer operations and \(O(n^2+n^{d+1})\) integer cells, keeping only adjacent degrees for (10). No partition list enters these bounds.

With schoolbook multiplication and long division, this gives \(O(n^{4+2d}\log^2(n+1))\) bit work with indexed memory, including index arithmetic. Even if each access is implemented by a full sequential scan of the polynomial-size storage with addresses, the time remains polynomial on a bit Turing machine. Decimal conversion by repeated division is likewise polynomial. The sparse dictionaries in the reference program are optional. Even linear search among all their keys preserves polynomial time. This proves the claimed bit result, independently of the finite tests.

## 6. Second derivation of (8) by insertion

Here is a separate check of the combinatorial interpretation and normalization. It gives (8) from the insertion recurrence of [APA, Theorem 3.1](https://arxiv.org/abs/1503.05285) using (3)–(5), without the simultaneous connection count or the double count.

In this section regard the \(P_j\) as independent indeterminates. Define
\[
 \mathcal L=\sum_{a\ge1}\left(a\sum_{i=1}^a P_i P_{a+1-i}
                   +a^2 P_{a+1}\right)\frac{\partial}{\partial P_a}
       +2\sum_{a,b\ge1}abP_{a+b+1}
                  \frac{\partial^2}{\partial P_a\partial P_b}.
\]
The combinatorial polynomials satisfy \(H_1=P_1\) and \(m H_{m+1}=\mathcal L H_m\). Here is the insertion argument, as in the [base proof](base/proof.md). Keep gene 1 rooted. Insert one gene into a black junction and a gray junction, with either gray orientation, and relabel by the new black order. Each output has \(m\) preimages, one per choice of nonroot gene to delete. Deleting and splicing both junctions recovers both insertion sites, and traversal from the root recovers the orientation.

For different cycles of sizes \(a,b\), the opened paths join into a single cycle of size \(a+b+1\), for both orientations and \(ab\) edge choices. The ordered second derivative selects distinct occurrences, also when \(a=b\). In one cycle of size \(a\), choose the black edge in \(a\) ways and vary the gray edge. The two paths have \(2(i-1)\) and \(2(a-i)\) edges for \(1\le i\le a\), once each in order around the cycle. One orientation closes each separately with two additional edges, producing lengths \(i,a+1-i\). The other joins the paths, producing length \(a+1\). This follows by assigning the gray stubs to the two new extremities in the two possible ways, with the black assignments fixed. This includes paths of zero edges and proves the recurrence.

Now \(T K=\mathcal L K\). Indeed write \(S=\sum_j P_jR_j/(2j)\). The quotient terms on \(e^S\) obey the first-order chain rule, degree by degree, since each numerator on \(S\) vanishes on the corresponding diagonal. Hence
\[
 \begin{aligned}
 \frac{T K}{K}
 &= T S+\sum_i\frac{2}{h_i}t_i(\partial_i S)^2\\
 &=\frac12\sum_{a\ge1}aP_{a+1}R_a
   +\frac12\sum_{a,b\ge1}P_{a+b+1}R_aR_b
   +\frac12\sum_{a,b\ge1}P_aP_bR_{a+b-1}.
 \end{aligned}
\]
Here the first two terms use (4) and \(R_0=0\). Direct differentiation in the independent marks gives the same three terms for \(\mathcal L K/K\). Since \(T\) lowers auxiliary degree,
\[
 \lambda_{m+1}[K]_{m+1}=\lambda_m T[K]_{m+1}
       =\mathcal L\lambda_m[K]_m .
\]
At degree one \(\lambda_1[K]_1=P_1\). Dividing the last recurrence by \(m!\) proves (8) by induction, after which the desired substitutions are valid.

## 7. Scope of verification

[Kernel.lean](lean/Kernel.lean) formalizes the algebra in §2 and the monomial computation (10) in Mathlib. The theorem `Signed.count_by_table` combines them and proves (6) in terms of the table from (10), given the initial value and weighted contraction. Its iteration index is \(k=n-1\). The formal list recurrence permits parts of size zero to include the endpoints in (4). Extend \(D\) by zero on lists containing zero. Such a list gives zero after a weighted step, since terms removing the zero have coefficient zero and all other terms retain a zero. Thus the hypotheses hold by §1. The expansion in the statement is a mathematical specification of a product tested against the table. Repeated states can be collected as in (7), and (11) avoids expanding individual types altogether. See [the Lean notes](lean/README.md).

[verify.py](verify.py) checks the numerical implementation offline.

* Literal rooted words use distinct unsigned gene orders after gene 1 and all sign assignments to those genes. The graph walk alternates a variable edge with a fixed junction. This checks the full joint marks through size 8.
* Through size 6, a breadth-first search uses all perfect matchings, recursively pairing the first remaining vertex. Two matchings are at one move or less precisely when they share at least \(\max(0,n-k)\) edges. Buckets indexed by subsets of this size are cliques. A bucket can be discarded on its first expansion, since the first dequeued member has minimum distance among its members. This checks both projected rows directly without (12).
* The plain sum (10) is compared to the prefix implementation through size 64. Direct multiplication of \(R_p\) and (7) are compared to the signed column in [the cycle file](base/certificates/cycles.tsv) for all types through 30. Aggregating this file also checks the joint computation (11) through 30.
* The two univariate substitutions are checked against [the signed 3-break](base/certificates/A264615.txt) and [4-break](base/certificates/A264617.txt) rows through size 64. At size 64 the joint computation is also replayed, checked against [the new certificate](certificates/joint64.tsv) and projected to those same rows. This last certificate is an output of (11). The full triple counts at 64 have no separate external oracle here.

Only the tests visit a list of partitions or enumerate genomes. The proof of the theorem is independent of the files.

### Discarded normalization

Weighting each distinguished occurrence by \(2j\) in the interpretation of (3) would double the contraction on the right. Already \(T R_2=2R_1\), whereas doubling the weights would predict \(4R_1\). The normalization in (6) has just one initial factor of 2. This issue is resolved, and no step of the theorem is conjectural.
