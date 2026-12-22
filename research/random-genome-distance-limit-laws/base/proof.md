# Signed circular genomes at every fixed break size

## Theorem

Take \(n\ge1\) labeled genes, each with two distinct extremities. Fix one signed reference circle. An adjacency matching may have any number of circular chromosomes, including single-gene circles. A step rematches at most \(k\) adjacency edges, with no chromosome restriction at intermediate times.

**One uniform algorithm computes the entire table \(H_k^h(n,d)\) of counts by chromosome number and minimum distance to the reference, in \(n^{O(k)}\) bit operations for every fixed \(k\ge2\).** We include zero entries for \(1\le h\le n,\ 0\le d<n\). We also obtain a polynomial bit algorithm for the joint inventory of chromosome number and all breakpoint half-length residue counts modulo any fixed positive integer.

[Alexeev, Pologova and Alekseyev, Theorem 3.1 and §4.3](https://arxiv.org/pdf/1503.05285) give the full cycle enumeration and its application to distances. [Alekseyev and Pevzner, Theorem 3](https://journals.plos.org/ploscompbiol/article?id=10.1371/journal.pcbi.0030209) state the multi-break duality used below. Our task is the complexity of the joint distribution. We extend the [supplied three-variable proof](base/proof.md), which uses the matching contraction of [Kanunnikov and Vassilieva](https://arxiv.org/abs/1409.4356). We include the derivation so that neither a complexity assumption about a full cycle enumeration nor an external convention on steps is needed.

## 1. Two matching counts

Write \(I\) for the within-gene matching, \(B\) for the fixed adjacencies and \(G\) for variable adjacencies. A union of two matchings has alternating cycles, retaining shared edges twice. Write \(c(A,C)\) for the number of cycles of \(A\cup C\). Traversing \(I\cup G\) reads each gene exactly once, with its direction determined by its entry extremity. Starting elsewhere or traversing a chromosome backwards changes no adjacency. Thus a matching records precisely the circular chromosomes in the question, with \(h=c(I,G)\). We have \(c(I,B)=1\).

Let \(p=p(B,G)\) be the multiset of **half-lengths**, the numbers of black edges on the cycles of \(B\cup G\). Its weight is \(n\). Put \(m_j=\#\{j\text{ in }p\}\), \(\ell=\sum_j m_j\), \(z_p=\prod_j j^{m_j}m_j!\). Use an indeterminate \(u\). Define
\[
 C_u(p)=\sum_{G:\,p(B,G)=p}u^{c(I,G)},\qquad
 D_u(p)=\sum_{J:\,c(B,J)=1}u^{c(G,J)}
 \quad\text{for any fixed pair }(B,G)\text{ of type }p.
\]
The second polynomial is independent of the pair, since alternating cycles of corresponding lengths admit color-preserving identifications. In that sum \(J\) plays the role of \(I\).

For a fixed matching on \(2j\) vertices there are \(L_j=2^{j-1}(j-1)!\) matchings forming a single cycle with it. Start with one fixed edge in a fixed direction, then choose the order and direction of the remaining fixed edges. The jumps between them, including the return, are exactly the new matching. This bijection works at \(j=1\) too.

For fixed \(B\), the number of \(G\)'s of type \(p\) is
\[
 \frac{n!}{\prod_j (j!)^{m_j}m_j!}\prod_j L_j^{m_j}
 =\frac{2^{n-\ell}n!}{z_p}.
\]
Indeed first block the labeled edges of \(B\), then make one cycle per block. Multiply this by \(D_u(p)\) to count weighted pairs \((G,J)\). Choosing \(J\) first instead gives \(L_n C_u(p)\), since for each such \(J\) there is a relabeling taking \((B,J)\) to \((B,I)\), preserving the type and carrying the exponent to the desired chromosome count. Thus
\[
 C_u(p)=\frac{2n}{2^\ell z_p}D_u(p).\qquad\text{(1)}
\]

### One contraction

We have \(D_u((1))=u\). For \(n>1\), distinguish any occurrence \(j\) with remaining multiset \(S\). Commas append parts. Extend \(D_u\) by zero on lists containing a zero. Then
\[
 D_u(p)=(j-1+u)D_u(S,j-1)
       +\sum_{a=1}^{j-2}D_u(S,a,j-1-a)
       +\sum_{l\in S}2l D_u(S\setminus\{l\},j+l-1).
\qquad\text{(2)}
\]
The last sum uses occurrences, and empty sums vanish.

To see this, fix a vertex \(v\) in the distinguished cycle and choose its mate \(w\) in \(J\). Its black neighbor is forbidden because it isolates a two-edge cycle in \(B\cup J\). Remove \(v,w\) and their \(J\)-edge. In each other color splice the two freed ends, except that a direct edge \(vw\) of that color just disappears. If there was no direct edge, the splice contracts a three-edge path in that color's union with \(J\). Even if the endpoints are matched to one another in \(J\), this preserves the number of components. For fixed \(v,w,B,G\) any remaining \(J\) extends uniquely by \(vw\), so connectivity and counts can be tested after contraction with the following weights.

* If \(w\) is the gray neighbor, it is allowed exactly when \(j>1\). A component disappears from \(G\cup J\), giving \(u\), and splicing black shortens the distinguished cycle to \(j-1\).
* If \(w\) is on a different cycle of size \(l\), the splices join two opened paths, giving \(j+l-1\), with \(2l\) choices.
* Otherwise number the \(2j\) positions around the cycle starting at \(v=0\). At each odd position \(2a+1\) other than the two neighbors, each intervening arc has cut edges of like color at its ends. The paths close separately with \(2a\) and \(2(j-1-a)\) vertices. At the \(j-1\) nonzero even positions each arc has opposite colors at its ends. The splices join the arcs to give length \(j-1\). Open paths of a single vertex are allowed.

In particular \(j=1\) contributes only through other cycles for \(n>1\). At total size one the common edge is compulsory.

## 2. A polynomial representation of the weighted recurrence

Over \(\mathbb Q[u]\) set \(t=(x,y,z)\), \(\rho=(1,1,-2)\), \(R_j=\sum_i\rho_i t_i^j\) and \(R_p=\prod_{j\in p}R_j\). Thus \(R_0=0\). For \(i<l\) define the linear operator
\[
 Q_{il}f=\frac{f-f|_{t_i=t_l}}{t_i-t_l}.
\]
This is polynomial division in \(t_i\) with remainder discarded. Write \(\partial_i=\partial/\partial t_i\) and put
\[
 T_u f=
 \sum_i\left(\frac{2}{\rho_i}t_i\partial_i^2 f+(\rho_i+u)\partial_i f\right)
 +2\sum_{i<l}Q_{il}\!\left(\rho_l t_i\partial_i f-\rho_i t_l\partial_l f\right).
\qquad\text{(3)}
\]
It lowers auxiliary degree by one and preserves integer coefficients. The numerator operator inside \(Q_{il}\) is a derivation and on \(R_j\) gives \(j\rho_i\rho_l(t_i^j-t_l^j)\). Its diagonal restriction therefore vanishes on products of the \(R_j\). On those products the quotient term obeys the first-order product rule. The choice of remainder in (3) is needed when computing on arbitrary monomials.

For \(j\ge1\),
\[
 T_u R_j=j(j-1+u)R_{j-1}
           +j\sum_{a=0}^{j-1}R_a R_{j-1-a}.\qquad\text{(4)}
\]
Indeed the \(u\) contribution is \(u j R_{j-1}\), which vanishes at \(j=1\) as required. In the split sum the two orders of each cross term give
\(2j\rho_i\rho_l(t_i^j-t_l^j)/(t_i-t_l)\).
For each \(i\), the diagonal contribution together with the shortening at \(u=0\) has coefficient \(j^2\rho_i^2+j(j-1)\rho_i=2j(j-1)+j\rho_i^2\) on \(t_i^{j-1}\), since \(\rho_i^2+\rho_i=2\). This accounts for (3). Endpoints in the sum vanish by \(R_0=0\).

When two distinct occurrences of sizes \(j,l\) are differentiated, the extra term per unordered pair is
\[
 \sum_i\frac4{\rho_i}t_i(\partial_i R_j)(\partial_i R_l)=4jl R_{j+l-1}.\qquad\text{(5)}
\]
Equations (4) and (5), multiplied by untouched factors, exhaust the product rule. They give precisely the right side of (2) with \(R\) products substituted for \(D_u\), summed over distinguished occurrences **with weight \(j\)**. Each unordered pair receives \(2jl\) in each direction, also for two parts of equal size.

Define linear functionals on homogeneous polynomials of auxiliary degree \(m\) by
\[
 \lambda_1 f=-u[z]f,\qquad \lambda_m f=\lambda_{m-1}(T_u f)\quad(m\ge2).
\]
Then for every \(p\vdash n\)
\[
 \lambda_n R_p=2 n! D_u(p),\qquad
 C_u(p)=\frac{\lambda_n R_p}{(n-1)!\,2^\ell z_p}.\qquad\text{(6)}
\]
The first identity starts at \(2u\). Inductively every smaller product supplies \(2(n-1)!\) times the corresponding \(D_u\), including zero on products with a zero part. The weighted distinguished choices contribute \(\sum_{j\in p} j D_u(p)=nD_u(p)\). Apply (1) for the second identity. Linear independence of the products is unnecessary.

## 3. Summing types without listing them

For now let \(P_j\) be any monomial of coefficient one in commuting marks. In formal series graded by auxiliary degree define
\[
 K=\exp\left(\sum_{j\ge1}\frac{P_j R_j}{2j}\right),\qquad
 [K]_n=\sum_{p\vdash n}\frac{R_p\prod_{j\in p}P_j}{2^\ell z_p}.
\]
The expansion takes the \(m_j\)-th term of the exponential for \(j\), a finite operation at fixed degree. Apply (6) coefficientwise to obtain
\[
 A_n(u,P):=\sum_G u^{c(I,G)}\prod_{j\in p(B,G)}P_j
        =\frac{\lambda_n[K]_n}{(n-1)!}.\qquad\text{(7)}
\]
There are just three univariate factors. For \(v\in\{1,-2\}\) set
\[
 F_m^{(v)}=2^m m![s^m]\exp\left(v\sum_{j\ge1}\frac{P_j s^j}{2j}\right).
\]
Formal differentiation gives \(F_0^{(v)}=1\) and
\[
 F_m^{(v)}=v\sum_{j=1}^m 2^{j-1}\frac{(m-1)!}{(m-j)!}\,P_j F_{m-j}^{(v)}.\qquad\text{(8)}
\]
All scalars are integers. Write \(W_m(e)=\lambda_m(t^e)\) for nonnegative triples of sum \(m\). Start with \(0,0,-u\) on \(x,y,z\). With \(\epsilon_i\) the coordinate vectors, (3) gives
\[
\begin{aligned}
 W_m(e)={}&\sum_{i:e_i>0}
 \left(\frac2{\rho_i}e_i(e_i-1)+(\rho_i+u)e_i\right)
 W_{m-1}(e-\epsilon_i)\\
 &+2\sum_{i<l}(\rho_l e_i-\rho_i e_l)
 \sum_{r=0}^{e_i-1}W_{m-1}(e-(r+1)\epsilon_i+r\epsilon_l).
\end{aligned}\qquad\text{(9)}
\]
Indeed the quotient of \(t_i^{e_i}-t_l^{e_i}\) gives the displayed geometric sum. The inner sum \(S_{il}(e)\) is zero at \(e_i=0\), and otherwise equals \(W_{m-1}(e-\epsilon_i)+S_{il}(e-\epsilon_i+\epsilon_l)\). Increasing lexicographic order computes the latter first. The \(W_m\) are integer polynomials of degree at most \(m\) in \(u\).

Substitute the product of the series into (7) to obtain
\[
 \boxed{A_n(u,P)=
  \frac{\sum_{a+b+c=n}\binom n{a,b,c} W_n(a,b,c)
       F_a^{(1)}F_b^{(1)}F_c^{(-2)}}
       {2^n n!(n-1)!}.}\qquad\text{(10)}
\]
The division is exact coefficient by coefficient because (7) counts matchings. The signed terms can cancel before division. For any fixed modulus \(q\ge1\), take \(P_j=p_{j\bmod q}\) with \(q\) separate variables. Then the exponent vector is the complete histogram of half-length residues, jointly with the chromosome count in \(u\).

## 4. From residues to the minimum number of moves

Set \(q=k-1\). Call a nonempty set of cycle occurrences good if the sum of its half-lengths is \(1\bmod q\). Let \(s\) be the maximum number of pairwise disjoint good sets. No coverage condition is imposed. For \(q=1\) every singleton is good, so \(s\) is the total number of cycles. The published duality specializes to the following formula for the distance.
\[
 d_k=\left\lceil\frac{n-s}{q}\right\rceil.\qquad\text{(11)}
\]

**Lower bound.** Consider a step cutting \(r\le k\) gray edges. All old cycles meeting a cut form the affected region. Outside it nothing changes. Inside it, cutting leaves paths, so each resulting cycle uses a reinserted edge and there are at most \(r\) such cycles. Take an optimal packing after the move. If at most \(q\) sets meet the region, deleting those sets gives a packing before the move with loss at most \(q\). Otherwise exactly \(k=q+1\) sets meet the region and exhaust its new cycles, one per set. Pool these sets, retaining their outside occurrences and replacing all inside cycles by the old affected cycles. The sum is unchanged since the black edges inside are the same. It is \(k\equiv1\bmod q\), giving one good set before the move, again with loss \(q\). Thus \(s\) increases by at most \(q\). At the target \(s=n\), proving the bound.

**Construction.** Any collection of cycles of total size \(M\ge1\) can be completely sorted using at most \(\lceil(M-1)/q\rceil\) moves supported on those vertices. Size one is already sorted. For \(2\le M\le k\), rematch all edges to black in one move. For \(M>k\), take cycles in order until the next would exceed the budget of \(k\) edges, resolving all cycles taken in full. If \(r>0\) slots remain, take \(r\) consecutive gray edges in the next cycle, rematching across the \(r-1\) intervening black edges and joining the remaining two ends. For \(r=1\) this leaves that edge alone. This is one simultaneous rematching, producing at least \(q\) unit cycles including any already unit ones taken in full. Put aside exactly \(q\) such units. The rest has size \(M-q\), so induction gives the assertion. If the rematching changed nothing, simply omit the move.

Now sort the \(s\) good sets separately. A set of size \(1+tq\) costs at most \(t\). If the uncovered size is \(R\), it costs at most \(\lceil R/q\rceil\), also true for \(R=0\). Summing gives at most \((n-R-s)/q+\lceil R/q\rceil\), the right side of (11). The argument makes no assertion about connectivity with \(I\) during the sort. This completes the proof, including \(k>n\). In particular no distance exceeds \(n-1\) by the construction for \(M=n\).

### Packing algorithm

Only the residue vector matters. For \(q=1\) use \(s=b_0\). For \(q>1\) a residue-zero occurrence can be deleted from any good set without harm. A set containing a residue-one occurrence can be reduced to its singleton. Thus there is an optimum using all \(b_1\) ones singly, no zeros, and an optimal packing on counts \(b=(b_2,\ldots,b_{q-1})\). For distances we can specialize \(p_0=1\) before (8) when \(q>1\).

Any good set on these remaining residues contains an inclusion-minimal one of length at most \(q-1\). Order a minimal set arbitrarily. Its partial sums, including the empty sum, are distinct modulo \(q\). A repetition would allow deletion of a nonempty zero-sum block, which cannot be the whole set. There are only \(q\) residue classes. It suffices to generate all vectors \(g\) on these coordinates with \(1\le |g|_1\le q-1\) and \(\sum r g_r\equiv1\bmod q\). Redundant candidates are harmless. For each \(b\), compute
\[
 f(b)=\max\big(\{0\}\cup\{1+f(b-g):g\le b\text{ a candidate}\}\big).\qquad\text{(12)}
\]
Indeed any nonempty optimal packing can start with a shortened set, and any indicated choice with a packing of the remainder is feasible. The zero option allows unused parts. Increasing total count, or increasing encoded index in any positive positional basis without borrow, computes all dependencies first. For \(q=2\) there are no residual coordinates and \(f=0\). Now \(s=b_1+f(b)\).

Read the coefficient at \(u^h\) and each mark vector in (10), and add it to row \(h\) at the column (11). All \(h\) share the same computation. For instance, \(k=3\) uses just the number of odd cycles and \(k=4\) uses \(b_1+\lfloor b_2/2\rfloor\). Larger moduli use the same recurrence (12).

## 5. Implementation and bit complexity

Here and below the box bounds need only be upper bounds. For the distance problem one can handle \(k\ge n\) directly. All matchings other than the reference are at distance one, and the chromosome polynomial is
\[
 \sum_G u^{c(I,G)}=\prod_{i=0}^{n-1}(u+2i).\qquad\text{(13)}
\]
Indeed add the last gene as its own chromosome or insert it into any existing adjacency in either direction. Its two labeled extremities make the directions distinct. Deleting the gene inverts the choice. Start from the empty matching. Put one reference at \((h,d)=(1,0)\), subtract it from the coefficient of \(u\) for column one and omit column one at \(n=1\). In particular the total mass is \((2n-1)!!\). For the remaining distance algorithm \(1\le q<n\). The full residue histogram algorithm can use any fixed \(q\).

### Forming products by shifts

Use \(b_* = n+1\) as positional base, one digit per retained residue in increasing order, so that the array length is \(U=b_*^t\) for \(t\le q\) digits. A product of factors with total size \(m\le n\) has each mark exponent at most \(m\). Skip zero entries before shifting. Addition of the encoded exponents in such products gives no carries. Values are separate signed integers. The index is never used as the exponent in a large integer evaluation.

For periodic marks \(P_{j+q}=P_j\), write \(E(s)\) for the series in (8) before scaling. Its logarithmic derivative gives
\[
 (1-s^q)E'(s)=\frac v2\sum_{j=1}^q P_j s^{j-1} E(s).
\]
Consequently (8) shortens to
\[
 F_m^{(v)}=
 v\sum_{j=1}^{\min(q,m)}2^{j-1}\frac{(m-1)!}{(m-j)!}P_j F_{m-j}^{(v)}
 +\mathbf{1}_{m>q}\,2^q\frac{(m-1)!}{(m-q-1)!}F_{m-q}^{(v)}.\qquad\text{(14)}
\]
The last term is omitted unless \(m>q\). Its scalar is obtained by continuing the same sequence \(1,2(m-1),2^2(m-1)(m-2),\ldots\). No coefficient division is used.

Multiplying this whole recurrence by a fixed polynomial \(V\) computes \(V F_m^{(v)}\) with initial value \(V\), using only scaled shifts of mark indices and additions. Start an outer sequence at \(1\) with \(v=-2\). At its index \(c\) start a middle sequence at \(F_c^{(-2)}\) with \(v=1\). At its index \(b\) start an inner sequence at \(F_c^{(-2)}F_b^{(1)}\) with \(v=1\), running through \(a=n-b-c\). This computes exactly the products in (10) using \(O((n+1)^3)\) sequence entries in total. Only the last \(q\) entries plus a current sum are needed per sequence. One can restrict to \(a\le b\) if the scalar polynomials for \((a,b,c)\) and \((b,a,c)\) are added when \(a\ne b\). Symmetry of \(W_n\) is not assumed. The final multiplication by \(W_n\) pairs a polynomial in \(u\) with a polynomial in disjoint marks. Each pair of coefficients gives a single addition to an indexed cell. Ordinary dense multiplication of two mark polynomials would cost \(O(U^2)\) operations per product and would also suffice for the theorem.

### Magnitudes, signs and exactness

Use the sum of absolute coefficients as polynomial norm. It is submultiplicative by the triangle inequality.

1. In a row of (9) at size \(m\), the total norm of the local multipliers is at most \(2\sum e_i^2+m\), and each of three pair terms, counting repetitions, contributes at most \(4m^2\). Thus \(32m^2\) bounds the sum. With the initial norm at most one, \(\|W_m(e)\|\le32^{m-1}(m!)^2\). A prefix has norm at most \(m\) times the previous maximum. These estimates bound partial sums and products in the implementation, also when forming the \(u\)-shift separately.
2. By (8), \(\|F_m^{(v)}\|\le2^m m!\). In fact each of the \(m\) terms has norm at most \(2^m(m-1)!\) by induction. In (14) the extra term for \(m>q\) is bounded by \(2^m(m-1)!(m-q)\), exactly the allowance for the omitted terms. Multiply these bounds by \(\|V\|\) for a sequence with a seed \(V\). This controls all stages before cancellation, including the products of up to three factors.
3. For one triple the product of the three factor bounds times the multinomial is \(2^n n!\). The sum of absolute contributions to the numerator of (10) is at most
\[
 \binom{n+2}2\,32^{n-1}(n!)^2\,2^n n!.
\]
Combining two orders, shifting and accumulating signed integer coefficients are covered by the same bound or the separate factor bounds. Factorials, Pascal coefficients, the denominator, and the intermediate scalars in (14) all have \(O(n\log(n+1))\) bits. By (7) the final divisions have zero remainder and the results are nonnegative. Any partial sum in the distance aggregation is bounded by (13) at \(u=1\).

### Work and storage

Put \(N=n+1\). For \(q\le n\) the indices too have \(O(n\log N)\) bits. Computing (9) for all degrees takes \(O(N^4)\) integer operations using the three prefix tables, with \(O(N^3)\) integer cells in adjacent layers. Equation (14) takes \(O(qN^3 U)\) operations with \(O(qU)\) cells. Formula (10) uses \(O(N^3 U)\) operations after the products are available, including final division, with \(O(NU)\) cells. Binomial and factorial lists can be made in \(O(N^2)\) operations.

For \(q\ge2\) there are at most \(\binom{2q-3}{q-1}\le4^q\) possible short vectors before the residue test, by counting weak compositions of at most \(q-1\) into \(q-2\) coordinates. Generate them by nondecreasing lists of residues of length at most \(q-1\), in \(O(q4^q)\) operations. Table (12) has at most \(N^{q-2}\) entries. Its cost is \(O(q4^q N^{q-2})\), allowing coordinate tests. Vectors with \(\sum r b_r>n\) can be skipped, as every predecessor by subtraction still satisfies the bound when the starting vector does. Decoding, applying (11), and projecting need at most \(O((q+N)U)\) more operations. The \(q=1\) projection just reads the count.

For example, with indexed memory a common upper bound using \(U\le N^q\), schoolbook multiplication and long division is
\[
 O\!\left((N^4+qN^{q+3}+q4^q N^q)N^2\log^2 N\right)
\]
bit operations, plus reading the input. This includes address arithmetic and writing the table in binary or converting to decimal by repeated division. Even scanning the full \(N^{O(q+1)}\)-bit storage for each access preserves \(N^{O(q+1)}\) bit time on sequential tapes. Sparse representations can likewise use linear searches within that bound. The shortcut (13) takes polynomial bit time independent of \(k\) after comparison. If the separate full histogram is desired with \(q>n\), one can use \(O((n+q)\log N)\)-bit indices and the same box argument, still \(N^{O(q+1)}\). This proves the theorem. The algorithm needs no loop over integer partitions.

## 6. A second derivation from gene insertion

Here is an independent check on the matching interpretation and the normalization in (7). It also explains the type-by-type oracle in [verify.py](verify.py). Temporarily take the \(P_j\) as independent indeterminates. Let
\[
 \mathcal L_u=
 \sum_{a\ge1}
 \left(a\sum_{i=1}^a P_iP_{a+1-i}+(a^2+ua)P_{a+1}\right)\partial_{P_a}
 +2\sum_{a,b\ge1}abP_{a+b+1}\partial_{P_a}\partial_{P_b}.
\]
The combinatorial polynomials on the left of (7) satisfy \(A_1=uP_1\) and \(m A_{m+1}=\mathcal L_u A_m\), as in [Alexeev, Pologova and Alekseyev, Theorem 3.1](https://arxiv.org/abs/1503.05285). We detail the count.

Root the directed black circular order at gene 1. Insert a gene in one black junction, with fixed direction, then relabel in the new black order. For the gray matching either make the new gene a singleton chromosome or splice it into one gray junction in one of two directions. Deleting a designated nonroot gene in the output inverts the operation. It restores the black junction, and either removes a singleton or recovers the gray junction and the assignment of its endpoints to the deleted gene. Hence every output has \(m\) preimages with insertion choices.

* With a new singleton, the gray edge of that gene connects its extremities, increasing the chosen black cycle from \(a\) to \(a+1\) and adding one chromosome. There are \(a\) choices and a factor \(u\).
* With old black and gray junctions in different cycles there are \(ab\) choices of junctions for each ordered pair of cycle occurrences of sizes \(a,b\). Both assignments of gray stubs join the opened paths into a single cycle of size \(a+b+1\). The second derivative selects distinct occurrences in order, including equal sizes.
* In the same cycle of size \(a\), fix one of its \(a\) black edges. Going around from that cut, the \(a\) choices of gray edge leave paths of \(2(i-1)\) and \(2(a-i)\) edges for \(1\le i\le a\), each index once. Each path has one free stub of each color. One assignment closes each path through a new vertex, giving parts \(i,a+1-i\). The other joins the paths into one part \(a+1\). This includes paths with no edges.

The last two cases preserve the number of gray chromosomes. This proves the recurrence.

For \(S=\sum_{j\ge1}P_jR_j/(2j)\), the quotient terms of \(T_u\) on \(K=e^S\) satisfy the first-order chain rule by diagonal vanishing as in §2. Thus
\[
 \begin{aligned}
 \frac{T_u K}{K}
 &=T_u S+\sum_i(2/\rho_i)t_i(\partial_i S)^2\\
 &=\frac12\sum_{a\ge1}(a+u)P_{a+1}R_a
   +\frac12\sum_{a,b\ge1} P_{a+b+1}R_aR_b
   +\frac12\sum_{a,b\ge1} P_aP_bR_{a+b-1}
 =\frac{\mathcal L_u K}{K}.
 \end{aligned}
\]
Here (4) gives the first two sums and the square gives the third. The last equality follows by replacing each \(\partial_{P_a}\) applied to \(K\) by multiplication by \(R_a/(2a)\). All expressions are locally finite in auxiliary degree. Extracting degree \(m\) gives
\(\lambda_{m+1}[K]_{m+1}=\mathcal L_u\lambda_m[K]_m\),
since the mark derivatives commute with \(\lambda_m\). At degree one \(\lambda_1[K]_1=uP_1\). Dividing by \(m!\) now proves (7) by insertion as well. Only after differentiating do we specialize the marks.

## 7. Alternative aggregation and formal statement

A second polynomial-time implementation can dispense with exponentials. Order the unused black edges by a fixed rule. With \(m\) edges still unused, the cycle containing the first one has \(j\) black edges for some \(1\le j\le m\). It can be formed in
\[
 B_{mj}=\binom{m-1}{j-1} 2^{j-1}(j-1)!
\]
ways, by the single-cycle count from §1. This determines all gray edges on those vertices. Repeating on the complement decomposes every \(G\) in exactly one order. Hence
\[
 Z_0=1,\qquad Z_m=\sum_{j=1}^m B_{mj}P_j R_j Z_{m-j},
 \qquad Z_n=\sum_G R_{p(B,G)}\prod_{j\in p(B,G)}P_j=2^n n!\,[K]_n.\qquad\text{(15)}
\]
The last equality follows also from the type multiplicities in §1. By (6) and the weighted pair count,
\[
 \lambda_n Z_n = 2 n! L_n A_n(u,P)
 = 2^n n!(n-1)!\, A_n(u,P).\qquad\text{(16)}
\]
In (15) each multiplication by \(P_j R_j\) is three shifts, with coefficients \(1,1,-2\). Each layer has at most \(\binom{m+2}2 U\) entries for the mark box of §5. Thus \(O(N^4 U)\) integer operations suffice, including (16). The norm, even summing the absolute contributions of all expansion paths at size \(m\), is at most \((2m-1)!!\,4^m\) because each matching has at most \(m\) cycles. Combining with the §5 bound on \(W_n\) proves the same bit-length estimate. [audit.py](audit.py) uses (15) directly, with the exponent of \(z\) implicit.

### Backward evaluation

For the precise link to Lean, let \(\mu_j\) encode the mark increment for length \(j\), and \(A(r)\) be an acceptance weight on the accumulated index, for instance the indicator of distance \(d\) by (11). For a fixed \(h\) write \(w(e)=[u^h]W_n(e)\). With \(m\) unused edges, mark index \(r\) and current exponents \(e\), define
\[
 \begin{aligned}
 V(0,r,e)&=A(r)w(e),\\
 V(m,r,e)&=\sum_{j=1}^m B_{mj}
        \sum_{i=1}^3 \rho_i V(m-j,r+\mu_j,e+j\epsilon_i).
 \end{aligned}\qquad\text{(17)}
\]
This pushes the shifts of (15) onto the terminal function. Expanding one chosen cycle at a time gives precisely its three terms. Equivalently, induction on \(m\) identifies (17) with summing the terminal functional over products of all remaining cycle factors, with the terminal mark weight. Starting at \((n,0,0)\), by (16) the result for an indicator is \(2^n n!(n-1)!\) times the accepted count. Memoization needs only states with \(\sum e_i=n-m\), \(r<U\). All chromosome coordinates can be propagated together. All distance columns can also be propagated as vectors, or one can use (15) and project once. Even the extra factor \(N^2\) from explicit \((h,d)\) indices preserves the theorem. For indicators the same absolute expansion bound applies to every reachable subproblem, using the remaining \(m\) and the final bound on \(W_n\).

### Formal scope

The [Lean extension](lean/Chromosomes.lean) uses coefficient indices \(h\in\mathbb Z\), with illegal chromosome counts zero. Multiplication by \(u\) becomes a call at \(h-1\). The operator at \(u=0\) is supplied by [the base kernel](base/lean/Kernel.lean). The new derivation is its `flow 0`, the sum of the three partial derivatives. The theorem `count_by_chromosomes` proves (6)'s first identity coefficientwise using the table (9), given the initial condition and weighted contraction (2). For lists containing zero both hypotheses hold by zero extension. In a weighted contraction any term deleting a zero occurrence carries that occurrence's zero weight, and terms leaving it vanish.

[Aggregate.lean](lean/Aggregate.lean) proves the equality of (17) to the list-based sum over cycle choices for arbitrary integer terminal tables, increments in \(\mathbb N\) and integer acceptance weights. Its theorem `joint_count` combines this with the preceding result, assuming the weighted double count of §1 for the specified acceptance function. This hypothesis is immediate from choosing \(J\) first, because acceptance depends only on the summed marks and is unchanged by relabeling. No generating-series or distance hypothesis enters the formal compression. The matching arguments, distance theorem, optimal packing algorithm, bit bounds and executable implementations are justified on paper. See [the Lean notes](lean/README.md).

## 8. Checks and scope of the computation

There are useful structural checks in addition to (13). Distance zero occurs once at \(h=1\). A nontrivial move changes the number of chromosomes by at most \(q\), as both before and after it there are between one and \(k\) chromosomes meeting the rematched edges. Thus \(h\le 1+qd\). The only matching with \(h=n\) is \(I\), because all \(n\) components of \(I\cup G\) must then be units. It has breakpoint type \((n)\) and achieves the global upper bound \(\lceil(n-1)/q\rceil\) by the chromosome lower bound and the construction in §4.

[verify.py](verify.py) performs the following finite checks.

1. Enumerate all matchings recursively by pairing the first remaining vertex. Alternating walks give the chromosome count and exact breakpoint partition, checked against insertion through \(n=7\). For every \(2\le k\le n+1\), run a breadth-first search from the reference through **all** matchings. Two distinct matchings are one move apart precisely when they have at least \(\max(0,n-k)\) common edges. Necessity follows from the untouched edges. For sufficiency, preserve this many common edges and rematch the rest. Bucket the matchings by subsets of exactly this many edges. Each bucket is a clique and can be discarded when first expanded, since the first dequeued member has smallest distance in it. The search checks both individual distances and joint rows.
2. Perform the §6 insertion recurrence on full partitions and chromosome counts through \(n=20\). For each \(k=2,\ldots,n+1\), compute a second packing score on the *actual lengths*. Either discard the first occurrence or group it with any submultiset of the others giving a good set. This exhausts the possibilities and uses no bound on group size. Compare the entire table. Compare the full residue inventory as well for every tested \(k\) through \(n=12\) and at \(n=20\), and for \(2\le k\le6\) at the intervening sizes.
3. Check the one-chromosome projections for \(k=3,4\) against the [supplied tables](base/base/certificates) at sizes \(1,2,3,4,7,8,10,12,16,20,24,30,40,48,64\). Recompute the [stored joint rows](certificates/rows.tsv) with (10).

The separate [audit.py](audit.py) implements (9) by direct geometric sums and (15) by sparse polynomial addition. It checks (16) by multiplying each stored entry by the denominator and comparing exact integers. For its projection it discards a chosen residue or enumerates every submultiset to go with it, with no short-group bound. It omits residue zero only for \(q>1\), as justified in §4. This verification shares the mathematical operator and distance theorem with the main algorithm. Its code uses neither the generator nor the periodic product recurrence.

The size limits on these tests are solely for verification. The proof in §§1–5 applies to arbitrary size.

## 9. Pitfalls and status

The full cycle recurrence is a useful oracle. Its partition-indexed state space does not give the required polynomial bound. Requiring \(G\cup J\) to be connected would retain only the one-chromosome endpoint. Allowing its two-edge component with a factor \(u\) solves this, except when the same edge would isolate a black component at weight above one. Giving an unweighted value to the initial functional would lose one factor \(u\) even at \(n=1\). Weighting both directions of traversal in the root sum by using \(2j\) would double every contraction. For example (4) forces \(T_u R_2=2(1+u)R_1\). Equations (2)–(6) use the corrected weights throughout. No conjectural identity or empirical extrapolation is used.

