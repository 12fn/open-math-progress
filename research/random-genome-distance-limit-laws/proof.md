# A limit law for signed circular genome distances

## Theorem

On \(2n\) distinct gene extremities let \(I\) pair the extremities of each gene. Every adjacency matching \(A\) represents signed circular chromosomes, read by following the edges of \(I\) and \(A\) alternately. A common edge counts twice in a union, giving a cycle of length two. Let \(c(C,A)\) count the cycles of a pair of matchings and let \(p(C,A)\) be the multiset of their half-lengths. Fix reference adjacencies \(B\) with \(c(I,B)=1\).

Take \(A\) uniform among all perfect matchings or uniform given \(c(I,A)=h\) for **any fixed integer \(h\ge1\)**, with \(n\ge h\). A move replaces at most \(k\) edges by any matching on their endpoints. Let \(d_k\) be the minimum number of moves from \(A\) to \(B\), with unrestricted intermediate chromosome count. Fix an integer \(k\ge2\) and set
\[
 q=k-1,\qquad m=\frac{\log n}{2q},\qquad X_k=n-q d_k .
\]
All logarithms are natural. For \(q>1\) put \(R=\{2,\ldots,q-1\}\). Let \(\mathcal G\) be the coordinatewise minimal nonnegative integer vectors on \(R\) with \(\sum_{r\in R}r g_r\equiv 1\pmod q\). Define
\[
 D_q=\{y\in\mathbb R^R:y\ge0,\ g\cdot y\ge1\ (g\in\mathcal G)\},
 \qquad Y_q=\mathop{\rm argmin}_{y\in D_q}\mathbf1\cdot y .
\]
Empty coordinates give the singleton empty vector in both sets. With independent standard normals \(Z_r\), as \(n\to\infty\),
\[
 \boxed{\quad
 \begin{aligned}
 (X_2-m)/\sqrt m &\ \Rightarrow\ Z_0 && (q=1),\\
 (X_k-qm/2)/\sqrt m &\ \Rightarrow\
 L_q:= Z_1+\min_{y\in Y_q}\sum_{r\in R}y_r Z_r && (q>1).
 \end{aligned}\quad}\qquad\text{(1)}
\]
Here \(L_1=Z_0\). These limits are Gaussian **exactly for \(k=2,3,4\)**. All positive absolute moments and all nonnegative integer moments converge as well.

The appendix also obtains \(\|\nu_h-\nu\|_{\rm TV}\sim e^{-1/2}/(4n)\) for the full conditional and unrestricted breakpoint types. The main theorem needs only the simpler comparison in §2.

The [enumeration of Alexeev, Pologova and Alekseyev, §5](https://arxiv.org/pdf/1503.05285#page=13) motivates this question. We use the matching counts and distance argument of [the supplied proof, §§1 and 4](base/proof.md), restated below. The proof combines a comparison of the entire breakpoint type under conditioning, a residue count limit, and an analysis of the linear relaxation that works at every supply.

## 1. Two uniform counts

Write \(\Omega\) for the matchings and \(N=(2n-1)!!\) for their number, obtained by exposing one pair at a time. With \(C\) fixed and \(U\) uniform on \(\Omega\), let \(C_j\) denote the number of occurrences of \(j\) in \(p(C,U)\). For multiplicities \(a_j\) with \(\sum j a_j=n\), the number of matchings of this type is
\[
 \frac{n!}{\prod_j(j!)^{a_j}a_j!}
 \prod_j\left(2^{j-1}(j-1)!\right)^{a_j}.
\]
Indeed, partition the \(n\) labeled edges of \(C\) into blocks. In each block start with a specified edge in a specified direction. Order and orient the remaining edges as traversed on the alternating cycle. The jumps between edges including the return specify the other matching uniquely, also on a singleton. Thus with
\[
 w_j=\frac{1}{2j},\qquad
 a(n)=\frac{N}{2^n n!}=\binom{2n}{n}4^{-n},\qquad a(0)=1,
\]
the type law on these multiplicities is
\[
 \Pr(C_j=a_j\ \forall j)=a(n)^{-1}\prod_j\frac{w_j^{a_j}}{a_j!}.\qquad\text{(2)}
\]
This is the Ewens law with parameter \(1/2\) in cycle counts. The distribution of \(H=c(C,U)\) has generating function
\[
 \mathbb E u^H
 =\frac{[x^n]\exp(\sum_{j\ge1}u w_j x^j)}{a(n)}
 =\frac{[x^n](1-x)^{-u/2}}{a(n)}
 =\prod_{i=0}^{n-1}\frac{2i+u}{2i+1}.\qquad\text{(3)}
\]
In particular \(H\) has the law of a sum of independent Bernoulli variables with probabilities \(1/(2i+1)\). For each fixed integer \(d\ge1\),
\(\mathbb E H^d=O_d((1+\log n)^d)\), by expanding into falling factorials, whose expectations of order \(j\) are at most \((\sum_i 1/(2i+1))^j\).

Put \(p_h=\Pr(H=h)\). By Stirling's formula \(a(n)\sim 1/\sqrt{\pi n}\) and
\[
 p_1=\frac{1}{2n a(n)}\sim\frac{\sqrt\pi}{2\sqrt n},\qquad
 \frac{p_h}{p_1}=[u^{h-1}]\prod_{i=1}^{n-1}(1+u/(2i))
 \sim\frac{(\tfrac12\log n)^{h-1}}{(h-1)!}.\qquad\text{(4)}
\]
For the second equivalence, write \(d=h-1\) and \(S=\sum_{i=1}^{n-1}1/(2i)=\tfrac12\log n+O(1)\). In \(S^d\) the distinct-index terms give \(d!\) times that coefficient. For \(d\ge2\) the others contribute at most \(\binom d2 S^{d-2}\sum_i(2i)^{-2}\). For \(d=0,1\) there are no repeated indices.

## 2. Conditioning on chromosomes

Define a symmetric stochastic matrix \(P_h\) on \(\Omega\) by
\[
 P_h(C,A)=\frac{\mathbf1_{\{c(C,A)=h\}}}{N p_h}.
\]
It commutes with relabeling by the entire symmetric group on the extremities. Write \(\Pi\) for the matrix with entries \(1/N\). We claim the following comparison for any real function \(F\) of the breakpoint type, denoting conditional and uniform expectations by \(\mathbb E_h\) and \(\mathbb E_U\).
\[
 |\mathbb E_h F(p(B,A))-\mathbb E_U F(p(B,U))|
 \ \le\ \epsilon_{n,h}\,(\mathbb E_U F(p(B,U))^2)^{1/2},\qquad
 \epsilon_{n,h}=\sqrt{\frac{(p_1^{-1}-1)(p_h^{-1}-1)}{\binom n2}}.\qquad\text{(5)}
\]
Here \(n\ge2\). In particular total variation between type laws is at most \(\epsilon_{n,h}/2=O_h(n^{-1/2}(\log n)^{-(h-1)/2})\), by testing the sign of the probability difference and using (4).

First, for any \(J\) with \(c(B,J)=1\), a relabeling preserving \(B\) sends \(I\) to \(J\), by identifying their single alternating cycles with colors preserved. The law of \(p(B,A)\) with \(A\) drawn from \(P_h(J,\cdot)\) is therefore independent of \(J\) on this set. Averaging \(J\) with \(P_1(B,\cdot)\) realizes the conditional **type** by row \(B\) of \(P_1P_h\). The distinction matters because the original conditional matching has total variation \(1-p_h\) from uniform, by restriction to an event of probability \(p_h\).

### An elementary multiplicity bound

Every relabeling-invariant real subspace \(W\) of functions on \(\Omega\) containing a nonconstant function has dimension at least \(\binom n2\).

To prove this, take such an \(f\). Some transposition \(t=(u\,v)\) and matching \(M\) satisfy \(f(M)\ne f(tM)\), since transpositions generate a transitive action. Write \(u',v'\) for the mates of \(u,v\) in \(M\). The four vertices are distinct since swapping the ends of one edge fixes \(M\). Set \(t_1=t,\ t_2=(u'\,v')\), and take \(t_3,\ldots,t_n\) to be the swaps of the two ends of the remaining \(n-2\) edges of \(M\). Write \(M'=tM\). Both \(t_1\) and \(t_2\) exchange \(M,M'\), since \(t_1t_2 M=M\), while each other \(t_i\) fixes both.

For **every** two-element subset \(p\subseteq\{1,\ldots,n\}\) there are matchings \(M_p,M'_p\) exchanged by the swaps with indices in \(p\) and fixed by the others, with some \(f_p\in W\) taking different values on them. Indeed, relabel the \(n\) disjoint vertex pairs underlying the swaps, carrying the first two to the desired positions. Apply that relabeling to \(M,M'\) and transport \(f\) by composing it with the inverse relabeling.

Let \(T_i g(A)=g(t_i A)\) and \(\Delta_p g=g(M_p)-g(M'_p)\). Then
\[
 \Delta_p((1-T_i)g)=
 \begin{cases}2\Delta_p g & i\in p,\\0&i\notin p.\end{cases}
\]
For \(p=\{i,j\}\) take \(v_p=(1-T_i)(1-T_j)f_p\in W\). Then \(\Delta_p v_p\ne0\) while \(\Delta_s v_p=0\) for every other two-element set \(s\), since it omits at least one index of \(p\). Applying these functionals to any dependence proves independence. This proves the bound without using any partition dimensions.

### From dimension to comparison

The squared Frobenius norm \(\|P_h\|_F^2=1/p_h\) follows by counting entries, hence \(\|P_h-\Pi\|_F^2=1/p_h-1\). The symmetric operator \(P_1-\Pi\) kills constants. If nonzero, an eigenvalue of maximum absolute value has a relabeling-invariant eigenspace orthogonal to constants. Its multiplicity is at least \(\binom n2\), so summing squared eigenvalues gives
\[
 \|P_1-\Pi\|_{\rm op}^2\le (p_1^{-1}-1)/\binom n2 .
\]
This also holds for the zero operator. As \(P_i\Pi=\Pi P_i=\Pi\),
\[
 \|P_1P_h-\Pi\|_F
 \le \|P_1-\Pi\|_{\rm op}\|P_h-\Pi\|_F\le\epsilon_{n,h}
\]
by applying the operator bound to each column. All rows have equal Euclidean norm by transitivity and simultaneous relabeling of the two indices. The norm of row \(B\) is at most \(\epsilon_{n,h}/\sqrt N\). Cauchy–Schwarz against \(A\mapsto F(p(B,A))\) proves (5).

## 3. The vector of residue counts

Let \(b_r\) count parts of \(p(B,A)\) congruent to \(r\bmod q\) for \(0\le r<q\). We prove under both sampling rules, including \(q=1\), that
\[
 W_n=\big((b_r-m)/\sqrt m\big)_{0\le r<q}
 \ \Rightarrow\ (Z_r)_{0\le r<q},\qquad
 \mathbb E\|W_n\|^d=O_{q,h,d}(1)\quad(d\ge1\text{ fixed}).\qquad\text{(6)}
\]
The bound is for \(n\to\infty\), with the dependence on \(h\) omitted under unrestricted sampling.

### Truncation under the uniform law

Use (2) with \(C=B\). Write \(x^{\underline d}=x(x-1)\cdots(x-d+1)\) and \(x^{\underline0}=1\). Given any ordered list of lengths \(j_1,\ldots,j_d\) with multiplicities \(\ell_j\) and sum \(s\), the expected number of ordered selections of distinct cycles of those lengths is
\[
 \mathbb E_U\prod_j C_j^{\underline{\ell_j}}
 =\frac{a(n-s)}{a(n)}\prod_{i=1}^d w_{j_i},\qquad\text{(7)}
\]
where \(a(l)=0\) for \(l<0\). Cancel the falling factorials against the denominators in (2) and sum over the residual multiplicities of weight \(n-s\).

Set \(t=(\log n)^{1/3}\), \(J=\lfloor n e^{-t}\rfloor\). Let \(S_r\) count parts of residue \(r\) of size at most \(J\) and put
\[
 \lambda_r=\sum_{\substack{1\le j\le J\\ j\equiv r\bmod q}}w_j
 =\frac{\log J}{2q}+O_q(1)=m+O_q(1+t).
\]
For the estimate, in each complete block \(lq+1,\ldots,lq+q\), \(l\ge1\), each term differs from \(1/(2lq)\) by \(O_q(l^{-2})\). The first and last blocks contribute bounded errors.

For fixed \(d\) and \(s\le dJ\), uniformly for large \(n\),
\[
 \frac{a(n-s)}{a(n)}
 =\prod_{i=n-s+1}^n\left(1+\frac1{2i-1}\right)
 =1+O_d(e^{-t}).
\]
Indeed \(dJ\le n/2\) eventually and the log of the product lies between zero and \(O(s/n)\). Sum (7) over all ordered lengths for \(d_r\) slots of residue \(r\) up to \(J\), with \(\sum d_r=d\). This gives
\[
 \mathbb E_U\prod_r S_r^{\underline{d_r}}
 =(1+O_d(e^{-t}))\prod_r\lambda_r^{d_r}.\qquad\text{(8)}
\]
The product on the right is the joint factorial moment of independent Poisson variables \(V_r\) with means \(\lambda_r\), by cancellation of factorials in the Poisson mass functions. After centering each coordinate by \(m\) and dividing by \(\sqrt m\), every fixed mixed ordinary moment differs between \(S\) and \(V\) by \(o(1)\). Indeed, for degree \(d\), the binomial expansion followed by the power-to-falling-factorial expansion uses only orders up to \(d\). An order \(j\) error before scaling is bounded by \(O_{q,d}(e^{-t}(1+\log n)^d)\), since the coefficient has degree at most \(d-j\) in \(m\). This vanishes even before scaling.

For \(V_r\) the log moment generating function after this normalization is
\[
 \frac{\lambda_r-m}{\sqrt m}z+\frac{\lambda_r}{m}\frac{z^2}2
 +\sum_{l\ge3}\frac{\lambda_r}{m^{l/2}}\frac{z^l}{l!}.
\]
It converges coefficientwise to \(z^2/2\) as \(t=o(\sqrt m)\). Exponentiating preserves coefficientwise convergence because the series have zero constant term before exponentiation. Independence now gives all mixed moments of the standard Gaussian vector in the limit, hence the same holds for normalized \(S\). For any fixed linear combination, its moments thus converge to those of a Gaussian, determined by its moments since its moment generating function is finite near zero. The method of moments and Cramér–Wold yield the joint weak limit for normalized \(S\).

### The omitted cycles and transfer

Write \(T=\sum_{j>J}C_j\), \(D=\sum_{J<j\le n}w_j=O(1+t)\). We show \(\mathbb E_U T^d=O_d((1+t)^d)\) for every positive integer \(d\). In the sum (7) for \(\mathbb E_U T^{\underline d}\), the terms with \(s\le n/2\) are \(O(D^d)\) in total, since
\[
 a(n-s)/a(n)\le C\sqrt{n/(n-s+1)}\quad(0\le s\le n)
\]
by Stirling's formula with the case \(s=n\) included. If \(n/2<s\le n\), some slot has \(j_i>n/(2d)\), hence \(w_{j_i}\le d/n\). Choose this slot in at most \(d\) ways and fix the others with sum \(u\). The sum over its allowed lengths of the weight times the ratio is bounded by
\[
 \frac{Cd}{n}\sum_{j=1}^{n-u}\sqrt{\frac{n}{n-u-j+1}}=O_d(1)
\]
by comparison with the integral of \(x^{-1/2}\), with an empty sum when \(u\ge n\). Summing over the other slots gives \(O_d(D^{d-1})\). Expanding ordinary powers in falling factorials proves the bound. Thus \(T/\sqrt m\to0\) in every fixed positive integer moment. Since \(0\le b_r-S_r\le T\), the norm of the normalized difference is at most \(\sqrt q\,T/\sqrt m\). Thus Slutsky's theorem and the even moment bounds for normalized \(S\) give (6) for uniform sampling.

For fixed \(h\), (5) transfers weak convergence, since total variation cannot increase under taking a statistic. Applied to \(F=\|W_n\|^d\), it transfers the moment bounds too, using the uniform bound of order \(2d\) (or any larger even integer). This proves (6). The identity \(\sum r b_r\equiv n\bmod q\) is respected in (7) by filling the residual size exactly. It imposes no limiting real linear constraint. In normalized coordinates the congruence alone permits a translated grid of mesh \(q/\sqrt m\).

## 4. Distance and integer packing

Call a nonempty group of occurrences of parts of \(p(B,A)\) good if its sum is \(1\bmod q\). Let \(s\) be the maximum number of disjoint good groups, with uncovered occurrences allowed. The [multi-break duality](https://www.sciencedirect.com/science/article/pii/S0304397508000352) in the present conventions is
\[
 d_k=\left\lceil\frac{n-s}{q}\right\rceil,\qquad
 0\le s-X_k\le q-1.\qquad\text{(9)}
\]
We supply the [base argument](base/proof.md) for clarity about moves and rounding.

In a move cutting \(r\le k\) edges of \(A\), take the affected region to be the union of all old alternating cycles touched. Cutting leaves paths, so every new cycle inside uses a newly inserted edge. There are at most \(r\) such cycles. Consider an optimal packing after the move. If at most \(q\) groups meet the region, discarding these gives a packing before the move with loss at most \(q\). Otherwise \(q+1=k\) groups meet the region, using exactly one new cycle each and all the cycles inside. Pool these groups and replace their inside cycles by all old cycles in the region. This preserves their combined sum because the \(B\)-edges inside are unchanged. The new group has sum congruent to \(k\equiv1\bmod q\) and replaces \(k\) groups with one. Thus \(s\) increases by at most \(q\) per move and equals \(n\) at the target.

Conversely, any collection of cycles of total half-length \(M\ge1\) can be sorted within its vertices in at most \(\lceil(M-1)/q\rceil\) moves. A unit is already sorted, and for \(2\le M\le k\) one move suffices. For \(M>k\), take the longest initial sequence of whole cycles fitting a budget of \(k\) adjacency edges, rematching them to \(B\). If \(r>0\) slots remain, the next cycle has more than \(r\) adjacency edges. Take \(r\) consecutive ones in it. Match across the \(r-1\) intervening reference edges and join the two remaining ends. For \(r=1\) this just keeps that edge. In one simultaneous move this gives at least \(q\) unit cycles, counting any units included from the start. Set aside exactly \(q\) units. The remaining size is \(M-q\ge1\), and induction proves the claim, omitting any no-change move. Sorting the \(s\) good groups separately costs at most \((n-R_0-s)/q\) moves if the uncovered size is \(R_0\). The remainder costs at most \(\lceil R_0/q\rceil\), including \(R_0=0\). This proves (9).

For \(q=1\), \(s=b_0\), proving (1) in that case by (6). Suppose \(q>1\). Zero residues can be dropped, and groups containing a one can be reduced to a singleton one. All other ones can then be used singly too. From each remaining group one may select a minimal good submultiset. In any ordering of such a minimal group the partial sums, including the empty sum, are distinct modulo \(q\). A repeat permits deletion of a nonempty zero-sum block, which cannot be the entire group. Thus each \(g\in\mathcal G\) has length between 2 and \(q-1\) and \(\mathcal G\) is finite. With \(b=(b_r)_{r\in R}\),
\[
 s=b_1+f(b),\qquad
 f(b)=\max\left\{\sum_{g\in\mathcal G}x_g:
     x_g\in\mathbb Z_{\ge0},\quad\sum_g x_g g\le b\right\}.\qquad\text{(10)}
\]
Conversely, any such packing can use distinct occurrences since these are precisely the supply constraints.

## 5. A single dual face works for all supplies

For \(q>1\) let \(\bar r=1-r\bmod q\), an involution preserving \(R\). Each pair \((r,\bar r)\) on \(R\) is minimal good, including repeats. Thus every \(y\in D_q\) satisfies \(y_r+y_{\bar r}\ge1\). Summing gives \(2\sum_r y_r\ge q-2\). The constant vector \(y^0_r=1/2\) is feasible since every group has length at least two. Equality holds in the sum exactly when every pair constraint is tight. Therefore
\[
 Y_q=\{y\in D_q:y_r+y_{\bar r}=1\ (r\in R)\}\subseteq [0,1]^R,
 \qquad \mathbf1\cdot y=(q-2)/2\quad(y\in Y_q).\qquad\text{(11)}
\]
This is a nonempty compact polytope.

**Claim.** Every \(z\in D_q\) dominates some \(y\in Y_q\) coordinatewise. Moreover, extending \(y\) by \(y_0=0,y_1=1\), membership in \(Y_q\) is equivalent to nonnegativity, the pair equalities in (11), and
\[
 y_{a+b}\le y_a+y_b\qquad(a,b\in\mathbb Z/q\mathbb Z).\qquad\text{(12)}
\]

For the first assertion choose a minimizer of \(\sum y_r\) on the nonempty compact set \(D_q\cap[0,z]\). It is coordinatewise minimal in \(D_q\), since any further decrease with no increases would remain in the box and strictly lower the sum. Any element of \(Y_q\) is also coordinatewise minimal there. We show that any such minimal \(y\) has the required properties.

Feasibility means that every list of residues with sum 1 modulo \(q\) has cost at least 1 in the extension. This holds immediately for lists containing 1, and otherwise follows by dropping zeros and extracting a minimal group. Conversely those lists include all minimal groups. Minimality forces (12). For sum 0 or 1 this follows from nonnegativity or list feasibility. If \(c=a+b\) belongs to \(R\) and \(y_c>y_a+y_b\), neither \(a\) nor \(b\) equals \(c\). Lower \(y_c\) to \(y_a+y_b\). Each list at the lowered prices has exactly the original cost of the list replacing every \(c\) by \(a,b\). Its residue sum is unchanged, preserving feasibility, a contradiction.

If a pair has cost \(K=y_r+y_{\bar r}>1\), choose its order so \(y_r>0\). Every good list containing \(r\) costs at least \(K\), since after removing one \(r\) the remaining sum is \(\bar r\), and its cost is at least \(y_{\bar r}\) by iterated (12). Divide just \(y_r\) by \(K\). Lists containing \(r\) retain at least \(1/K\) of their old cost, even if \(r\) occurs many times, and other costs are unchanged. Thus feasibility persists, contradicting minimality. All pairs are tight, proving the domination claim by (11). Finally, nonnegative prices satisfying (12) with the specified extension are feasible by summing along any list, so with the pair equalities they lie in \(Y_q\). This proves the characterization.

Let \(F(b)\) be the optimum in (10) with nonnegative real variables and allow any real supply \(b\ge0\) here. Its feasible region is nonempty and compact, since \(\sum_g x_g\le\sum_r b_r/2\). Finite-dimensional linear programming duality and the claim imply, for every \(b\ge0\),
\[
 F(b)=\min_{y\in D_q}b\cdot y=\min_{y\in Y_q}b\cdot y.\qquad\text{(13)}
\]
Indeed for any dual feasible \(z\), the claim gives \(y\in Y_q\) with \(b\cdot y\le b\cdot z\), and \(Y_q\subseteq D_q\). For \(q=2\) both sides are zero by convention.

For integer supply, \(0\le F(b)-f(b)\le q-2\). To see this, take a real optimum with fewest positive entries. Its positive columns \(g\) are linearly independent. Otherwise a dependence supported there permits perturbations of both signs preserving the used supply. The objective must be constant in this direction by optimality. Moving until the first positive variable vanishes then contradicts the choice of optimum. Thus there are at most \(|R|=q-2\) positive entries. Rounding them down preserves feasibility because all columns are nonnegative and loses at most \(q-2\). Combining with (9) gives the uniform estimate
\[
 0\le b_1+\min_{y\in Y_q}b\cdot y-X_k\le 2q-3.\qquad\text{(14)}
\]
No restriction to supplies near the equal-supply ray is needed.

## 6. Taking the limit and locating the cutoff

By (11), substituting \(b_r=m+\sqrt m\,W_{n,r}\) in (14) gives
\[
 \frac{X_k-qm/2}{\sqrt m}
 = W_{n,1}+\min_{y\in Y_q}\sum_{r\in R}y_r W_{n,r}+\delta_n,
 \qquad -\frac{2q-3}{\sqrt m}\le\delta_n\le0 .\qquad\text{(15)}
\]
The function of \(W_n\) here is 1-Lipschitz in the sum norm, since all coefficient vectors belong to the unit cube and the difference of two minima is bounded in absolute value by the largest absolute difference at a common price. It vanishes at zero. Equation (6), continuous mapping and Slutsky's theorem give (1). For all \(q\), (6) and the linear growth bound give bounded moments of arbitrarily high order of the normalized statistic. Uniform integrability (bound the tail of a power by a higher power divided by a growing threshold) gives the stated moment convergence.

For \(q=2\) there is no residual coordinate and the limit is \(Z_1\). For \(q=3\), \(2=\bar 2\), forcing \(y_2=1/2\). The limit is \(Z_1+Z_2/2\), of variance \(5/4\). Together with \(q=1\) these are the three Gaussian cases.

For \(q\ge4\), the indices \(2\) and \(\bar 2=q-1\) are distinct. Besides \(y^0\), the vector
\[
 y^+=y^0+\tfrac16(e_2-e_{q-1})
\]
is in \(Y_q\). All pairs stay tight, and every longer group costs at least \(3\cdot(1/3)=1\). The limiting variable \(L_q\) is bounded above by both centered Gaussian linear forms
\(G_0=Z_1+y^0\cdot Z_R\) and \(G_+=Z_1+y^+\cdot Z_R\). By independence their variances are
\[
 v_0=1+(q-2)/4,\qquad v_+=v_0+1/18 .
\]
If \(L_q\) were Gaussian with mean \(\mu\) and variance \(v\), then for every \(t>0\), using \(L_q\le G_0\) with a positive exponent and \(L_q\le G_+\) with a negative exponent gives
\[
 \mu t+vt^2/2\le v_0t^2/2,\qquad
 -\mu t+vt^2/2\ge v_+t^2/2 .
\]
These follow by taking logarithms of the corresponding exponential expectations. Dividing by \(t^2/2\) and letting \(t\to\infty\) forces \(v\le v_0<v_+\le v\), impossible. This proves the cutoff for every fixed \(k\).

For example, at \(q=4\) the only minimal groups are \((2,3)\) and \((3,3,3)\). Any mixed group contains the pair, twos alone cannot give 1, and three threes already give 1. Thus \(y_2=1-y_3\) with \(1/3\le y_3\le1\), giving
\[
 L_4=Z_1+\min\{Z_3,(2Z_2+Z_3)/3\}.
\]
The switch between prices also affects the mean. In every case \(q\ge4\), \(L_q\le\min(G_0,G_+)\), so \(\mathbb E L_q\le-\mathbb E|G_0-G_+|/2<0\). By moment convergence this yields a strictly negative correction of order \(\sqrt m\) to \(\mathbb E X_k\) relative to \(qm/2\). All the limits have positive variance, at least 1, by the independent standard normal summand.

## Verification and scope

The [Lean files](lean/README.md) verify the linear independence argument from the swap hypotheses, the price domination theorem using all lists, and the exclusion of a Gaussian law for every \(q\ge4\) from the linear upper bounds. The [exact checks](certificates/README.md) exercise the type comparison and both descriptions of the dual face. None of the finite checks is needed for (1).

The main argument keeps \(k\) fixed when passing to the limit. The explicit comparison (5) is valid for all \(1\le h\le n\), but we used the fixed-\(h\) asymptotics in (4). The appendix gives a sharp total variation asymptotic for fixed \(h\). No local limit is asserted.

## Appendix. Sharp total variation for the full type

Here is a refinement of the conditioning step. It also explains the scale in the [exact tables](certificates/types.tsv). Denote the conditional and uniform type laws by \(\nu_h,\nu\), and define
\(\chi^2(\nu_h,\nu)=\mathbb E_\nu[(d\nu_h/d\nu-1)^2]\). For **every fixed \(h\ge1\)**,
\[
 \|\nu_h-\nu\|_{\rm TV}\sim\frac{e^{-1/2}}{4n},\qquad
 \chi^2(\nu_h,\nu)\sim\frac{1}{8n^2}.\qquad\text{(16)}
\]
We show that the first-order difference comes entirely from shared edges of \(B,A\). Throughout the appendix take \(n\ge4\).

### A fourth-order dimension bound

Let \(E\) be the span of the centered edge indicators
\[
 f_e(A)=\mathbf1_{\{e\in A\}}-\frac{1}{2n-1}
\]
for unordered vertex pairs \(e\). Let \(V=(\mathbb R\mathbf1\oplus E)^\perp\) with respect to uniform measure on \(\Omega\). Every nonzero relabeling-invariant subspace \(W\subseteq V\) has dimension at least \(\binom n4\).

A switch replaces two edges on four vertices by another of the three pairings there. A mixed difference of a function \(f\) uses two switches on disjoint sets of four vertices. For the four matchings \(M_{ij}\), \(i,j\in\{0,1\}\), selecting the old or new pairing independently in each block with common exterior, take
\[
 f(M_{00})-f(M_{10})-f(M_{01})+f(M_{11}).
\]
We first show some \(f\in W\) has a nonzero mixed difference. Suppose all such differences vanish throughout \(W\). Then for a fixed switch every function in \(W\) has a switch difference independent of the exterior matching. Indeed it is unchanged under each exterior switch, and switches connect all matchings of the exterior. To install a missing target edge, re-pair its two incident edges, preserving all target edges already present.

Choose \(f\in W\) and a transposition \((a\,b)\) with \(g=f-f\circ(a\,b)\ne0\) as in §2. This \(g\) is also in \(W\). It vanishes when \(a,b\) are paired. Otherwise, writing \(c,d\) for their respective mates, it has value \(D(c,d)\) independent of the exterior by the switch property for \(f\). The array on distinct \(c,d\in U\), where \(U\) consists of the \(2n-2\) vertices other than \(a,b\), is skew-symmetric. Every row sums to zero. In fact \(g\) is orthogonal to the indicator of the edge \(ac\), and given \(ac\), the mate \(d\) of \(b\) is uniform over \(U\setminus\{c\}\). Hence the column sums vanish as well.

For distinct \(c,d,e,t\in U\), choose \(w\in U\setminus\{c,d,e,t\}\). Apply the switch property for \(g\) to the switch \(ac,ew\to ae,cw\). Outside this switch we may use \(bd\) or \(bt\) and complete arbitrarily. It follows that
\[
 D(c,d)-D(e,d)=D(c,t)-D(e,t).
\]
Average over uniform ordered distinct \(e,t\in U\setminus\{c,d\}\). Skew-symmetry gives \(\mathbb E D(e,t)=0\), and the zero sums give \(\mathbb E D(e,d)=\mathbb E D(c,t)=-D(c,d)/(|U|-2)\). Thus \(D(c,d)=-2D(c,d)/(|U|-2)\), forcing \(D=0\) and contradicting the choice of \(g\).

Given a nonzero mixed difference, on each four-vertex block the two pairings are exchanged by either of the two disjoint transpositions swapping the ends of the **third** pairing. These four transpositions together with end swaps on the exterior edges partition the vertices into \(n\) pairs. On the mixed difference functional the four swaps act by sign \(-1\) and the others by \(+1\). As in §2, relabel the pairs to obtain for each four-element index set \(p\) a functional \(\Delta_p\) nonzero on \(W\), negative under exactly those swaps. Applying \(\prod_{i\in p}(1-T_i)\) to a function detected by \(\Delta_p\) multiplies its evaluation by \(2^4\) and kills evaluation by any other \(\Delta_s\) with \(|s|=4\). This proves the asserted dimension bound.

### The contribution of the edge indicators

Write \(p_h(n)\) for (4)'s marginal, with \(p_0(n-1)=0\). In row \(M\) of \(P_h\), a particular edge of \(M\) is retained with probability
\[
 a_h=\frac{p_{h-1}(n-1)}{(2n-1)p_h(n)}.
\]
Indeed inclusion has uniform probability \(1/(2n-1)\) and leaves a uniform matching on the remainder, with the common edge counting as one cycle. Every edge outside \(M\) has probability \((1-a_h)/(2n-2)\), by symmetry of the other possible mates of a given endpoint. Subtracting the constant mean, \(P_h\) acts on \(E\) by the scalar
\[
 \lambda_h=a_h-\frac{1-a_h}{2n-2}
 =\frac{p_{h-1}(n-1)/p_h(n)-1}{2n-2}
 \sim-\frac1{2n}\quad(h\ \text{fixed}).
\]
The asymptotic follows from (4), since the ratio is zero for \(h=1\) and tends to zero for \(h>1\).

Let \(K\) be orthogonal projection onto \(E\). It commutes with relabeling because the action is orthogonal and preserves \(E\). Since \(P_h\) is symmetric it preserves \(V\), and \(R_h=P_h-\Pi-\lambda_h K\) is its restriction there extended by zero. Thus
\[
 P_1P_h=\Pi+\lambda_1\lambda_h K+R_1R_h,\qquad
 \|R_1R_h\|_F^2
 \le\frac{(p_1^{-1}-1)(p_h^{-1}-1)}{\binom n4}
 =O_h(n^{-3}).\qquad\text{(17)}
\]
Indeed \(\|R_i\|_F^2\le p_i^{-1}-1\) by orthogonality of the blocks. A nonzero eigenvalue of maximum absolute value for \(R_1\) has multiplicity at least \(\binom n4\) by the preceding bound. Apply the same column estimate as in §2.

Write \(C_1=|A\cap B|\), and under the uniform law let
\[
 u=\mathbb E C_1=\frac{n}{2n-1},\qquad
 v=\mathrm{Var}(C_1)
 =u+\frac{n(n-1)}{(2n-1)(2n-3)}-u^2\longrightarrow\frac12 .
\]
The second factorial moment counts ordered pairs of prescribed edges. The function \(A\mapsto N K(B,A)\) belongs to \(E\) by symmetry of \(K\), and is invariant under the stabilizer of \(B\). Averaging its edge-indicator expansion over this stabilizer gives equal coefficients on each of the two edge orbits, those in \(B\) and those outside. Since \(\sum_e f_e=0\) and \(\sum_{e\in B}f_e=C_1-u\), it is a multiple of \(C_1-u\). Pairing with \(C_1-u\) in uniform measure gives \(n-u\), because projection preserves this function and its value at \(B\) is \(n-u\). Hence the multiple is \((n-u)/v\).

The stabilizer of \(B\) is transitive on matchings of a given type by color-preserving cycle identification. Thus every term of row \(B\) in (17) is constant on a type. Multiplication of this row by \(N\) gives the density of the conditional type relative to the uniform type, by the averaging in §2. Consequently
\[
 \frac{d\nu_h}{d\nu}-1
 =\beta_{n,h}(C_1-u)+\rho,\qquad
 \beta_{n,h}=\lambda_1\lambda_h\frac{n-u}{v}\sim\frac{1}{2n},\qquad
 \mathbb E_\nu\rho^2=\|R_1R_h\|_F^2.\qquad\text{(18)}
\]
The last equality uses the common squared row norm of \(R_1R_h\) as in §2. This remainder is orthogonal to \(C_1-u\) since \(R_h\) kills \(E\). Thus \(\chi^2=\beta_{n,h}^2v+O_h(n^{-3})\), proving the second part of (16).

Finally \(\mathbb E_\nu |C_1-u|=2u\,\Pr_\nu(C_1=0)\), since \(0<u<1\) and the centered variable has mean zero. By (7) the factorial moments of \(C_1\) of fixed order \(j\) tend to \(2^{-j}\). Hence \(\Pr_\nu(C_1=0)\to e^{-1/2}\). Indeed the even and odd truncations of inclusion-exclusion on the \(n\) specified reference edges bound this probability above and below, and the limiting truncations sum \((-1/2)^j/j!\). The \(L^1(\nu)\) norm of \(\rho\) is \(O_h(n^{-3/2})\) by (17) and Cauchy–Schwarz. Taking half the \(L^1\) norm in (18) proves the first part of (16).
