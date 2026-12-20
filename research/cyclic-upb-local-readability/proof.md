# A cycle obstruction to reading a product span by LOCC

## Question and result

Duan, Xin and Ying, [arXiv:0708.3559v2, §X, p. 9](https://arxiv.org/pdf/0708.3559#page=9), ask

> The most challenging open problem is to prove (or disprove) that any orthogonal UPB spans a locally indistinguishable subspace.

We settle the restriction in SHORTLIST §3, with stronger quantifiers. The unrestricted question, also raised for qubits by [Johnston, p. 16](https://arxiv.org/pdf/1401.7920#page=16), goes beyond our result. We use the meaning of subspace indistinguishability in Duan, Xin and Ying, Definition 3. The test is over **all** orthonormal bases, allowing entangled vectors. Normalization is immaterial for an orthogonal basis.

All parties are separate and have one qubit each. There is one copy of the input and no prior shared entanglement. We allow classical communication, local ancillas, arbitrary local instruments and adaptive changes of measuring party. Use equal priors on the basis labels. We prove a positive lower bound on average error for each fixed span, uniform over the basis and the protocol. It holds even for limits of finite-round LOCC measurements. Section 4 gives the protocol details.

**Theorem.** Let \(n\ge5\) be odd. Use the \(n+1\) row labels \(\{\infty\}\cup\mathbb Z/n\) and \(n\) columns \(a\in\mathbb Z/n\). In column \(a\) pair \(\infty\) with \(a\), and \(a-d\) with \(a+d\) for \(1\le d\le (n-1)/2\). Put a unit qubit vector at each position. In each column the paired vectors are orthogonal, and the rays in the column are all distinct. Take the tensor product along each row.

1. The rows form a minimum-cardinality orthogonal unextendible product basis (UPB). Every such realization has a span with the positive error bound above. In particular this answers both the five- and seven-qubit questions, without genericity restrictions.
2. The same conclusions hold for **any** one-factorization of \(K_{n+1}\) in which the union of each pair of distinct factors contains a cycle of length at least six. This includes every factorization when \(n\equiv1\pmod4\).
3. For every one-factorization the conclusions hold for generic choices of the rays. Here generic means outside a proper real algebraic exceptional set in the space of local projectors, relative to the distinctness condition. Thus this also treats generic minimum-size orthogonal UPBs for every odd \(n\ge5\).

There is no assertion of a common positive bound as the realization varies. The proof is analytic. The two finite certificates serve as independent checks of the combinatorics in the requested cases.

## 1. Row geometry

A one-factorization partitions the edges of a complete graph into perfect matchings. Each column \(i\) is such a matching, also written as its fixed-point-free involution \(m_i\). In the cyclic construction each finite pair has a unique midpoint since 2 is invertible modulo \(n\). Edges incident to infinity are equally unambiguous. This proves the factorization property.

Write \(u_{ri}\) for a local unit vector and \(w_r=\bigotimes_i u_{ri}\) for a row. A pair of rows is orthogonal at precisely its matching column, because the qubit ray perpendicular to any fixed ray is unique. A product vector perpendicular to the entire list would have to block every row by a local orthogonality. Each nonzero local factor can block at most one, giving a contradiction. Also \(n+1<2^n\), so the span is proper. Any list of at most \(n\) products can be blocked by assigning each row a different column. Conversely, if an unextendible list of \(n+1\) products had two equal rays at one column, blocking those two there and the others individually would suffice. Thus the rays are distinct in each column. For orthogonal rows this forces the one-factorization, since each row has \(n\) neighbors and each column can account for at most one of them. This proves the size and structural assertions.

Two different matchings have union a disjoint collection of alternating even cycles of length at least four. On a four-cycle the involutions commute. On every longer cycle their two compositions move two steps in opposite directions, so they disagree at every vertex. If \(n+1\equiv2\pmod4\), four-cycles alone cannot suffice. For the cyclic construction, given distinct centers \(a,b\), take a finite \(x\) outside
\[
 \{a,b,2a-b,2b-a\}.
\]
This is possible even at \(n=5\). The two compositions at \(x\) are \(x+2(a-b)\) and \(x-2(a-b)\). Equality would give \(4(a-b)=0\), impossible for odd \(n\). This proves the long-cycle condition in part 1.

In particular, the [GenShifts construction of DiVincenzo et al., §V A, Eq. (5.2)](https://arxiv.org/pdf/quant-ph/9908070#page=12) is covered at every odd \(n\ge5\). Label the all-zero row by infinity and each shift by the column of its \(|1\rangle\). In column \(a\) the shifts with labels \(a-d,a+d\) present the two perpendicular rays belonging to offset \(d\), and the stated exclusions on their rays give distinctness. The proof also permits independent choices of the local frames across columns.

## 2. Two measurements in row coordinates

Let \(S=\operatorname{span}\{w_r\}\), of dimension \(d=n+1\). For an operator \(T\) on the full space write
\[
 C(T)_{rs}=\langle w_r,Tw_s\rangle.
\]
This represents compression in the row basis. A change of orthonormal basis on \(S\) conjugates all compressions by the same unitary. In particular simultaneous diagonality requires commutation.

Fix distinct columns \(i,j\) and denote their involutions by \(m,J\). Choose arbitrary nonscalar Hermitian qubit matrices \(X,Y\), traceless with operator norm one. These have eigenvalues \(1,-1\). Subscripts on operators specify the acted-on qubit, with identities elsewhere. Set
\[
 E=I+tX,\quad 0\le t\le1,\qquad
 A=C(X_i),\quad H=C(E_i)=I+tA,\quad B=C(E_iY_j).
\]
The value \(t=0\) matters for the first infinitesimal directions of measurements. The value \(t=1\) allows a singular effect.

**Long-cycle lemma.** If \(m,J\) have a long cycle (length at least six), then \([A,B]\ne0\) for all these choices.

*Proof.* The row formula is a product of local matrix elements. Hence \(A\) has off-diagonal support only on \(m\), and \(B\) only on \(m\cup J\). They restrict to each cycle without any links to other cycles. In particular \(A\) is block diagonal on the two-element \(m\)-edges. Its entry \(A_{r,mr}\) vanishes exactly when \(u_{ri}\) is an eigenvector of \(X\), since the other local overlaps are nonzero. Both eigenrays would then occur on that edge, so at most one block can have zero off-diagonal.

Assume commutation. We work on a long cycle.

**Surviving links.** If \(s=Jr\) and \(B_{rs}\ne0\), the rectangular block of \(B\) on rows \(r,mr\) and columns \(s,ms\) has only one nonzero entry, at \(r,s\). Indeed \(J(mr)\ne ms\) on a long cycle. The \((mr,s)\) and \((r,ms)\) equations of \(AB=BA\) now force
\[
 A_{mr,r} B_{rs}=0,\qquad B_{rs} A_{s,ms}=0 .
\]
Two distinct blocks of \(A\) would have zero off-diagonal. Thus every \(J\)-link on this cycle vanishes in \(B\).

**Eigenrays of the second measurement.** The next observation works on cycles of either length. If \(u_{rj}\) is a \(Y\)-eigenvector with eigenvalue \(\lambda\), row \(r\) of \(D=B-\lambda H\) vanishes. Also \([A,D]=0\), so its \((r,mr)\) equation gives
\[
 A_{r,mr}D_{mr,mr}=0.
\]
Here \(D_{mr,mr}=e_{mr}(\langle u_{mr,j},Yu_{mr,j}\rangle-\lambda)\), with \(e_v=\langle u_{vi},Eu_{vi}\rangle\). The bracket is nonzero since the expectation can attain the extremal value \(\lambda\) only on the original eigenray, which cannot repeat. If \(e_{mr}=0\), positivity gives \(Eu_{mr,i}=0\), also forcing \(A_{r,mr}=0\) since \(E=I+tX\). So in all cases \(A_{r,mr}=0\). The other endpoint \(Jr\) is on the opposite eigenray and gives a second such block, a contradiction.

**Trace deficit.** For \(s=Jr\), the \(Y\) matrix element between the two orthogonal local rays is therefore nonzero. All overlaps outside \(i,j\) are nonzero. Vanishing of \(B_{rs}\) forces
\(\langle u_{ri},Eu_{si}\rangle=0\).
For any unit qubit vectors \(u,v\) with projectors \(P,Q\), respectively,
\[
 PQ+QP=P+Q-(1-|\langle u,v\rangle|^2)I.
\]
This follows by writing \(u=(1,0)\) in an orthonormal frame and multiplying. If \(\langle u,Ev\rangle=0\), both terms on the left have zero trace after multiplication by \(E\). Thus on every killed \(J\)-edge
\[
 e_r+e_s=2(1-|\langle u_{ri},u_{si}\rangle|^2)<2,
\]
since \(\operatorname{tr} E=2\) and the rays are nonorthogonal at \(i\). But \(e_r+e_{mr}=2\) on each first-party edge by the same trace. The two matchings partition the same cycle into equally many pairs. Summing gives a contradiction. \(\square\)

## 3. Generic extension

For a pair of columns with only four-cycles, select one such cycle. Number its vertices \(1,2,3,4\) locally with first edges \(12,34\) and second edges \(13,24\). Define
\[
 R_{rs}=\prod_{k\ne i}|\langle u_{rk},u_{sk}\rangle|^2
 \qquad (rs=12,34).
\]
We claim that commutation requires \(R_{12}=R_{34}\).

Indeed, the eigenray and trace arguments above exclude both second links vanishing, and the single-entry calculation excludes just one surviving. With both surviving the cross block is \(L=\operatorname{diag}(B_{13},B_{24})\), invertible. Writing the two blocks of \(A\) as \(A_1,A_2\), we have \(A_1L=LA_2\). This equates corresponding diagonals and equates the products of the two off-diagonal entries in the respective blocks. The latter gives \(|A_{12}|^2=|A_{34}|^2\). Neither can vanish, since two blocks cannot split. As \(X^2=I\), the squared magnitude of its off-diagonal in the local basis of the first edge is \(1-A_{11}^2\), and similarly \(1-A_{33}^2\) in the second. They are equal and positive. Cancelling these factors proves the claim.

Each squared overlap is the trace of a product of rank-one projectors. The projectors on one endpoint of each matching edge are independent points of the Bloch sphere and the other projectors are their complements. The equality is polynomial and proper. In fact among the \(n-2\) remaining columns at most two use an internal edge of this quartet (only \(14,23\) remain). There is a column with all four partners external. Varying the ray of row 1 there, with its external partner, changes \(R_{12}\) nontrivially and leaves \(R_{34}\) fixed. This variation works in every open neighborhood of distinct rays, since a qubit overlap with a fixed ray is nonconstant on every open patch. Thus each equality cuts out a closed set with empty relative interior. Excluding one such equality for each ordered pair having only four-cycles removes a finite union of proper sets, still proper by successively intersecting the open dense complements. The exceptional union is real algebraic by taking a product of the polynomials. We have proved for all cases of the theorem the single condition
\[
 \tag{*}
 [C(X_i), C((I+tX)_i Y_j)]\ne0
 \quad(i\ne j,\ \|X\|=\|Y\|=1,\ \operatorname{tr}X=\operatorname{tr}Y=0,\
 X=X^\dagger,\ Y=Y^\dagger,\ 0\le t\le1).
\]

## 4. From (*) to a positive LOCC error bound

This step uses no special property of the rows besides (*) and orthonormality. In particular there is no need to replace a weak measurement by a projective one. We include a quantitative argument to cover the possibility of distributing information across many small steps.

### Protocol normalization

Use the usual local measurement tree. On a fixed history, the cumulative effect on the original input is a positive product \(F=\bigotimes_i F_i\). Indeed, composing the local maps along that history gives one trace-nonincreasing completely positive map per party. Acting by their adjoints on the local output identities gives the \(F_i\). Local memories can be included in the outputs. At a step by \(j\) only \(F_j\) changes, and its children sum to \(F_j\) by completeness. Independent simultaneous actions can be sequentialized, and public randomness can be conditioned upon or generated locally. We may append rank-one refinements at all terminal nodes without changing the guess. For instance refine each cumulative local map into individual Kraus operators and measure its output in an orthonormal basis. Equivalently split each remaining \(F_i\) spectrally in the effect tree, which is sufficient for the argument. This last refinement is only a mathematical subdivision of probabilities.

Give each node its probability \(\operatorname{tr} F/D_0\) on the maximally mixed input, where \(D_0=2^n\), and ignore zero weights. In the following expectations the tree uses this probability. Normalize each factor to trace two,
\[
 \frac{2F_i}{\operatorname{tr}F_i}=I+x_i\cdot\sigma,\qquad
 x_i\in\mathbb R^3,\quad |x_i|\le1 .
\]
Here \(\sigma\) denotes the three Pauli matrices. Explicitly \(x\cdot\sigma\) has rows \((x_3,x_1-\mathrm i x_2)\) and \((x_1+\mathrm i x_2,-x_3)\), so it is traceless Hermitian with eigenvalues \(\pm|x|\). At the root all \(x_i=0\). The children have conditional weights \(\operatorname{tr}F'_j/\operatorname{tr}F_j\), so each coordinate has conditional mean equal to its parent value. We refer to this property as the martingale property. At the refined leaves every \(|x_i|=1\).

Fix an arbitrary orthonormal basis of \(S\), and let \(U\) have its coordinates as columns in the row basis. Set
\[
 M(x)=U^\dagger C\left(\bigotimes_i (I+x_i\cdot\sigma)\right)U,\qquad
 Z(x)=\operatorname{offdiag} M(x)
\]
where the diagonal is replaced by zeros. Use the Frobenius norm on matrices. By separate affinity and the one-party steps, \(Z\) also has the martingale property and starts at zero. Write \(L_j(x)v\) for the change in \(Z\) when \(x_j\) is replaced by \(x_j+v\). It is linear in \(v\), independent of \(x_j\), and continuous in \(x\).

### Short exact-discrimination proof

For a finite measurement tree, if the protocol is perfect, every nonzero refined leaf effect compresses to a diagonal matrix in the input basis. Indeed all diagonal entries other than the guess are zero since they are nonnegative and the error vanishes. Positivity makes the corresponding rows and columns zero. The same diagonality holds at ancestors by addition, and survives division by the reference probability. Pick a positive-weight refined leaf and follow its history. At the root all normalized local factors are identities. At the leaf every factor is nonscalar. At the first node with two or more nonscalar factors, the parent has exactly one, say \(I+tX\) at \(i\), and the child adds \(I+vY\) at \(j\), with \(t,v>0\). The parent and child normalized compressions in row coordinates are \(I+tA\) and \(I+tA+vB\). Their commutator is \(tv[A,B]\), contradicting (*). This proof allows a measurement to undo an earlier filter, and includes early decisions because of the refinement. It is the route formalized at the level of histories in the Lean files. The rest of Section 4 proves the stronger error bound directly.

### Choosing a party and a neighborhood

At the root at most one party \(i\) can have \(L_i(0)\) with nontrivial kernel. Otherwise two nonzero directions give two diagonal matrices, violating (*) for \(t=0\) after normalization. Choose that party \(i\), or any party if there is none. Write \(R(x)^2=\sum_{j\ne i}|x_j|^2\). On the entire compact locus
\[
 R(x)=0,\qquad Z(x)=0,\qquad |x_k|\le1
\]
each \(L_j(x)\), \(j\ne i\), is injective. At the origin this is how \(i\) was chosen. Elsewhere set \(t=|x_i|>0\) and \(X=(x_i/t)\cdot\sigma\). Vanishing of \(Z\) says \(U^\dagger C(X_i)U\) is diagonal. A unit kernel vector \(v\) for \(L_j(x)\) would make \(U^\dagger C((I+tX)_i(v\cdot\sigma)_j)U\) diagonal too, contradicting (*).

Consequently there are constants \(0<\delta<1\) and \(c>0\) such that
\[
 \tag{1}
 R(x)<\delta,\quad \|Z(x)\|<\delta
 \quad\Longrightarrow\quad
 \|L_j(x)v\|\ge c|v|\quad (j\ne i).
\]
Otherwise take points with both quantities tending to zero and unit directions with images tending to zero. Passing to a subsequence fixes \(j\) and gives limits in the closed balls and unit sphere, contradicting injectivity on the locus.

### Cost of exiting

Stop each history at the first node \(\tau\) with \(R\ge\delta\) or \(\|Z\|\ge\delta\). All refined leaves satisfy the first test, so this includes protocols guessing early. On a step before stopping, including the step that exits, (1) gives
\[
 \|\Delta Z\|^2\ge c^2\sum_{j\ne i}|\Delta x_j|^2.
\]
On a step by \(i\) the right side is zero. Freeze the variables after stopping. For each martingale variable \(W\) the conditional expectation of its squared norm at a child equals its current squared norm plus the conditional expectation of \(\|\Delta W\|^2\), by expanding and using zero conditional mean of the increment. Sum through the finite tree, padding short branches with idle steps. This yields
\[
 \mathbb E\|Z_{\rm leaf}\|^2\ \ge\ \mathbb E\|Z_\tau\|^2
 \ \ge\ c^2\mathbb E R_\tau^2 .
\]
Here the first inequality follows by continuing \(Z\) instead of freezing it. Since \(\|Z_\tau\|^2+R_\tau^2\ge\delta^2\) on each path,
\[
 \tag{2}
 \mathbb E\|Z_{\rm leaf}\|^2\ge \frac{c^2\delta^2}{1+c^2}.
\]

### Error pays for the final off-diagonals

At a leaf let \(p_k=M_{kk}\), \(s=\sum_k p_k\), and \(g\) be the guess. The normalized full effect has trace \(D_0\), so \(s\le D_0\). Positivity bounds \(|M_{k\ell}|^2\le p_kp_\ell\). Grouping the ordered unequal pairs according to at least one index being different from \(g\) gives
\[
 \|Z\|^2\le \sum_{k\ne\ell}p_kp_\ell\le 2s(s-p_g)\le2D_0(s-p_g).
\]
The actual leaf effect is its normalized effect times its reference probability. Thus the uniform-prior average error is \(\mathbb E(s-p_g)/d\), at least
\[
 \frac{c^2\delta^2}{2D_0 d(1+c^2)}>0 .
\]
The constants here may depend on \(U\). To make the conclusion uniform over bases, take the closure of the set of \(d\)-guess finite-round LOCC POVMs in the finite-dimensional space of Hermitian matrix tuples. It is compact, since positive effects summing to the identity form a closed bounded set. For each fixed \(U\) the displayed bound passes to every point of this closure by continuity. The error is jointly continuous on the product with the compact unitary group. Its attained minimum there must therefore be positive.

The tree argument uses only conditional means and bounded variables. Countably many children work with convergent sums. For instruments with measurable outcomes, use the trace of the child effect measure divided by the parent trace as conditional reference law. The entries of the positive matrix measure on the **input qubit** are absolutely continuous with respect to this law, since trace zero implies zero matrix. Their Radon–Nikodym densities give positive matrices of parent trace almost everywhere (test on a countable dense set of vectors and take traces). Normalizing them to trace two gives precisely the same conditional mean identities, and integration replaces summation throughout. This applies history by history for ordinary measurable protocols with conditional outcome laws. The spectral subdivisions at the end can use the two Bloch eigenprojectors with a fixed basis at a scalar matrix.

For unbounded rounds terminating almost surely on the input ensemble, truncation and arbitrary guesses on unfinished branches have error tending to the protocol error. More generally if a guess is measurable in the full classical history of countably many rounds, it can be approximated in probability by finite-history guesses under the uniform mixture of the inputs. Indeed, events approximable in measure by the union of the increasing finite-history sigma fields form a sigma field because complements and finite unions preserve approximability, and countable unions are approximated first by finite unions by continuity of probability from below. Approximate the finitely many label events and break ties in a fixed order. The probability of disagreement is bounded by the sum of the event errors. This too preserves the lower bound. These arguments cover the finite-round setting of the source, and do not assume a predetermined party order, a minimum measurement strength, or a uniform round bound among protocols. \(\square\)

## 5. Interpretation and limits

The obstruction involves possible first and second local directions for an unknown common diagonalizing basis. It does not assert that the individual compressed operators lack eigenbases. Neither does it address joining parties, assistance by entanglement, or protocols using multiple copies. A four-cycle permits a two-entry intertwining block, and Section 3 only excludes this outside an explicit exceptional set. The arguments do not resolve every qubit UPB or the general question in §X.

## 6. An explicit error floor for the long-cycle case

The following independent estimate on the commutator makes the conclusion effective in parts 1 and 2. It is deliberately conservative. Let \(\mu\) be the minimum absolute **nonzero** overlap of two distinct rows' local unit vectors in the same column, over all columns. Thus \(0<\mu\le1\). Put
\[
 a=\mu^n/2,\qquad b=\mu^{n-1},\qquad
 \gamma=\frac{a^4 b\mu^2}{48}=\frac{\mu^{5n+1}}{768}.
\]
We first show \(\|[A,B]\|_{\rm op}\ge\gamma\) for the operators in Section 2.

For rank-one qubit projectors write \(d(P,Q)=\|P-Q\|_{\rm op}=\sqrt{1-\operatorname{tr}(PQ)}\), by the two eigenvalues of their traceless difference. If \(X\) is as in Section 2, the distance of \(P\) to the nearer eigenprojector of \(X\) is at most the magnitude of the off-diagonal of \(X\) in the frame \(P,I-P\). Indeed if the squared overlap with that eigenray is \(q\ge1/2\), the two quantities are \(\sqrt{1-q}\) and \(2\sqrt{q(1-q)}\).

Choose on a long cycle a \(J\)-edge \(r,s\) with \(e_r+e_s\ge2\), by averaging. Write \(u=u_{ri}\), \(v=u_{si}\). The trace identity in Section 2 gives
\[
 2|\langle u,v\rangle|\,|\langle u,Ev\rangle|
 \ge e_r+e_s-2(1-|\langle u,v\rangle|^2)\ge2|\langle u,v\rangle|^2 .
\]
Hence \(|\langle u,Ev\rangle|\ge\mu\). Also at least one of the two \(X\) off-diagonals at \(u,v\) has magnitude at least \(\mu/2\). To see this, if the nearer eigenprojectors coincide, use the triangle inequality between the projectors of \(u,v\). If they differ, use the projector of \(u\) and the complement of the projector of \(v\). Both distances are at least \(\mu\) since the two rays are in different \(m\)-blocks and the perpendiculars occur in the column. Interchange \(r,s\) if necessary to arrange that \(r\) gives the large off-diagonal. Then, writing \(h=mr\) and \(y=|\langle u_{rj},Y u_{sj}\rangle|\),
\[
 |A_{rh}|\ge a,\qquad |B_{rs}|\ge by,\qquad
 \|[A,B]\|_{\rm op}\ge |A_{hr}B_{rs}|\ge ab y .
\]
The last estimate is the single-entry calculation. It suffices unless \(y\le a^3\mu^2/48\).

In this remaining case let \(\lambda\) correspond to the nearer \(Y\)-eigenray at \(u_{rj}\), and set \(D=B-\lambda H\). The Euclidean norm of row \(r\) of \(D\) is at most \(2\sqrt2\,y\). Indeed it is bounded by the norm of \(E_i(Y_j-\lambda I)w_r\), with \(\|E\|_{\rm op}\le2\) and \(\|(Y-\lambda I)u_{rj}\|=2\sqrt{1-q}\le\sqrt2\,y\) using the nearer squared overlap \(q\). At \(u_{hj}\) the projector distance to that eigenray is at least \(\mu-y\ge\mu/2\) by the triangle inequality, since \(h,r\) are in different \(J\)-blocks. Thus the absolute difference of the expectation there from \(\lambda\) is at least \(2(\mu/2)^2\). Finally
\[
 e_h\ge1-|A_{hh}|\ge (1-A_{hh}^2)/2\ge a^2/2,
\]
using \(X^2=I\) and the fact that removing the other overlap factors can only increase the off-diagonal magnitude. We get \(|D_{hh}|\ge a^2\mu^2/4\). In the \((r,h)\) entry of \(AD-DA\) the main term is \(A_{rh}D_{hh}\), and the two remaining contributions \(A_{rr}D_{rh}\) and \(-(DA)_{rh}\) are each bounded by the norm of row \(r\) of \(D\), since \(\|A\|_{\rm op}\le1\). Consequently
\[
 \|[A,B]\|_{\rm op}=\|[A,D]\|_{\rm op}
 \ge a^3\mu^2/4-6y\ge a^3\mu^2/8\ge\gamma .
\]

We now give constants for (1). In the chosen basis on \(S\) denote the Frobenius norm of the off-diagonal of an operator \(T\) by \(o(T)\). Expanding the commutator against the diagonal and off-diagonal parts of \(A\) gives
\[
 \gamma\le4o(A)+2o(B),
\]
since \(\|B\|_{\rm op}\le2\), \(\|\operatorname{diag} A\|_{\rm op}\le1\) in this basis. At the origin at most one party has a unit direction with \(o(C(X_i))<\gamma/8\), by taking \(t=0\). Choose this party as \(i\), or choose any one if none qualifies. Set
\[
 K=nD_0\sqrt d,\qquad \eta=\frac{\gamma}{16\sqrt d},\qquad
 \delta=\frac{\gamma^2}{128\sqrt d(1+K)},\qquad c=\frac{\gamma}{32}.
\]
Write \(x^*\) for \(x\) with all vectors other than \(x_i\) set to zero. When \(R(x)<\delta\), the changes from \(x^*\) to \(x\) in \(Z\) and in each \(L_j v\) for unit \(v\), \(j\ne i\), have Frobenius norm at most \(K\delta\). Indeed telescope the tensor product one factor at a time. A changed factor has difference of operator norm at most \(\delta\), each remaining factor has norm at most two, and the derivative at \(j\) uses \(v\cdot\sigma\) of norm one there. Compression does not increase operator norm, conversion to Frobenius costs at most \(\sqrt d\), and dropping the diagonal does not increase Frobenius norm.

Let \(t=|x_i|\). If \(t<\eta\), then \(\|L_j(x^*)v-L_j(0)v\|\le\sqrt d\,t\), so \(\|L_j(x^*)v\|\ge\gamma/16\). If \(t\ge\eta\) and \(\|Z(x)\|<\delta\), take \(X=(x_i/t)\cdot\sigma\), \(Y=v\cdot\sigma\). Then \(o(A)=\|Z(x^*)\|/t\le(1+K)\delta/\eta=\gamma/8\), giving \(\|L_j(x^*)v\|=o(B)\ge\gamma/4\). In both cases \(K\delta\le\gamma/32\) gives (1). Therefore for **every** basis in parts 1 and 2 the uniform-prior error is at least
\[
 \boxed{\displaystyle\frac{c^2\delta^2}{2D_0d(1+c^2)}} .
\]
All parameters in this formula are determined by \(n\) and the local overlaps.

## 7. A genuine limit of the two-party test

Here we prove that (*) can fail for a minimum UPB, even for **all** strengths of the same first direction. This is **only** a counterexample to extending the test. Commutation of two compressions does not give a protocol for an entire basis.

Let \(p\ge3\), \(n=2^p-1\), and take row labels in \(\mathbb F_2^p\). Use a column for each nonzero translation, pairing \(r\) to \(r+d\) in column \(d\). These are perfect matchings and each unordered pair has a unique difference. All translations commute, so each pair of columns produces only four-cycles, unlike the cyclic construction of Section 1.

Write a row as \((x,y,z)\) with bits \(x,y\) and \(z\in\mathbb F_2^{p-2}\). Index the \(N=2^{p-2}\) possible \(z\)'s by distinct integers \(\ell(z)=0,\ldots,N-1\). Use real unit rays \(v(\alpha)=(\cos\alpha,\sin\alpha)\), with angles interpreted up to sign of the vector when specifying a ray. Fix \(0<\theta<\pi/(16N)\). In the columns for toggling \(x\), toggling \(y\), and toggling both, respectively, use the angles
\[
 (2\ell(z)+y)\theta+x\pi/2,\qquad
 (1-2x)(1+\ell(z))\theta+y\pi/2,\qquad
 (2\ell(z)+(x\mathbin{\oplus}y))\theta+y\pi/2 .
\]
Here \(\oplus\) is bitwise addition modulo two and the other angle arithmetic is ordinary real arithmetic. Each remaining translation pairs entire \(z\)-slices. For each such pair choose a source and a destination, and give the \(N/2\) sources distinct indices \(h=0,\ldots,N/2-1\) in this column. At source \((x,y,z)\) assign \((4h+x+2y)\theta\). At its translated partner assign the same angle plus \(\pi/2\). In each column the base angles of the matching edges are distinct in an interval of width less than \(\pi/2\). Thus the rays are distinct and the matching partners perpendicular, giving a UPB by Section 1.

Take the first two columns in the order displayed above and use
\[
 X=\begin{pmatrix}0&-\mathrm i\\\mathrm i&0\end{pmatrix},\qquad
 Y=\begin{pmatrix}1&0\\0&-1\end{pmatrix}.
\]
On each fixed \(z\)-slice order the four rows by \(xy=00,10,01,11\). There are no entries of \(A,B\) across slices. In every remaining translation column beyond the first three, horizontal overlaps \(12,34\) are equal and vertical overlaps \(13,24\) are equal. At a source these are \(\cos\theta,\cos(2\theta)\), and translation of the bit labels at a destination can only reverse the angle differences. In the third column the horizontal overlaps are both \(\cos\theta\), while the vertical ones are \(-\sin\theta,\sin\theta\), respectively.

Write \(u=(1+\ell(z))\theta\). The two diagonal blocks of \(A\) are identical, say \(A_0\). Indeed the local \(X\) diagonals vanish, both horizontal \(X\) entries are \(-\mathrm i\), and the second-column horizontal overlaps are both \(\cos(2u)\). The corresponding diagonal blocks of \(B\) are
\[
 \pm\left(\cos(2u) I+\frac{t}{\cos(2u)}A_0\right)
\]
with opposite signs. This follows since \(\langle v(\alpha),Yv(\beta)\rangle=\cos(\alpha+\beta)\), so the horizontal \(Y\) entries are \(1,-1\). The cross block of \(B\) is a scalar times the identity. Its only possible entries \(13,24\) have equal first-column \(E\) factors by simultaneous rotation by \(\pi/2\), which commutes with \(X\). Their second-column \(Y\) entries are \(-\sin(2u),\sin(2u)\), whose sign change cancels the one in the third column. These blocks all commute with \(A_0\), giving \([A,B]=0\) for every \(0\le t\le1\).

The additional certificate [boundary.json](certificates/boundary.json) realizes \(p=3\) with \(x,y,z\) the low-to-high bits, \(\ell(z)=z\), source \(z=0\), and \(\theta=\arctan(1/16)<\pi/32\). Integer vectors give the same rays by taking real and imaginary parts of powers of \(16+\mathrm i\) or its conjugate and applying quarter turns. The independent full-tensor checker verifies the coefficients of the commutator directly.
