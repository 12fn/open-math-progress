# Exact ordinal makespan schedules for every number of machines

## 1. Theorem

Let \(m\ge1\) be an integer. An infinite word on \([m]\) assigns the \(j\)-th largest job to its \(j\)-th letter. There is no information on sizes, ties or final length. For each nonzero finite nonincreasing list of nonnegative real sizes, compare the maximum assigned load with the least possible maximum load over all assignments of that list to \(m\) identical machines. Let \(R_m\) be the infimum, over words, of the supremum of these ratios.

**Theorem.** There is a single terminating algorithm taking \(m\) to a rational number \(R_m\) and a finite description of an eventually periodic word attaining it. In particular the same algorithm followed by indexing computes the required \(A(m,j)\) for every \(j\ge1\). Moreover the residual-volume lower bound \(B_{m,K}\) of the [supplied approximation result](base/proof.md#6-a-smaller-optimization-with-divisible-residual-volume) equals \(R_m\) for all sufficiently large \(K\).

The result also holds when we prescribe any finite beginning of the word and optimize among its extensions. This gives a decision procedure for optimal extendibility. We make no efficiency claim.

The proof uses two distinct finiteness arguments. For a fixed word, sparsity of individual packing tests forces each machine's limiting share bound to be attained by a finite test. For the minimization over words we use compactness and a strict improvement argument. The second step matters because the length of a tight test may depend on the entire word.

The model and question come from [Liu, Sidney and van Vliet, §5](https://repub.eur.nl/pub/71567/1-s2.0-0167637795000585-main.pdf#page=9). For related frequency and covering arguments see [Epstein, §5](https://arxiv.org/abs/2210.07639) and [Feige and Huang, §3.4](https://arxiv.org/abs/2211.13951). We reuse the fluid optimization and count bounds in [the supplied proof](base/proof.md) and [its special case](base/base/proof.md). We include the necessary arguments here.

## 2. Finite tests and the lower bound

Fix a prescribed initial word of length \(L\ge0\), empty in the main application. Write \(R\) for the restricted optimum. It is at most \(m\), by total volume. A guarantee \(r\) is equivalent to load at most \(r\) per machine on **every** list packable into \(m\) unit bins. Indeed, such a list has offline optimum at most one, and conversely we can divide any nonzero input by its offline optimum. We allow the empty test and zero padding.

For a word let \(C_i(k)\) be its count of letter \(i\) through rank \(k\), with \(C_i(0)=0\). Write a sorted test in differences \(y_k=p_k-p_{k+1}\ge0\), \(k\ge1\), with zeros after the end. Its volume, residual capacity and machine loads are
\[
 P=\sum_k k y_k,\qquad D=m-P,\qquad A_i=\sum_k C_i(k)y_k.
\]
These identities follow by summing \(p_j=\sum_{k\ge j}y_k\). The endpoint is the largest \(k\) with \(y_k>0\), or zero for the empty test. A test is *partial* if \(D>0\).

Through a fixed horizon \(H\), enumerate offline assignments to the \(m\) bins. For one assignment let \(N_b(k)\) count jobs in bin \(b\) through \(k\). Its tests are the bounded rational polytope
\[
 y\ge0,\qquad \sum_{k=1}^H N_b(k)y_k\le1\quad (b=1,\ldots,m).
\]
Boundedness follows from \(P\le m\). The finite union is exactly the set we need. Each affine inequality need only be checked at the vertices of each polytope. For completeness, if an affine maximum has tight rows of less than full rank, one can move in both directions in their common kernel for a short distance. The objective must be constant along that direction. Moving to an endpoint adds an independent tight row. Iteration gives a maximizing vertex. Enumerating independent systems of tight rows and checking feasibility gives all vertices rationally. At most \(m\) differences can be positive at a vertex, since only the bin rows can determine those coordinates.

Fix a prefix of length \(H\) with loads at most \(r\) through \(H\). Define
\[
 U_{i,H}(r)=\min_{p\text{ partial vertex through }H}
                \frac{r-A_i(p)}{D(p)}.
\]
This finite nonnegative number exists by the empty test, also for \(H=0\). It is the largest \(u\) such that
\[
                  A_i(p)+uD(p)\le r                       \tag{1}
\]
for **all** tests through \(H\), by the affine test rule, including the full tests. In particular the bounds are nonincreasing in \(H\) along a word. Define \(B_H\) by minimizing \(r\) over allowed prefixes of length \(H\ge L\) and shares \(f_i\ge0,\ \sum f_i=1\), requiring (1) with \(u=f_i\) for each machine. This is the stated \(B_{m,H}\) for \(L=0\). It is a finite rational optimization, by the vertex rule with \(0\le r\le m\) (any shares work at \(m\)). Equivalently, once all loads are at most \(r\), feasibility for the prefix means \(\sum_i U_{i,H}(r)\ge1\). Scale the upper bounds down proportionally for sufficiency. Restriction shows \(B_H\) is nondecreasing.

For an infinite word with guarantee \(r\), put
\[
 u_i=\inf_{H\ge0} U_{i,H}(r).
\]
Equation (1) holds on every finite test at \(u_i\). We also have
\[
       \limsup_{k\to\infty} C_i(k)/k\le u_i,\qquad \sum_i u_i\ge1.       \tag{2}
\]
Indeed fix any partial test of endpoint \(h\). For large \(k>h\) append \(k-h\) jobs of size \(t=D/(k-h+m)\), small enough to preserve order. They fit by successive insertion, since before each insertion there is at least \(mt\) of free volume. Hence \(A_i+(C_i(k)-C_i(h))t\le r\). Subtract \(A_i\) and divide by \(kt\). Since \(kt\to D>0\) and \(C_i(h)/k\to0\), the upper limit is at most \((r-A_i)/D\). Take the infimum of these upper bounds over tests. Summing uses \(\sum_i C_i(k)=k\) and finiteness of \(m\). Consequently \(B_H\le R\) for all \(H\).

## 3. Attainment of each individual bound

**Gap lemma.** For each machine of any word with guarantee \(r\), some finite \(H\) satisfies \(U_{i,H}(r)=u_i\).

Suppress \(i,r\) in the notation. Suppose instead \(U_H>u\) for every \(H\). Start with \(H_0=0\). For \(s=0,\ldots,m\), set \(v_s=(U_{H_s}+u)/2\) and choose \(H_{s+1}>H_s\) so large that
\[
                 C(k)\le v_s k\qquad(k>H_{s+1}).
\]
Such a choice follows from (2). Let \(v=\min_{0\le s\le m}v_s>u\).

Consider a vertex test at **any** finite horizon. Of the \(m+1\) disjoint intervals \((H_s,H_{s+1}]\), at least one has no positive difference. Split the test at that interval into differences through \(H_s\) and those beyond \(H_{s+1}\). Denote the corresponding volumes by \(P_0,P_1\) and loads by \(A_0,A_1\). The first part packs because deleting differences decreases every size, and ends by \(H_s\). Therefore
\[
 A_0+v_s(m-P_0)\le r,\qquad A_1\le v_s P_1.
\]
As \(m-P_0=D+P_1\), addition gives \(A+vD\le A+v_sD\le r\). This holds for every vertex, contradicting \(u<v\). This argument needs no convergence rate for the word. \(\square\)

**Exact count bounds.** Take a minimizing partial vertex for each machine at a horizon from the gap lemma. Let \(h_i\) be its endpoint. Then \(U_{i,h_i}(r)=u_i\), and for every \(k>h_i\),
\[
                 C_i(k)\le C_i(h_i)+u_i(k-h_i).                  \tag{3}
\]
In fact the chosen test satisfies \(A_i+u_iD=r\). Append \(k-h_i\) equal jobs of some size \(t>0\) so small that they fit in a bin with free space and preserve order. The empty test needs no order condition. Apply (1) with \(u_i\) to the longer test. Subtract the equality and divide by \(t\) to get (3). It is essential to charge the remaining capacity again after this insertion.

Define the real functions
\[
 E_i(k)=C_i(\min(k,h_i))+u_i(k-h_i)_+ .
\]
They dominate the counts and are nondecreasing. They also satisfy
\[
                         \sum_k E_i(k)y_k\le r                    \tag{4}
\]
on every packable test. The left side equals the actual load on the first \(h_i\) jobs plus \(u_i\) times the volume beyond them, by telescoping. Apply (1) to the first \(h_i\) jobs, whose residual is at least that volume. This argument proves (4) for **any** proposed finite cuts and nonnegative slopes satisfying the respective finite tests (1). It does not require a known infinite continuation.

## 4. Why a finite lower bound is exact

**Strict improvement lemma.** Suppose an allowed word has guarantee \(r\), and each of its finite prefixes has worst load strictly less than \(r\) on tests through that prefix. If \(\sum_i u_i>1\), there is a word extending the prescribed beginning with guarantee strictly below \(r\).

Put \(s=\sum u_i>1\). Choose \(0<\theta<1\) with \((1-\theta)s>1\). For \(k\ge\max_i h_i\), \(\sum E_i(k)=s k+b\) with a fixed real \(b\). Choose \(K\ge\max(L,\max_i h_i)\) so large that
\[
      (1-\theta)\sum_i E_i(k)-m\ge k\qquad(k>K).
\]
Mix the count bounds with the counts for a truncation at \(K\) by setting
\[
                  V_i(k)=(1-\theta)E_i(k)+\theta C_i(\min(k,K)).
\]
Each function is nondecreasing. Through \(K\), \(V_i(k)\ge C_i(k)\). After \(K\) the integer bounds \(\lfloor V_i(k)\rfloor\) sum to at least \(k\), since floors lose at most \(m\) altogether. Keep the word through \(K\). At each later rank choose the first machine whose preceding count is strictly below its new integer bound. Such a machine exists because the preceding counts sum to \(k-1\). All counts stay within their bounds by monotonicity.

Multiply the new count inequalities \(C'_i(k)\le V_i(k)\) by the size differences and sum. The term with \(C_i(\min(k,K))\) charges exactly the load on the truncated list through \(K\), which packs and has load at most some \(r_K<r\). By (4) the new guarantee is at most \((1-\theta)r+\theta r_K<r\). \(\square\)

**Stabilization.** If \(B_H<R\) for all \(H\ge L\), for each such \(H\) select a minimizing prefix. Infinitely many agree on their next letter after the prescribed beginning. Repeated infinite pigeonholing gives an infinite word each of whose prefixes occurs at arbitrarily large selected horizons. Each prefix through \(K\ge L\) therefore admits shares satisfying (1) for all machines with some common bound strictly below \(R\), by restriction from just one such horizon. In particular this word has guarantee \(R\) and every finite prefix has worst load strictly below \(R\).

Apply Section 3 at \(r=R\) to this word. Take \(K\) at least \(L\) and all the cuts \(h_i\). For shares \(f_i\) of the strict bound at \(K\), evaluate (1) on the chosen tight partial test of each machine. Since its residual is positive, \(f_i<u_i\) for every \(i\). Thus \(\sum_i u_i>1\). Strict improvement contradicts the infimum \(R\). This proves \(B_H=R\) for some finite \(H\) and hence for all larger horizons. In particular \(R\) is rational. \(\square\)

## 5. An exact algorithm

An optimal word exists. For example, use the same diagonal argument on prefixes attaining \(B_H\le R\), now obtaining a word with all finite loads at most \(R\). We will need only its existence.

Run stages \(H=\max(1,L),\max(1,L)+1,\ldots\). Compute \(r=B_H\). Enumerate all allowed prefixes of length \(H\) and all vectors of cuts \(0\le h_i\le H\), breaking ties in fixed lexicographic order. For each candidate perform the following finite checks.

1. Require all loads through \(H\) at most \(r\). Compute \(u_i=U_{i,h_i}(r)\) on the candidate prefix and \(E_i\) as in Section 3. Require \(C_i(k)\le E_i(k)\) for \(k\le H\).
2. Require \(\sum_i u_i\ge1\). Let \(q\ge1\) be a common denominator of the \(u_i\). With \(b_i(k)=\lfloor E_i(k)\rfloor\), check \(\sum_i b_i(k)\ge k\) for \(H<k\le H+q\). Beyond \(H\), advancing by \(q\) adds \(q u_i\) to each bound, so the excess over \(k\) cannot decrease after such a shift.
3. On success keep the prefix and use the first available machine under these bounds forever. If a stage finds no success, advance the stage.

The greedy rule works by the same monotonicity and counting argument as in Section 4. Equation (4) certifies the infinite guarantee \(r=B_H\), so success gives equality with \(R\). For termination, take an optimal word and its cuts from Section 3. At sufficiently large \(H\), \(B_H=R\) and all cuts fit. That prefix and those cuts pass, since the optimal counts themselves witness coverage at every rank. No equality test between unconstrained computable real numbers occurs.

To obtain a literal period, consider the greedy continuation at times \(H+nq\). Record the vector of unused counts \(b_i(k)-C_i(k)\) at those times. Eventually two times \(a<d\) occur with the earlier vector componentwise at most the later one. Indeed any infinite sequence of natural numbers has an infinite nondecreasing subsequence, by taking a recurring value or, if none recurs infinitely, successively larger values. Apply this successively to the finitely many coordinates. Search for the first such pair, with the earliest possible \(a\) at that \(d\). Repeat the block \(a+1,\ldots,d\) forever after \(a\). The bound increments within every copy are identical since \(q\mid d-a\), and the spare counts start each copy at least as large as in the first. Thus all bounds persist. This extra search terminates, and the algorithm can use this period for all queries. The prescribed start is preserved. Finally a prefix has an optimal extension in the unrestricted problem exactly when its restricted rational optimum equals the unrestricted one.

### A second finite search matching the formal theorem

There is also a direct search with no unbounded continuation step at a given stage. At horizon \(H\) try all prefixes as before and all decompositions \(H=J+P\) with \(J\ge L\) and \(P>0\). Take all cuts \(h_i\le J\). Require that the finite loads through \(H\) are at most \(r=B_H\) and take \(u_i=U_{i,h_i}(r)\). Check \(C_i(k)\le E_i(k)\) through \(H\) and additionally
\[
                  C_i(H)-C_i(J)\le P u_i\qquad\text{for all }i.
\]
Repeat the last \(P\) letters after \(J\). At each repetition the right side of the count bound increases by \(Pu_i\) and the left side increases by at most that amount. This proves the infinite bound. Conversely the comparable pair in the preceding paragraph gives exactly such a certificate with a possibly larger horizon \(H=d\) and \(J=a\), since \(B_H\) stays equal to \(R\). All prescribed letters lie in the retained beginning.

More generally if any nonnegative slopes satisfy the cut tests (1), the finite count bounds and the increment bounds at that stage, replacing each by its largest feasible value \(U_{i,h_i}(r)\) preserves all three conditions. Thus an existence theorem for certificates with rational slopes suffices for this search without an a priori bound on their denominators. For the unrestricted case this is the interface of [the formal proof](lean/Exact.lean).

## 6. Scope

All searches here may be very large. Stabilization is proved for the residual-volume problems. It does not by itself give stabilization for the ordinary finite-horizon minimax values with no residual term. Nothing in the proof identifies a universal small horizon, or certifies that two consecutive equal lower bounds are final.

## 7. Implementation and independent finite checks

[exact.py](exact.py) uses [base/schedule.py](base/schedule.py) for vertex enumeration and fixed-word share optimization, justified in [the supplied Section 7](base/proof.md#7-exact-computation-and-the-independent-checks). All divisions of costs or loads are rational. The share routine starts with a bound covering the finite loads. If the sum of the minima is below one, it chooses one minimizing affine function per machine and raises the bound to where their sum reaches one. This is necessary since the minima are bounded above by those functions. Each step strictly increases the bound and there are only finitely many such tuples, so the first feasible value is the minimum above the starting bound. At each stage it retains all minimizing words up to relabeling of unused machines. A partial assignment uses the full tests and residuals with only the assigned jobs charged. Its optimized lower bound remains a lower bound for every completion because those loads can only increase. Every strict improvement of the incumbent discards the earlier winners, and a tie is retained.

Two reductions to the stage search are useful. First, any successful prefix satisfies (1) at all machines through H with shares dominated by the proposed slopes. Indeed (4) remains true with an extra term charging that slope times the unused volume, by the same truncation proof. Hence only minimizing prefixes are needed. Second, one can take the slopes at horizon H itself, cutting each machine at the endpoint of any minimizing partial vertex there. The tiny insertion argument for (3) applies through H with no infinite word, and the same test attains the same minimum at its endpoint. For termination, on the optimal word and at every sufficiently large H the slopes have reached their global infima. Every selected tight vertex is then globally tight, so (3) holds forever. Relabeling unused machines preserves this reasoning. The program uses the earliest endpoint among tied minimizers.

[verify.py](verify.py) imports the independent determinant-based vertex list from [base/verify.py](base/verify.py) and does not import the search. It tries every labeled prefix satisfying the prescribed beginning. A strict improvement would require every finite load strictly below the proposed value and the sum of individual upper bounds at that value strictly greater than one, since each share would have to be strictly below each of its finitely many partial bounds. The verifier excludes this. For the upper bound it checks (1) at the cuts and (3) through the preperiod and one period. The per-period counts are at most the slopes times period length, so induction proves (3) forever. The [examples](examples.json) test the implementation separately from the general termination proof.
