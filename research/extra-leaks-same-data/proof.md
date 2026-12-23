# Proofs: extra leaks in linear compartmental models

> Written by an AI agent (Anthropic Claude) and read by two fresh AI referees (also Claude), the second on another machine. Their required corrections are applied. The second referee read the text with the first one's corrections in it. Lemma 3 was written by the second referee and checked by one more AI session. No human review. Only part 2 of Theorem A is in Lean, see [lean/faithfulness.md](lean/faithfulness.md). See [README.md](README.md) for a plain account and [audit-opus/AUDIT.md](audit-opus/AUDIT.md) for the report.

Source of the conjecture: Bortner and Meshkat, Bull. Math. Biol. 2022, [doi:10.1007/s11538-022-01007-5](https://doi.org/10.1007/s11538-022-01007-5), [arXiv:2010.07203](https://arxiv.org/abs/2010.07203). Numbers refer to the journal version. In arXiv version 2 the results cited here as Theorem 2.9, Definition 2.11 and Propositions 2.13 and 2.17 are numbered 2.8, 2.10, 2.11 and 2.15. Sections 3 to 10 are numbered alike.

## 1. Setting

- G = (V, E) is a finite directed graph without loops, n = |V|. An edge j → i has weight a_ij. In, Out and L (the leaks) are subsets of V, In and Out nonempty. Write **T = In ∪ Out**.
- The compartmental matrix A has entry a_ij for each edge j → i, zero for other off-diagonal places, and A_jj = −a_0j − Σ_i a_ij, where a_0j is the leak (absent when j ∉ L).
- So j ∉ L means exactly that **column j of A sums to zero**, and for j ∈ L the entry A_jj is a free parameter.
- S is the space of all matrices with this pattern and free diagonal (the model with leaks everywhere), of dimension |E| + n. Λ_L ⊆ S is the linear subspace where the columns outside L sum to zero. The model (G, In, Out, L) is parametrised linearly and bijectively by Λ_L, of dimension |E| + |L|.
- For j ∈ Out let H_j be the set of vertices with a directed path to j (j included), and A_H the submatrix on H = H_j. The coefficient map c lists, for each j ∈ Out, the coefficients in s of det(sI − A_H) and, for each i ∈ In ∩ H, of det of sI − A_H with row i and column j removed (Theorem 2.9, Definition 2.11). When one output is reached from everywhere, H = V.
- **Reading.** This is the coefficient map of the 2022 paper: the coefficients of its equation (5), taken as they stand and **not** divided by common factors. If the equations are first divided by common factors, Theorem A and Part 1 of Theorem B still hold, because the rescaling below preserves every coefficient, and so every function of the coefficients. Parts 2 and 3 of Theorem B and Theorem C are about the undivided map only.
- The paper's Theorem 2.9 assumes that some input reaches the output j. We also list det(sI − A_H) when none does. The proofs use only that the rescaling fixes each listed coefficient, so these rows may be kept or dropped.
- "Dimension" is the dimension of the closure of the image, which is the rank of the Jacobian at a generic point (Proposition 2.13). It is the same over R and C.

**Conjecture 5.7.** Let |Out| = 1 and let every compartment have a directed path to the output. If T ⊆ L, then c(Λ_L) and c(S) have the same dimension. Bortner and Meshkat proved the case of maximal dimension |E| + |T| (their Theorem 5.8).

**Torus action.** Let D = diag(d_1, …, d_n) be invertible with d_v = 1 for all v ∈ T. Then A ↦ DAD⁻¹ maps S to S, multiplies a_ij by d_i/d_j, and fixes the diagonal. It fixes c: det(sI − A_H) is unchanged by the similarity D_H, and the (i, j) minor is multiplied by a ratio of d_i and d_j (up to inversion), which is 1 because i, j ∈ T.

The diagonal does not move, but the *column sums* do. That is the whole idea.

## 2. The short proof of Conjecture 5.7

Let R = V \ L. Take A ∈ S and look for a row vector d with d_v = 1 for v ∈ L and (dA)_r = 0 for r ∈ R. Column r of DAD⁻¹ has sum (dA)_r / d_r, so such a d with nonzero entries puts DAD⁻¹ into Λ_L. The equations read

```math
d_R\,A_{RR}=-b,\qquad b_r=\sum_{l\in L}A_{lr},\qquad\text{so}\qquad d_R=-b\,A_{RR}^{-1}.\qquad\text{(1)}
```

This is a rational function of A. It is defined, with no entry identically zero, provided this holds at one point. Lemma 1 below shows that at every point with positive weights and positive leaks A_RR is invertible and all d_r > 0. Hence, for A in a nonempty Zariski open set S° of S, Φ(A) = DAD⁻¹ lies in Λ_L, and c(Φ(A)) = c(A) because d = 1 on T ⊆ L. Therefore

```math
c(S^\circ)\subseteq c(\Lambda_L)\subseteq c(S),
```

and since S° is dense in S, the outer sets have the same closure. The dimensions agree. ∎

**Lemma 1.** Let M be a real matrix indexed by a finite set R, with M_ij ≤ 0 for i ≠ j and all column sums ≥ 0. Suppose from every r ∈ R one can walk along nonzero entries (from j to i when M_ij ≠ 0, i ≠ j) to some column with positive sum. Then M is invertible, M⁻¹ ≥ 0, and (M⁻¹)_ij > 0 whenever there is a walk from j to i, in particular when i = j.

*Proof.* M_jj equals its column sum plus Σ_{i≠j} |M_ij|. It is positive: either the sum is positive, or j has a step to another index. Let Δ be the diagonal of M and write M = (I − P)Δ. Then P ≥ 0 has column sums at most 1, and strictly less than 1 exactly for the columns of M with positive sum. The column sum of Pᵏ at j is the probability that a Markov chain started at j is still alive after k steps. From every j the chain can reach a column with positive killing in fewer than |R| steps, so all column sums of P^|R| are below 1. Hence Pᵏ → 0 geometrically, I − P is invertible, and M⁻¹ = Δ⁻¹ Σ_k Pᵏ ≥ 0. Its (i, j) entry is positive exactly when some power of P has a positive (i, j) entry. ∎

*Use in (1).* Let all weights and leaks be positive and M = −A_RR. Column r of M has sum a_0r + b_r > 0, so Lemma 1 applies, and d_R = bM⁻¹ ≥ 0. Fix r ∈ R. It has a path to the output, which lies in L. Let i be the last vertex of the path before it first leaves R. Then b_i > 0 and (M⁻¹)_ir > 0, so d_r > 0. ∎

In words, d_r is the probability that a particle now in r enters L before it leaks out. Conditioning on that event removes the leak at r.

## 3. Theorem A: no hypothesis on the graph, any number of outputs, same positive image

**Theorem A.** Let G be any directed graph, In and Out any nonempty sets, and T ⊆ L ⊆ V.

1. c(Λ_L) and c(S) have the same Zariski closure, hence the same dimension.
2. Let S₊ be the parameters with all edge rates and all n leaks positive, and Λ_L⁺ those with all edge rates and all leaks in L positive. Then **c(S₊) = c(Λ_L⁺)** exactly.

So any two leak sets containing In ∪ Out give models with the same set of input-output equations over positive rates. Input-output data of this kind cannot tell them apart.

*Proof.* Let C be the set of vertices with no directed path to L, and R = V \ (L ∪ C), K = L ∪ C. An edge that starts in C ends in C. For j ∈ Out ⊆ L no vertex of C has a path to j, so H_j ∩ C = ∅. So **c does not involve any column in C**.

*Part 1.* Solve (1) with K in place of L: d = 1 on K. The use of Lemma 1 above only needs that every r ∈ R has a path to L, and its first exit from R is into K. Then DAD⁻¹ has zero sums on R. Changing the diagonal entries in the columns of C so that these sums are zero as well does not change c. The result is in Λ_L, and the argument ends as in Section 2.

*Part 2, ⊆.* Take A ∈ S₊ and d as above, M = −A_RR. The new edge rates d_i a_ij/d_j are positive. Column sums of M give 1_R M = b + a_0R, so (1_R − d_R) M = a_0R > 0. By Lemma 1, M⁻¹ ≥ 0 has positive diagonal, so 1_R − d_R > 0. For l ∈ L the new leak is

```math
-\sum_i d_iA_{il}=a_{0l}+\sum_{r\in R}(1-d_r)\,a_{rl}\ \ge\ a_{0l}>0 .
```

Columns in R have zero sum, and the leaks in C may be set to zero without changing c. So the new matrix is in Λ_L⁺ with the same c.

*Part 2, ⊇.* Take B ∈ Λ_L⁺ and set all leaks in C to 1; c is unchanged. Let M = −B_RR. Its column sums are b_r = Σ_{k ∈ K} B_kr ≥ 0, and each r ∈ R has a path that leaves R, so Lemma 1 applies. Take w > 0 on R and, for ε > 0, let e = 1 on K and e_R = (b + εw)M⁻¹ = 1_R + ε wM⁻¹, positive. With D = diag(e), column r ∈ R of DBD⁻¹ has sum −εw_r/e_r < 0, a positive leak. For k ∈ K the leak becomes b_0k − ε Σ_{r∈R} (wM⁻¹)_r B_rk, which is positive for small ε. Edge rates stay positive. So DBD⁻¹ ∈ S₊ and has the same c. ∎

**Remark (fibres).** On the open set where (1) is solvable the solution is unique, so A ↦ (Φ(A), d) identifies S birationally with Λ_K × (nonzero scalars)^R, and c ignores the second factor. When C = ∅ this says that the generic fibre of the full-leak model is, up to birational equivalence, the generic fibre of the reduced model times a torus of dimension |V \ L|.

## 4. Theorem B: exactly which leak sets keep the dimension

Now L is any subset of V. For X ⊆ V let N[X] be X together with all heads of edges that start in X, **with all of T counted as one element ∗**.

> **(H)** |N[X]| ≥ |X| + 1 for every nonempty X ⊆ V \ L.

**Theorem B.** Let G be any directed graph and L ⊆ V.

1. If (H) holds, then c(Λ_L) and c(S) have the same closure and the same dimension.
2. Suppose every vertex has a path to T. Then dim c(S) ≤ |E| + |T|. If equality holds, then c(Λ_L) has dimension |E| + |T| **if and only if** (H) holds.
3. Suppose every vertex has a path to T, and |L| = |T|. Then (G, In, Out, L) is generically locally identifiable if and only if dim c(S) = |E| + |T| and (H) holds.

If T ⊆ L and every vertex can reach L, then (H) holds: X avoids T, and some edge leaves X. So Part 1 contains Conjecture 5.7. Part 3 answers the question raised by Example 3.21, where the paper observes that L = T is sufficient but not necessary. There In = {1}, Out = {2} and the edges of the first graph are 1→2, 1→3, 3→1, 1→4, 4→1. Condition (H) holds for L = {1,2}, {2,3}, {2,4}. It fails for {3,4}, because N[{2}] = {∗}, and for {1,3} and {1,4}, for the same X = {2}. This is the list in the paper. For the second graph there (edges 1→2, 3→1, 4→1, 1→3, 2→4) condition (H) holds for {1,2}, {1,4}, {2,3}, {3,4} and fails for {1,3} and {2,4}, again as in the paper. Both full models have the maximal dimension 7.

**Lemma 2.** For generic A ∈ S there is an invertible diagonal D with d = 1 on T and DAD⁻¹ ∈ Λ_L if and only if (H) holds.

*Proof.* Let V* = (V \ T) ∪ {∗}. Let Q be the matrix with rows V* and columns V \ L, with Q_uv = A_uv for u ∉ T and Q_∗v = Σ_{t∈T} A_tv. Different entries of Q use disjoint sets of variables, and Q_uv is not identically zero exactly when u ∈ N[{v}] (the diagonal is free). So the nonzero entries of Q are algebraically independent. A set of columns of Q restricted to a set of rows therefore has full column rank, generically, if and only if the columns can be matched into those rows. The matrix D exists if and only if there is a row vector d on V* with dQ = 0, d_∗ = 1 and all entries nonzero. By scaling, it is enough that all entries are nonzero.

*(H) gives D.* Remove any one row y. For each nonempty X ⊆ V \ L we have |N[X] \ {y}| ≥ |X|, so by Hall's theorem Q without row y still has full column rank |V \ L|. So e_y is not in the column space of Q; otherwise deleting row y would lower the rank by one. Hence the left kernel of Q is not contained in {d_y = 0}. This holds for each y ∈ V*, and a vector space over an infinite field is not a finite union of proper subspaces. So some left kernel vector has no zero entry.

*D gives (H).* Suppose (H) fails and let X be a minimal nonempty subset of V \ L with |N[X]| ≤ |X|. Nonempty proper subsets X' have |N[X']| > |X'|. Dropping one element of X gives |N[X]| ≥ |X| (for |X| = 1, because N[X] is nonempty). So |N[X]| = |X|, Hall's condition holds inside X, and the square matrix Q[N[X], X] is generically invertible. All other entries in the columns X are zero, so dQ = 0 forces d = 0 on the nonempty set N[X]. So no d has all entries nonzero. ∎

**Lemma 3.** Suppose every vertex has a path to T. Then (H) holds if and only if there are |T| directed paths, each from a vertex of T to a vertex of L, no two of which share a vertex (a path may be a single vertex of T ∩ L).

*Proof.* Let X ⊆ V \ L be nonempty and let N(X) be X together with the heads of edges from X, without contraction. If N(X) meets T, then |N[X]| = |N(X) \ T| + 1, so |N[X]| ≥ |X| + 1 means |N(X) \ T| ≥ |X|. If N(X) does not meet T, then a path from X to T leaves X, so |N[X]| = |N(X) \ T| ≥ |X| + 1, and both inequalities hold. So (H) says exactly that |N(X) \ T| ≥ |X| for all X. By Hall's theorem this means that there is an injective map f from V \ L to V \ T with f(v) = v or v → f(v) an edge. Given f, start at each t ∈ T and apply f until L is reached. Since f is injective and T is not in its image, these walks never repeat a vertex and never meet, so they are the required paths. Given the paths, cut each at its first vertex in L. Every vertex of T is the start of one of them. Let f(v) be the next vertex on the path of v, and f(v) = v for vertices of V \ L on no path. ∎

*Proof of Theorem B.* *Part 1.* By Lemma 2 a generic A ∈ S is carried into Λ_L without changing c.

*Part 2.* Consider points of S with all edge weights nonzero. If D fixes such a point, then d_i = d_j along each edge, and since each vertex has a path to T, D = I. So torus orbits there have dimension |V \ T|, and c is constant on them. This gives dim c(S) ≤ |E| + n − |V \ T| = |E| + |T|. If (H) holds, use Part 1. Conversely let dim c(Λ_L) = |E| + |T|. Work over C, and let Z be the closure of the union of the torus orbits of Λ_L. It is irreducible, its image under c has dimension |E| + |T|, and the generic fibres of c on Z contain orbits of dimension |V \ T|. So dim Z ≥ |E| + n = dim S, that is Z = S. So a generic A ∈ S is torus-equivalent to a point of Λ_L, and (H) follows from Lemma 2.

*Part 3.* Identifiable means dim c(Λ_L) = |E| + |L| = |E| + |T| (Proposition 2.13). As dim c(Λ_L) ≤ dim c(S) ≤ |E| + |T|, this forces dim c(S) = |E| + |T|. Now use Part 2. ∎

In Part 2 the hypothesis that every vertex has a path to T cannot be dropped. Take two compartments without edges and In = Out = L = {1}. The full model has dimension 1 = |E| + |T| and the dimension is kept, but (H) fails for X = {2}.

When dim c(S) < |E| + |T|, condition (H) is sufficient but not necessary. A smallest example with one output that every compartment can reach has edges 1→2 and 2→1, Out = {1}, In = {2}, L = {1}: both dimensions are 3, and (H) fails for X = {2}.

## 5. Theorem C: identifiable scaling reparametrizations (Conjecture 10.1)

Definitions, from Meshkat and Sullivant 2014, [arXiv:1305.5768](https://arxiv.org/abs/1305.5768), Section 2. For the model with leaks everywhere, a scaling reparametrization is X_i = f_i(A) x_i with f_i nonvanishing and f_i = 1 on T. (The 2014 paper treats In = Out = {1} and asks for f_1 = 1, so that input and output stay intact. Requiring f_i = 1 on all inputs and outputs is our extension; the 2022 paper does not spell one out.) It replaces A by the matrix r(A) with entries a_ij f_i(A)/f_j(A). It is identifiable if all entries of r(A) are identifiable. "Identifiable" for a function g means that near a generic point g is a function of c, so dg lies in the span of the rows of dc. The f_i are assumed differentiable on a dense open set.

**Theorem C.** Suppose every vertex of G has a directed path to T. The following are equivalent for (G, In, Out, V):

- (a) an identifiable scaling reparametrization exists;
- (b) one exists in which all f_i are monomials in the edge parameters;
- (c) dim c(S) = |E| + |T|.

If moreover G is strongly input-output connected with |Out| = 1, or strongly connected with |In| = 1, they are also equivalent to

- (d) the model is an identifiable path/cycle model (Definition 3.4).

(a) ⇔ (d) is Conjecture 10.1. When G is strongly connected and In = Out = {i}, the equivalence of (a), (b) and (c) is Theorem 1.2 of Meshkat and Sullivant 2014.

*Proof.* *(b) ⇒ (a)* is clear.

*(a) ⇒ (c).* Off the diagonal, d log r_ij = d log a_ij + d log f_i − d log f_j, and r_ii = a_ii. The first terms and the da_ii form an invertible matrix of size |E| + n. The rest factors through the forms d log f_i with i ∉ T and has rank at most |V \ T|. So dr has rank at least |E| + |T|. By (a) the rows of dr lie in the span of the rows of dc, so dim c(S) ≥ |E| + |T|. The reverse inequality is in Theorem B.

*(c) ⇒ (b).* For each vertex r ∉ T choose the first edge r → p(r) of a shortest path from r to T. Following p leads to T without cycles. Put f_t = 1 for t ∈ T and f_r = a_{p(r) r} f_{p(r)}, a monomial. Under A ↦ DAD⁻¹ with d = 1 on T, f_r becomes f_r / d_r, by induction along p. So a_ij f_i/f_j is invariant under the torus. Its differential vanishes along the orbit, which has dimension |V \ T|. By (c) the kernel of dc at a generic point has dimension |E| + n − |E| − |T| = |V \ T|, so it is the tangent space of the orbit. Hence the differential lies in the span of the rows of dc.
The rescaled matrices have the n − |T| chosen edges equal to 1 and the other |E| + |T| entries free, and every A with nonzero edge weights is carried to one of them. So c restricted to them has the same image as on S (over nonzero edge weights) and is generically finite-to-one, as Definition 2.9 of the 2014 paper asks.

*(c) ⇔ (d).* Every path monomial from an input to an output and every cycle monomial is invariant under the torus. Given (c), the argument just used shows that they are identifiable. Each edge lies on such a path or cycle by strong input-output connectedness, so (d) holds. For the converse it is enough that these monomials, with a_11, …, a_nn, have |E| + |T| independent exponent vectors (this is Corollary 3.10; a proof is included for completeness). Let W be the space of vectors in Q^E whose net outflow vanishes at every vertex outside T. As G is connected, dim W = |E| − (n − 1) + (|T| − 1). Path and cycle vectors lie in W. Add to G new arcs from the one output o to each input i ≠ o (or, if |In| = 1, from each output other than the input i to i). The new graph G' is strongly connected (Proposition 2.17). Each w ∈ W extends to a circulation on G' by loading the new arcs. In a strongly connected graph circulations are spanned by simple directed cycles. All new arcs share a tail (or share a head), so a simple directed cycle uses at most one of them, and without it is a path from an input to an output in G. So path and cycle vectors span W, and with the n diagonal entries the rank is |E| + |T|. ∎

**On a remark in the source.** After Conjecture 10.1 the paper says that models of maximal dimension that are output connectable but not strongly input-output connected "will not have an identifiable scaling reparametrization". This depends on the reading. Take the 2022 paper's coefficient map (equation (5), not divided by common factors) and the 2014 notion of scaling, extended by requiring f = 1 on In ∪ Out. Then Theorem C gives an identifiable scaling reparametrization for every full-leak model of maximal dimension, and the remark does not hold. Example 5.3 (edges 1→2 and 3→2, In = {1}, Out = {2}) shows it: put X_3 = a_23 x_3. The system becomes X_1' = a_11 X_1 + u_1, X_2' = a_21 X_1 + a_22 X_2 + X_3, X_3' = a_33 X_3, and a_11, a_22, a_33, a_21 are the functions the paper lists as identifiable. If the input-output equation is first divided by common factors, as in the 2014 paper, the factor s − a_33 cancels, a_33 is no longer identifiable, and the remark is not contradicted. The authors may have had such a notion in mind.

## 6. What was checked by computer

None of the proofs depends on these runs.

| Check | Script | Result |
|---|---|---|
| Theorem A: c(DAD⁻¹) = c(A) in exact rational arithmetic, zero sums off L, positive version in both directions, graphs with 2 to 8 compartments, no connectivity assumed | `checks/check_identity.py` | 2,998 random models, no failure (2 of 3,000 random points were singular and skipped) |
| Theorems A and B by ranks, without using the rescaling: all models with up to 4 compartments and output 1, up to relabelling, every leak set | `checks/check_ranks.py` | n = 4: 32,864 tests of A, 56,522 of B1, 38,400 of the equivalence B2 (criterion false in 27,937), no failure |
| Same, random models with 5 and 6 compartments, one or two outputs | `checks/check_ranks.py` | 61,281 tests of A, no failure |
| Theorem C, exact arithmetic: rescaled entries are identifiable exactly when the dimension is maximal; path/cycle rank | `checks/check_scaling.py` | all models with 2 and 3 compartments that meet the hypothesis (one output, or strongly connected with one input), a 12% sample with 4, no failure |
| Lemma 3: (H) against vertex-disjoint paths, exact | `checks/check_linkages.py` | 66,661 cases, among them all 44,195 choices with \|L\| = \|T\| on two-way trees with up to 7 compartments, no failure |
| Rank code against a determinant code, `checks/compartment_leaks.py` | `checks/cross_check.py` | 4,514 models agree |
| Theorem A by ranks, a separate program by another AI session: random models with 3 to 6 compartments, one output | `checks/own_rank_check.py` | 600 models, 493 of them not of maximal dimension, no failure |
| Altered statement: leaks everywhere except at the output | `checks/own_rank_check.py --leaks miss-output` | fails, as it should, in 115 of 600 models |

The referee's own programs are in `audit-opus/code/`, with a table of results in the report.

Ranks for n = 2 and 3 were also taken over the integers. For n ≥ 4 they are modulo a 29-bit prime at a random point, so those rows are evidence and not certificates.
