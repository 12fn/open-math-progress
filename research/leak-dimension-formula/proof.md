# Proofs: leaks and dimension in linear compartmental models

> Written by an AI agent (Anthropic Claude Opus). Read by its author and by two AI referees. The first found no error in the theorems, closed three small gaps and asked for corrections of wording. The second, on another machine, derived the corrected text again and found no error in the theorems. It found that the reduction in section 1 said nothing about identifiability, which it does not preserve. No human review, nothing in Lean. All corrections are applied. See [README.md](README.md) for a plain account and [audit-opus/AUDIT.md](audit-opus/AUDIT.md) for the report. Ranks computed in `checks/` are evidence; no proof uses them.

The model and the coefficient map are those of Bortner and Meshkat, Bull. Math. Biol. 84 (2022), article 53, [doi:10.1007/s11538-022-01007-5](https://doi.org/10.1007/s11538-022-01007-5), [arXiv:2010.07203](https://arxiv.org/abs/2010.07203). Numbers refer to the journal version. In arXiv version 2, Theorem 2.9 and Definition 2.11 are numbered 2.8 and 2.10. The companion page [extra-leaks-same-data](../extra-leaks-same-data/README.md) treats leak sets that contain all inputs and outputs. This text does not depend on it.

## 1. Setting

**The model.** G = (V, E) is a finite directed graph without loops, n = |V|. Its vertices are the compartments. An edge j → i is a flow with rate a_ij. In, Out and L (the leaks) are subsets of V, In and Out nonempty, and T = In ∪ Out. The compartmental matrix A has the entry a_ij for each edge j → i, zeros in the other places off the diagonal, and A_jj = −a_0j − Σ_i a_ij, where a_0j is the rate of the leak from j (zero if j ∉ L). So j ∉ L means exactly that column j of A sums to zero.

- S = the space of all matrices with entries a_ij at the edges j → i, a free diagonal and zeros elsewhere. This is the model with leaks everywhere. dim S = |E| + n.
- Λ_L ⊆ S = the matrices whose columns outside L sum to zero. This is the model with leak set L, in linear coordinates. dim Λ_L = |E| + |L|.
- A_X is the submatrix of A on the vertices X, and A[X, Y] the one with rows X and columns Y.

**The coefficient map c.** For an output o let H_o be the set of vertices with a directed path to o, o included. For A ∈ S, c(A) lists for each o ∈ Out

- the coefficients in s of det(s − A_{H_o}), and
- for each i ∈ In ∩ H_o, the coefficients in s of the (i, o) minor N_oi, the determinant of s − A_{H_o} without row i and column o.

Up to sign these are the coefficients of the input-output equation of o (Theorem 2.9 and Definition 2.11 of the source). They are taken as they stand, **not** divided by common factors.

**Dimension.** d(L) is the dimension of the closure of c(Λ_L), so d(V) is the full-leak dimension. It is the rank of the Jacobian of c on Λ_L at a generic point. We work over ℂ. The dimension is the same over ℝ and for positive rates, because c has rational coefficients and the positive rates are Zariski dense. A property holds for *generic* A in an irreducible variety if it holds outside a proper closed subset. The model is *generically locally identifiable* if d(L) = |E| + |L|, that is, if at generic rates c determines the rates up to finitely many choices.

**Notation for the proofs.** dc is the differential of c, and:

- R_A = row space of dc at A ∈ S, a space of covectors on S (linear forms in the entries δ_ij of a change δ ∈ S). K_A = ker dc_A ⊆ S, so dim K_A = |E| + n − rank dc_A.
- d(L) = the largest rank of dc_A restricted to Λ_L, over A ∈ Λ_L. Hence d(L) = |E| + |L| − dim(K_A ∩ Λ_L) for generic A ∈ Λ_L. (1)
- ν(L) = largest number of directed paths from T to L, no two sharing a vertex. A single vertex of T ∩ L is a path.
- A *sink* is a strong component that no edge leaves. L *misses* a sink C if L ∩ C = ∅.
- τ_A = { [ε, A] : ε diagonal, ε_t = 0 for t ∈ T }.

**Convention for outputs.** For every output o, c contains the coefficients of det(s − A_{H_o}), also if no input has a path to o. The source (Bortner and Meshkat 2022) lists no equation for such an output. To get the statements for the source's map, first delete from Out every output that no input reaches, then apply the reduction below. After that the two maps are equal and everything below holds for the source's map. (If no output is left, the source's map is empty and there is nothing to study.) Without this step Theorem 1 can fail for the source's map: V = {1, 2}, no edges, In = {1}, Out = {1, 2}, L = {1}. If the coefficients are first divided by common factors, the map is a different one and d can be smaller. We make no claim about the divided map. (The referee's notes in [extensions.md](extensions.md), part B, say more.)

*The example in full.* A = diag(x_1, x_2). The map c lists det(s − A_{H_1}) = s − x_1, the minor 1, and det(s − A_{H_2}) = s − x_2. So d(V) = 2, and d(L) = 1 because x_2 = 0 on Λ_L. The source has no equation for the output 2, so its map is x_1, with dimension 1 in both models. The set L = {1} misses the sink {2}, and the test of Theorem 1 says "not kept". That is right for c and wrong for the source's map. After deleting the output 2, the reduction removes compartment 2, L meets the only remaining sink, and the test says "kept".

**Reduction.** Let H be the set of vertices with a path to an output. c depends only on A_H. No edge enters H from outside. An edge that leaves H at v only changes the diagonal entry at v, like a leak. So d(L) = d_H(L'), where L' = (L ∩ H) ∪ {v ∈ H : some edge leaves H at v}, in the model on the induced graph on H with inputs In ∩ H. The full-leak dimension is the same for both. **From now on every vertex has a path to an output.** For a general model, E, n, T, ν, the sinks, the word "maximal" and the leak set L' in the results below are those of the reduced model on H. An edge that leaves H is counted as a leak there, not as an edge. Inputs outside H have no effect. The dimension is that of the original model, but identifiability is not passed on: the original model is generically locally identifiable iff the reduced one is, no flow or leak starts outside H, and no compartment of H has two or more exits from H (its leak and each flow that leaves H count as exits). Every sink now contains an output.

The model is called *maximal* if d(V) = |E| + |T|. By Theorem 2 below, d(V) is never larger.

**Two symmetries.** Let D be an invertible diagonal matrix, λ a number.

(S1) rank dc is the same at A and at DAD⁻¹. Indeed det(s − A_H) is invariant and the (i, j) minor is multiplied by a constant depending only on D. So c(DAD⁻¹) = M_D c(A) with M_D invertible, and K_{DAD⁻¹} = D K_A D⁻¹. (Here d ≠ 1 on T is allowed.)

(S2) rank dc is the same at A and at A − λI, because s ↦ s + λ is an invertible linear change of the coefficients (with a constant shift). So K_{A−λ} = K_A.

If d_t = 1 for t ∈ T then c(DAD⁻¹) = c(A), so τ_A ⊆ K_A.

## 2. Where the rank on Λ_L comes from

Let C_1, …, C_k be the sinks missed by L. Let Z = {A ∈ S : det A_{C_i} = 0 for i = 1, …, k} (Z = S if k = 0).

**Lemma 1.** For C strongly connected with free diagonal, det A_C is an irreducible polynomial of degree |C|.
*Proof.* Let det A_C = fg. It is homogeneous of degree 1 in each row and in each column, so each row and each column occurs in exactly one factor. The monomial ∏ a_vv shows that row v and column v occur in the same factor. So C = P ⊔ Q, and no a_ij with i ∈ P, j ∈ Q or i ∈ Q, j ∈ P occurs in det A_C. But every edge of C lies on a directed cycle, and that cycle with diagonal entries elsewhere is a monomial containing its weight. So no edge joins P and Q, and one of them is empty. ∎

So Z is irreducible: its equations are irreducible and involve disjoint sets of variables.

**Lemma 2.** The maximum of rank dc_A over A ∈ Λ_L equals its generic value on Z. **If L misses at most one sink, it equals d(V).** In general it equals the generic value on W_k = closure of {A ∈ S : A_{C_1}, …, A_{C_k} have a common eigenvalue}.

*Proof.* Λ_L ⊆ Z, because the columns of A_{C_i} are full columns of A (C_i is a sink) and sum to zero.

For A ∈ Z consider the linear system (dA)_v = 0, v ∉ L, for a row vector d. Its rank is at most |V∖L| − k: each A_{C_i} has a kernel vector, which extended by zero is a w_i with Aw_i = 0, supported outside L, and w_1, …, w_k are independent.

Let A⁰ ∈ Λ_L have all edge weights 1 and leaks 1 on L. There the rank is exactly |V∖L| − k. Let w be supported on V∖L with A⁰w = 0. Put P = exp(A⁰), which is ≥ 0, has column sums ≤ 1, has P_ij > 0 whenever j has a path to i, and Pw = w. Then |w| ≤ P|w|, and summing entries gives equality, P|w| = |w|. So the support of |w| is closed under following edges, and no mass is lost, so no leak can be reached from it. If the support met a vertex u outside every sink, let D be a sink reachable from u. No mass leaves D and P moves a positive amount from u into D, which contradicts P|w| = |w|. So w is supported on missed sinks, and w restricted to C_i is in ker A⁰_{C_i}, which is one-dimensional (Perron–Frobenius). So the solutions w have dimension k.

So near A⁰ on Z the system has constant rank, and its solution d = (1, …, 1) at A⁰ extends to a continuous solution d(A), with nonzero entries for A near A⁰. With D = diag d(A), column v ∉ L of DAD⁻¹ has sum (dA)_v / d_v = 0, so DAD⁻¹ ∈ Λ_L. By (S1) the rank at A is attained on Λ_L. A Euclidean neighbourhood of A⁰ in the irreducible Z is Zariski dense in Z. This proves the first claim.

By (S2) the generic rank on Z is the generic rank on {A + λI : A ∈ Z, λ ∈ ℂ}, whose closure is W_k for k ≥ 1. W_1 = S because every matrix has an eigenvalue, and for k = 0, Z = S. ∎

## 3. When is the full dimension kept? Every graph

**Theorem 1.** Let every vertex have a path to an output (section 1 reduces to this). Take A ∈ S generic. For the given L, take d generic in the space of row vectors with (dA)_v = 0 for all v ∉ L. This space depends on L. Then

d(L) = d(V) **if and only if** the map K_A → ℂ^{V∖L}, δ ↦ ((dδ)_v)_{v ∉ L}, is onto.

Equivalently: no nonzero vector w on V∖L has (d_i w_j) ∈ R_A, where (i, j) runs over the diagonal and the edges j → i.

*Proof.* The two forms are dual: w kills the image iff Σ_{i,j} d_i δ_ij w_j = 0 for all δ ∈ K_A, that is, iff the covector (d_i w_j) lies in R_A.

*Case 1: L misses a sink C.* For generic A, A_C is invertible, and (dA)_v = 0 on C reads d_C A_C = 0. So d_C = 0, (dδ)_v = 0 for v ∈ C, and the map is not onto. On the other side, C contains an output o. On Λ_L the matrix A_C is singular, so det A_{H_o} = 0 because A_{H_o} is block triangular with block A_C. On S it is not identically zero. ±det A_{H_o} is a coordinate of c, so c(Λ_L) lies in a proper closed subset of the irreducible closure of c(S). So d(L) < d(V). Both sides of the equivalence are false.

*Case 2: L meets every sink.* Let B ∈ Λ_L be generic. By Lemma 2, dim K_B = |E| + n − d(V). The column-sum map σ_B : K_B → ℂ^{V∖L}, δ ↦ (Σ_i δ_iv)_{v∉L}, has kernel K_B ∩ Λ_L. By (1)

d(L) = |E| + |L| − dim K_B + rank σ_B = d(V) − (|V∖L| − rank σ_B). (2)

So d(L) = d(V) iff σ_B is onto. Now pass to S. By the proof of Lemma 2 (k = 0) the system for d has full rank |V∖L| near A⁰, so near (A⁰, 1) the pairs (A, d) form a manifold, which lies in the irreducible variety I obtained by closing up the pairs over the open set of full rank. The map (A, d) ↦ B = DAD⁻¹ ∈ Λ_L is defined near (A⁰, 1) and is the identity on pairs (B, 1), so it is dominant from I to Λ_L. By (S1), K_B = D K_A D⁻¹, and the column sums of DδD⁻¹ are (dδ)_v / d_v. So rank σ_B is the rank of δ ↦ (dδ)_{V∖L} on K_A. ∎

**What this gives.** One generic matrix A of the full-leak model and one basis of K_A decide the question for all 2ⁿ leak sets, by linear algebra. For each L one solves (dA)_v = 0, v ∉ L, for a new generic d. No generic point of Λ_L is needed. A generic point of Λ_L need not be generic for c, but by Lemma 2 this can happen only if L misses two or more sinks, and then the dimension drops anyway.

**What it does not give.** This is a test by linear algebra at a generic matrix, not a rule that can be read from the graph. It decides whether the full dimension d(V) is kept. That is not the same as identifiability, unless |E| + |L| = d(V).

**Relation to condition (H) of the companion page.** For a set X of vertices outside L, let N[X] be X together with all vertices that X flows into directly, where all of T counts as one element. [Theorem B there](../extra-leaks-same-data/README.md#theorem-b-which-leak-sets-work) says that d(L) = d(V) if |N[X]| ≥ |X| + 1 for every nonempty X ⊆ V∖L, and that this condition (H) is also necessary in the maximal case. By Lemma 3 there, (H) means ν(L) = |T|. It is not necessary in general: τ_A ⊆ K_A, and (H) makes τ_A alone map onto ℂ^{V∖L}. If the model is not maximal, K_A is strictly larger than τ_A, and the extra directions can fill the gap. Theorem 1 covers this case too. The program `checks/count_exceptions.py` lists all models with four compartments and one output reached by all, up to relabelling, that are not maximal, and all leak sets for which (H) fails. These are 35,122 cases. The dimension is kept in 12,405 of them, and Theorem 1 picks out exactly these (ranks modulo a prime).

**Drop formula.** If L misses at most one sink, (2) holds with B ∈ Λ_L generic.

## 4. An upper bound for every graph, and the maximal case

The next lemma is an application of a classical theorem: the generic rank of a matrix with independent entries is a largest number of vertex-disjoint paths (van der Woude 1991; for the matroid side Mason 1972, Ingleton and Piff 1973). Here the entries are not independent, because column sums vanish. We give a direct proof.

**Lemma 3 (rank = linkage).** Let every vertex have a path to T. For generic A ∈ Λ_L, rank A[V∖T, V∖L] = n − |T| − |L| + ν(L).

*Proof.* *Upper bound, for any A ∈ S.* Let the rank be q. A nonzero q × q minor has a nonzero term: a set J ⊆ V∖L with |J| = q and an injective f : J → V∖T with f(v) = v or v → f(v) an edge. From each t ∈ T iterate f until a vertex outside J is reached. Since f is injective and T is not in its image, these walks do not repeat vertices and are disjoint. They end in V∖J, which is L together with n − |L| − q further vertices. So at least |T| − (n − |L| − q) of them end in L. Cut at the first vertex of L. So ν(L) ≥ |T| + |L| − n + q.

*Lower bound.* It is enough to find one matrix in the linear space Λ_L with this rank. Take ν disjoint T–L paths of minimum total length. Then each path meets T only at its start (otherwise start later) and L only at its end. A vertex of T that starts no path lies on no path, and is not in L (otherwise add it as a path). Let T' be the set of these vertices, |T'| = |T| − ν, and J = (V∖L)∖T'. For v ∈ J on a path let f(v) be the next vertex on it. For v ∈ J on no path, v ∉ T; let f(v) be the next vertex on a shortest path from v to T. Let column v ∈ J of A be e_{f(v)} − e_v, and the other columns 0. This is in Λ_L.

The columns J restricted to rows V∖T are independent. Let Σ_{v∈J} x_v (e_{f(v)} − e_v) vanish on V∖T. If v ∈ J is on no path, row v gives x_v = Σ x_u over u with f(u) = v. Such u are on no path and are one step farther from T. Going down from the largest distance, x_v = 0 for all v on no path. On a path t = v_0 → v_1 → … → v_l, row v_m (m ≥ 1, not in T) gives x_{v_{m−1}} = x_{v_m} for m < l and x_{v_{l−1}} = 0, as v_l ∈ L is not in J. So all x are 0. The rank is at least |J| = n − |L| − |T| + ν. ∎

**Theorem 2 (every graph, every L).** If every vertex has a path to T, then d(L) ≤ min(d(V), |E| + ν(L)).

*Proof.* Let A ∈ Λ_L be generic. The column sum of [ε, A] at v ∉ L is (εA)_v − ε_v(1A)_v = (εA)_v, with ε read as a row vector. So τ_A ∩ Λ_L is the set of [ε, A] with ε ∈ ℂ^{V∖T} and ε·A[V∖T, V∖L] = 0. The map ε ↦ [ε, A] is injective, as [ε, A] = 0 makes ε constant along edges and each vertex has a path to T. By Lemma 3 its dimension is |V∖T| − rank = |L| − ν(L). As τ_A ⊆ K_A, (1) gives d(L) ≤ |E| + ν(L). ∎

**Theorem 3 (maximal case).** Let every vertex have a path to an output, and d(V) = |E| + |T|. If the generic rank of dc on W_k is still d(V), then

**d(L) = |E| + ν(L).**

This is so if L misses at most one sink, and more generally under condition (∗) of Theorem 4.

*Proof.* For generic A ∈ Λ_L, Lemma 2 gives dim K_A = |E| + n − |E| − |T| = |V∖T| = dim τ_A. So K_A = τ_A, and equality holds in the proof of Theorem 2. ∎

**Corollary.** In the maximal case:

1. If G has one sink, d(L) = |E| + ν(L) for **every** L. This includes every strongly connected graph and every model with one output reached by all compartments.
2. If G has one sink, L ↦ d(L) − |E| is the rank function of a strict gammoid (the sets linked from T). In particular d(∅) = |E|, each new leak adds 0 or 1, and the drop d(V) − d(L) is |T| − ν(L).
3. If L misses at most one sink, or (∗) holds, the model is generically locally identifiable iff ν(L) = |L|, for any number of leaks. The case |L| = |T| is part 3 of [Theorem B of the companion page](../extra-leaks-same-data/README.md#theorem-b-which-leak-sets-work).

Theorem 2 also gives a necessary condition for every graph in which each vertex has a path to T: an identifiable model has ν(L) = |L|, and in particular |L| ≤ |T|.

**Remark (directed cycles).** Let G be a directed cycle. Ahmed and others (2026, Theorem 3.6, [doi:10.1137/25M1728636](https://doi.org/10.1137/25M1728636)) proved that such a model with n ≥ 3 is generically locally identifiable iff it is "leak-interlacing". Apart from an exceptional family this means: going round the cycle, the stretch after one leak up to and including the next always contains an element of T. This is the same as ν(L) = |L|:

- Suppose every stretch contains an element of T. Walk from it to the leak at the end of the stretch. These |L| paths lie in different stretches, so they are disjoint.
- Conversely, let |L| disjoint paths join T to the leaks. If |L| ≥ 2, the path to a leak cannot pass the leak before it, which lies on another path. So it starts in that leak's own stretch. If |L| ≤ 1, there is nothing to check, as T is not empty and every vertex reaches every other.

So for directed cycles the criterion is theirs. The exceptional family is In = {i}, Out = {i − 1} with two leaks, one of them at i − 1. There the full-leak model is not maximal, and Theorem 3 does not apply. (Not maximal: the only minor is, up to sign, the product of n − 1 rates, so c has at most n + 1 coordinates that are not constant, and |E| + |T| = n + 2. That every other choice of inputs and outputs is maximal is only checked, by `checks/check_cycles.py` for n = 3, 4, 5. The remark does not use it.)

## 5. Several missed sinks

Let C be a missed sink with size n_C. Call the vertices of C where edges from outside C end its *entry vertices*. If C has exactly one output o, put r_C = 1 + (number of edges from o to C) and δ_C = n_C − r_C ≥ 0.

> **(∗)** Leave out the missed sinks with at most one entry vertex. The remaining ones can be numbered C_1, …, C_m so that C_1, …, C_{m−1} have one output each, δ_1 + … + δ_i ≤ n_i − 1 for each i < m, and δ_1 + … + δ_{m−1} ≤ n_m − 1. (If m ≤ 1 there is no condition.)

**Theorem 4.** Under (∗) the generic rank of dc on W_k is d(V). So in the maximal case d(L) = |E| + ν(L).

Special cases of (∗): (i) at most one missed sink has two or more entry vertices; (ii) exactly two do, and the smaller of them (either one, if the sizes are equal) has one output (as δ ≤ n − 1); (iii) any number, if in all but one of them the only output sends an edge to every other vertex of its sink (δ = 0). A sink with one or two vertices and one output has δ = 0. **Every model with at most 4 compartments satisfies (∗)** for every L: two sinks that fail to be left out need two vertices each and a fifth vertex upstream.

*Proof.* **The spaces R'.** Let o be an output in a sink C, U = H_o∖C. Then A_{H_o} is block triangular and det(s − A_{H_o}) = p_U p_C with p_U = det(s − A_U), p_C = det(s − A_C). Let R'_A be R_A with, for each missed sink, the coefficients of d(p_U p_C) replaced by those of dp_U and of dp_C. Then R_A ⊆ R'_A, with equality when p_U and p_C are coprime, because then (a, b) ↦ a p_C + b p_U is bijective from pairs with deg a < |U|, deg b < |C| to polynomials of degree < |U| + |C|. This holds generically on S, and generically on W_k, as one may shift the diagonal of all vertices outside the missed sinks. So the generic, hence maximal, value of dim R'_A on S is d(V), and since W_k is irreducible it is enough to find **one point of W_k with dim R'_A = d(V)**. Call points of S with dim R'_A = d(V) *good*. They form an open dense set.

**Step 1: a degree bound.** Let C have one output o. Let y = (a_jo)_{j ∈ N}, N = {o} ∪ {j ∈ C : o → j}, |N| = r = r_C, and let θ be all other entries of A_C. Which rows of R'_A involve y?
- The minors for o delete column o, so they do not contain y. p_U does not either. Outputs outside C do not see C.
- p_C is affine in y: p_C = p⁰ + Σ_{j∈N} y_j m_j with p⁰, m_j depending on θ only.

So the y-columns are nonzero only in the n_C rows dp_C, where they are the coefficient vectors of the m_j. These do not depend on y. The other entries of these rows are affine in y, and all other rows do not contain y. For generic θ the m_j are linearly independent (Lemma 4a below). A row operation that does not depend on y makes the y-columns zero outside r of the rows dp_C. So dim R'_A = r + rank M(y), where M(y) has only δ = n_C − r rows that contain y, and they are affine in y. *So each minor of M(y) is a polynomial of degree ≤ δ in y.*

**Lemma 4.** Let μ_1, μ_2, … be finitely many distinct numbers. For generic θ:
(a) for any r of them the r × r matrix (m_j(μ_t)) is invertible;
(b) if r < n_C, no y makes p_C vanish at r + 1 of them.

*Proof.* (a) It is enough to find one θ for each choice of r points; relabel these μ_1, …, μ_r. Let A' be A_C without row and column o, and q = det(s − A'). Expanding, m_o = −q and m_j = −q g_j with g_j(s) = Σ_u a_ou [(s − A')⁻¹]_uj for j ≠ o. Choose for each vertex of C∖o a first edge of a shortest path to o. These form a tree. Let the tree weights be 1 and all other off-diagonal entries of θ be 0. Then g_j(s) = ∏_{v ∈ P_j} (s − a_vv)⁻¹, where P_j is the tree path from j to o without o. We show that the determinant of the rows 1 and g_j (j ∈ N∖o) at the r points is not identically zero in the a_vv, by induction on r; r = 1 is clear. Let j ∈ N∖o be deepest in the tree. Then a_jj occurs in row j only, since j ∈ P_{j'} makes j' deeper. At a_jj → μ_t row j has a pole in column t only, so the leading coefficient of the determinant is a nonzero function times the minor without row j and column t, which is not identically zero by induction. As q(μ_t) ≠ 0 generically, (a) follows.

(b) For fixed off-diagonal entries, consider the map from the diagonal entries to the coefficients of p_C. The part of top degree of its k-th component is ± the k-th elementary symmetric function, and these have only the common zero 0. So the map is finite and onto. So the diagonals for which p_C vanishes at r + 1 ≤ n_C given points have codimension r + 1. Hence the A_C with this property have codimension r + 1. Their projection to θ-space, which forgets only r coordinates, has codimension at least 1. ∎

*Use for fewer points.* Let F be a set of at most r of the numbers. Add further numbers, distinct from all others, until there are r, and apply (a) to the longer list. So for generic θ the vectors (m_j(μ))_{j∈N}, μ ∈ F, are linearly independent.

**Step 2: sinks that are not left out.** Take a generic A ∈ S. It is good. Put j_i = 1 + δ_1 + … + δ_{i−1}, so j_1 = 1 and j_{i+1} = j_i + δ_i. By (∗), j_m ≤ n_m, and j_i ≤ n_i − δ_i = r_i for i < m. Let M_m be a set of j_m eigenvalues of A_{C_m}, which are distinct. For i = m−1, …, 1 we change only the vector y of C_i, so that the point stays good and p_{C_i} vanishes on a subset M_i ⊆ M_{i+1} with |M_i| = j_i. After the last step C_1, …, C_m have the common eigenvalue in M_1.

*The step for C_i.* Write r = r_i, δ = δ_i. The numbers M_{i+1} depend on A_{C_m} only, so θ of C_i is generic with respect to them and Lemma 4 applies. The point is good for the present y. We show for e = 0, 1, …, j_i: there is a y for which the point is good and p_{C_i} vanishes at e of the numbers in M_{i+1}. For e = 0 nothing is to show. Let it hold for e < j_i, with y* and the subset F. As e ≤ r − 1, the space Y = {y : p_{C_i} = 0 on F} is affine of dimension r − e ≥ 1 by Lemma 4a. Take a minor of M(y) that shows that y* is good. On Y it is a nonzero polynomial of degree ≤ δ. For each of the |M_{i+1}| − e = j_i + δ − e ≥ δ + 1 numbers μ ∈ M_{i+1}∖F let Y_μ = {y ∈ Y : p_{C_i}(μ) = 0}.
- Each Y_μ is a hyperplane of Y, by Lemma 4a with F ∪ {μ}, which has at most r elements.
- If δ ≥ 1, they are distinct: if e + 2 ≤ r, by Lemma 4a for F ∪ {μ, μ'}. If e + 1 = r, then Y is a line and each Y_μ a point, and Y_μ = Y_μ' would be a y with p_{C_i} = 0 at r + 1 numbers, against Lemma 4b (r < n_i as δ ≥ 1).

A nonzero polynomial of degree ≤ δ cannot vanish on δ + 1 distinct hyperplanes. So on some Y_μ it is not identically zero, and a y there gives e + 1.

**Step 3: missed sinks with at most one entry vertex.** Let 𝓑 be the set of these. Write μ for the number in M_1, or any generic number if m = 0. In Step 2 the rates in and into the sinks of 𝓑 were not touched, so they are generic, and A_U and μ are generic too. For C ∈ 𝓑 we replace A_C by a generic point of the set {A_C : p_C(μ) = 0}, irreducible by Lemma 1, and keep the rates outside C and into C. We show that the point stays good.

Let R'_C be the span of the covectors of the outputs in C. It uses *upstream* variables (entries with head in U = H_o∖C, the same for all o ∈ C) and *C-variables* (entries with head in C). Let R'_{C,U} be the part of R'_C that uses upstream variables only, and π_C the projection to the C-variables. No other output uses C-variables. So if Q is the span of the covectors of all outputs outside 𝓑,

dim R'_A = dim(Q + Σ_{C∈𝓑} R'_{C,U}) + Σ_{C∈𝓑} dim π_C(R'_C). (3)

(The kernel of the projection of Q + ΣR'_C to all C-variables consists of sums q + Σ r_C with π_C(r_C) = 0, that is r_C ∈ R'_{C,U}.)

dim R'_C is unchanged: the set {(A, μ) : p_C(μ) = 0} is irreducible and projects onto S, so for generic μ a generic A with p_C(μ) = 0 is generic enough. So it remains to see that **R'_{C,U} does not change**. Then dim π_C(R'_C) = dim R'_C − dim R'_{C,U} does not change either.

By duality R'_{C,U} is the annihilator of the set 𝒫 of all δA_U that extend to a vector killed by R'_C. If no edge enters C, then U = ∅. Let x be the only entry vertex. For i ∈ In ∩ C the minor is ± p_U N_i with N_i depending on A_C only. For i ∈ In ∩ U it is ± N_ox(s) u_i(s), where N_ox is the minor of s − A_C belonging to o and x, and u_i = Σ_u a_xu adj(s − A_U)_ui does not depend on A_C. *Claim:*

𝒫 = { δA_U : δp_U = 0, and some change δa_x• of the entry rates gives δu_i = 0 for all i ∈ In ∩ U }.

This does not depend on A_C. "⊇": take δA_C = 0. "⊆": let δ be killed by R'_C. Then δp_U = 0 and δN_ox · u_i + N_ox · δu_i = 0. Here u_i ≠ 0, as shown below. N_ox is coprime to u_i: for a zero z of u_i, N_ox(z) is a nonzero polynomial in the entries of A_C (C is strongly connected) of degree ≤ n_C − 1, so it is not divisible by p_C(μ), which is irreducible of degree n_C, and does not vanish at a generic point of {p_C(μ) = 0}. (The same holds at a generic A_C.) So N_ox divides δN_ox. Let l be the distance from x to o in C. The coefficient of s^{n_C − 1 − l} in N_ox is, up to sign, the sum over all shortest paths from x to o of the product of their weights, and all higher coefficients are zero for every A_C. This sum is a nonzero polynomial of degree l ≤ n_C − 1, so it is not divisible by p_C(μ) and is not zero at a generic point of {p_C(μ) = 0}. So the degree of δN_ox is not larger than that of N_ox. So δN_ox = κ N_ox with a constant κ. It does not depend on i or on the output o: every i ∈ In ∩ U has a path to x, because each vertex of U has a path to C and x is the only entry vertex, so u_i ≠ 0 for generic rates. Therefore δu_i = −κ u_i, and one such i fixes κ for all outputs o. If In ∩ U is empty, there is nothing to show. Replacing δa_x• by δa_x• + κ a_x• gives δu_i = 0. ∎

After Steps 2 and 3 all missed sinks have the eigenvalue μ, and the point is good and in W_k. ∎

**What is open.** Models in which L misses two or more sinks and (∗) fails. Theorem 2 gives d(L) ≤ |E| + ν(L) there. We found no counterexample to equality in the maximal case, see [CONJECTURES.md](CONJECTURES.md).

**The weakest step** is Step 2 of Theorem 4. Theorems 1 and 2, and Theorem 3 for at most one missed sink, do not use it.
