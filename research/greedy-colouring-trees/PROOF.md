# The first two colour classes of a random greedy colouring: the proof

This page belongs to [README.md](README.md), which has the question, the references and the status. An AI session that did not write the proof has refereed it. No human expert has read it. A proof of the theorem in Lean 4 is in [lean/](lean/). Section 1 has the statement, Section 2 the recursion for any tree, Section 3 the path, Section 4 the spider with legs 1, 2, n − 4, Section 5 the sign for all n, and Section 6 remarks. The program [check.py](check.py) tests every formula with exact fractions.

## 1. The statement

The vertices of a tree T arrive in a uniformly random order. Each one gets the smallest of the colours 1, 2, 3, … that none of its earlier neighbours has. Let E₂(T) be the expected number of vertices with colour 1 or 2. P_n is the path with n vertices. S(a, b, c) is the *spider* with legs a, b, c: a centre with three paths of a, b and c vertices attached.

**Theorem.** For n ≥ 5 let D(n) = E₂(S(1, 2, n − 4)) − E₂(P_n). Then D(5) = 0, and for every n ≥ 6

D(n) − D(n − 1) = (−1)ⁿ [ R(n) − 2(n² − 5n + 8) 2ⁿ ] / (8 · n!), with R(n) = n⁴ + 2n³ − 5n² − 22n + 56. (1)

So D(6) = −1/18, D(7) = 9/560, D(8) = −163/8064, D(9) = −293/40320, D(10) = −13267/1209600. Further, **D(n) < 0 for n = 6 and for every n ≥ 8**, and D(n) tends to 81/(8e) − 5/e² − 367/120 = −0.0102304….

For n = 7 another spider is better than the path: E₂(S(2, 2, 2)) = 1779/280 and E₂(P_7) = 383/60. The difference is −5/168.

**Corollary.** For every n ≥ 6 the path does not have the smallest expected number of vertices in the first two colour classes among all trees with n vertices.

## 2. The recursion

Give each vertex an independent arrival time, uniform in [0, 1]. This gives a uniformly random order.

Let c be a neighbour of v. Remove the edge between c and v, and keep the part that contains c. Colour only this part. Let A(t) be the probability that c has arrived before time t and has colour 1, and B(t) the same for colour 2. We call (A, B) the *arm* of v at c. As long as v has not arrived, what happens in this part does not depend on the rest of the tree. No vertex of the part has looked at v so far. The parts at different neighbours of v are independent, because they have no vertex in common and the arrival times are independent. They are also independent of the arrival time of v.

Suppose that v arrives at time t, and that its arms are (A_1, B_1), …, (A_k, B_k). Then v gets colour 1 if no neighbour has colour 1. It gets colour 2 if some neighbour has colour 1 and none has colour 2. So the probabilities are

a(t) = ∏(1 − A_i), b(t) = ∏(1 − B_i) − ∏(1 − A_i − B_i). (2)

If v itself is seen from one more neighbour w, then the arm of w at v is (∫₀ᵗ a, ∫₀ᵗ b), where the products run over the neighbours of v other than w. So all arms can be computed, beginning at the leaves. Two cases are used all the time:

- *One neighbour:* a = 1 − A and b = A.
- *Two neighbours:* v gets colour 3 if the neighbours have the colours 1 and 2, in one of the two ways. This has the probability A_1 B_2 + A_2 B_1. No higher colour is possible.

Let Q(T) be the expected number of vertices with colour 3 or more. Then E₂(T) = n − Q(T), and Q(T) is the sum over all vertices of the integral from 0 to 1 of 1 − a − b.

## 3. The path

Write u_k = tᵏ/k! and s_k = (−1)ᵏ u_k. Let (A_k, B_k) be the arm that is a path with k vertices, seen from a neighbour of its end. A_0 = B_0 = 0. By the case of one neighbour, A_k = ∫₀ᵗ (1 − A_{k−1}) and B_k = ∫₀ᵗ A_{k−1}. By induction, for k ≥ 1,

A_k = −(s_1 + s_2 + … + s_k), B_k = t − A_k = s_2 + … + s_k. (3)

So A_k − A_{k−1} = −s_k for k ≥ 1, and B_k − B_{k−1} = s_k for k ≥ 2, but B_1 − B_0 = 0.

A vertex of P_n with i vertices on one side and n − 1 − i on the other has colour 3 with probability ∫₀¹ (A_i B_{n−1−i} + A_{n−1−i} B_i) dt. For the two ends this is 0.

## 4. The spider S(1, 2, n − 4)

Put m = n − 4 ≥ 1. We compare the spider with P_n, vertex by vertex. The m vertices of the long leg are compared with the first m vertices of the path. Then −D(n) = Q(S) − Q(P_n) = T_1 + T_2 + T_3 − T_4, with

- T_1: the vertices of the long leg, spider minus path;
- T_2: the centre;
- T_3: the vertex in the middle of the leg with two vertices. The two leaves of the short legs never get colour 3;
- T_4: the last four vertices of the path.

**The long leg.** Take a vertex with i vertices beyond it and j vertices between it and the centre, i + j = m − 1. Its outer arm is (A_i, B_i). Let (A'_j, B'_j) be its inner arm. For j = 0 this is the centre with the legs 1 and 2. As A_1 = t, B_1 = 0, A_2 = u_1 − u_2, B_2 = u_2, formula (2) gives

A'_0 = ∫₀ᵗ (1 − t)(1 − t + t²/2) = t − t² + t³/2 − t⁴/8, B'_0 = ∫₀ᵗ [(1 − t²/2) − (1 − t)²] = t² − t³/2.

In the path the inner arm of the same vertex is (A_{j+4}, B_{j+4}). Put d_j = A'_j − A_{j+4}. Then d_0 = −u_2 + 2u_3 − 2u_4 and B'_0 − B_4 = u_2 − 2u_3 − u_4 = −d_0 − 3u_4. For j ≥ 1 there is one neighbour on the inner side. So A'_j = ∫₀ᵗ (1 − A'_{j−1}) and B'_j = ∫₀ᵗ A'_{j−1} = t − A'_j. Hence B'_j − B_{j+4} = −d_j for j ≥ 1, and d_j = −∫₀ᵗ d_{j−1}, that is

d_j = (−1)ʲ (−u_{j+2} + 2u_{j+3} − 2u_{j+4}) for all j ≥ 0. (4)

So the vertex contributes ∫ d_j (B_i − A_i), and for j = 0 there is one more term −3∫ u_4 A_{m−1}. With X_i = B_i − A_i,

T_1 = Σ_{j=0}^{m−1} ∫₀¹ d_j X_{m−1−j} dt − 3 ∫₀¹ u_4 A_{m−1} dt.

**The other vertices.** By (2), since A_k + B_k = t for k ≥ 1,

T_2 = ∫₀¹ ( 1 − (1 − t)(1 − t + t²/2)(1 − A_m) − (1 − t²/2)(1 − B_m) + (1 − t)³ ) dt.

The middle vertex of the leg with two vertices has the arm (t, 0) at the leaf. Its arm at the centre has colour 2 with probability ∫₀ᵗ [(1 − B_m) − (1 − x)²] dx. So

T_3 = ∫₀¹ t ∫₀ᵗ [ 1 − B_m(x) − (1 − x)² ] dx dt.

Finally T_4 = Σ_{r=1}^{3} ∫₀¹ (A_r B_{m+3−r} + A_{m+3−r} B_r) dt.

**The step from n − 1 to n.** Let n ≥ 6, so m ≥ 2. Write ΔT for the value for m minus the value for m − 1. By (3), X_0 = 0, X_1 − X_0 = s_1, X_i − X_{i−1} = 2s_i for i ≥ 2, and ∫₀ᵗ s_m = −s_{m+1}. So, all integrals from 0 to 1,

- ΔT_1 = 2 Σ_{i=2}^{m−1} ∫ d_{m−1−i} s_i + ∫ d_{m−2} s_1 + 3 ∫ u_4 s_{m−1};
- ΔT_2 = ∫ s_m [ (1 − t²/2) − (1 − t)(1 − t + t²/2) ] = ∫ s_m (2u_1 − 4u_2 + 3u_3);
- ΔT_3 = ∫ u_1 s_{m+1};
- ΔT_4 = Σ_{r=1}^{3} ∫ (A_r − B_r) s_{m+3−r}, with A_1 − B_1 = u_1, A_2 − B_2 = u_1 − 2u_2, A_3 − B_3 = u_1 − 2u_2 + 2u_3.

Now u_a u_b = C(a + b, a) u_{a+b} and ∫₀¹ u_k = 1/(k + 1)!. So each product is a binomial coefficient over a factorial. We take out the factor (−1)ⁿ/n!. Then the pieces are:

| piece | value times (−1)ⁿ n! |
|---|---|
| sum in ΔT_1 | 2n(n−1) Σ₃ − 4n Σ₂ + 4 Σ₁ |
| ∫ d_{m−2} s_1 | (n−3)n(n−1) − 2(n−2)n + 2(n−1) |
| 3 ∫ u_4 s_{m−1} | −3 C(n−1, 4) |
| ΔT_2 | 2(n−3)n(n−1) − 4 C(n−2, 2) n + 3 C(n−1, 3) |
| ΔT_3 | −(n−2)n |
| ΔT_4 | (n−1) − (n−2)n + 2 C(n−1, 2) + (n−3)n(n−1) − 2 C(n−2, 2) n + 2 C(n−1, 3) |

Here Σ_k is the sum of C(n − k, i) over i = 2, …, n − 5. For n = 6 it is empty. A full sum of binomial coefficients is a power of 2. We take away the terms with i = 0, 1 and those with i ≥ n − 4. For n ≥ 6 no term is taken away twice, so

- Σ₃ = 2ⁿ⁻³ − 2(n−2),
- Σ₂ = 2ⁿ⁻² − 2(n−1) − C(n−2, 2),
- Σ₁ = 2ⁿ⁻¹ − 2n − C(n−1, 2) − C(n−1, 3).

The powers of 2 occur only in the first row. They give 2ⁿ [n(n−1)/4 − n + 2] = 2ⁿ (n² − 5n + 8)/4. All other terms together are a polynomial in n of degree at most 4. It equals −R(n)/8. (Expand it, or compare the values at five points. The program compares 55 values.) As D = −(T_1 + T_2 + T_3 − T_4), this is (1).

**The start.** Let n = 5, so m = 1. Then T_1 = 0, T_2 = ∫₀¹ (t³ − t⁴/2) dt = 3/20 and T_3 = ∫₀¹ t (t² − t³/3) dt = 11/60. For the path, T_4 = 2∫₀¹ A_1 B_3 dt + 2∫₀¹ A_2 B_2 dt = 11/60 + 3/20. So D(5) = 0, and both trees have E₂ = 5 − 1/3 = 14/3. The values up to D(10) follow from (1).

**The case n = 7.** In S(2, 2, 2) all three arms of the centre are (A_2, B_2). By (2), the centre has colour 3 or more with probability

1 − (1 − A_2)³ − (1 − B_2)³ + (1 − t)³ = 3t³ − 3t⁴ + 3t⁵/4 at time t. The integral is 11/40.

For the middle vertex of a leg it is

t ∫₀ᵗ [(1 − B_2(x))² − (1 − x)²] dx = t³ − 2t⁴/3 + t⁶/20. The integral is 13/105.

So Q(S(2, 2, 2)) = 11/40 + 3 · 13/105 = 181/280. By Section 3, the seven vertices of P_7 have the values 0, 491/5040, 733/5040, 11/84, 733/5040, 491/5040, 0, and Q(P_7) = 37/60. So E₂ is 7 − 181/280 = 1779/280 for the spider and 7 − 37/60 = 383/60 for the path. The difference is −5/168.

## 5. The sign, and the limit

D(6), D(8), D(9) and D(10) are negative, see Section 1. Let δ_k be the right side of (1) for n = k. For k ≥ 11 we have 2k³ ≤ k⁴, 56 ≤ 5k² and k² ≤ 2ᵏ, so R(k) ≤ 2k⁴ ≤ 2k²·2ᵏ. Also k⁴ > 5k² + 22k, so R(k) > 0. And 0 < 2(k² − 5k + 8)2ᵏ ≤ 2k²·2ᵏ. So the two parts of the bracket lie between 0 and 2k²·2ᵏ, and

|δ_k| ≤ g_k, g_k = k² 2ᵏ/(4 · k!).

Here g_{k+1}/g_k = ((k + 1)/k)² · 2/(k + 1) < 1/5 for k ≥ 11. So for every n ≥ 11

|D(n) − D(10)| ≤ g_11 (1 + 1/5 + 1/25 + …) = (5/4) g_11 < 1/500.

As D(10) < −1/100, we get D(n) < 0 for all n ≥ 11.

**The limit.** Write k_(j) = k(k−1)…(k−j+1). The sum of k_(j) xᵏ/k! over all k ≥ 0 is xʲ eˣ. We have R(k) = k_(4) + 8k_(3) + 8k_(2) − 24k + 56 and k² − 5k + 8 = k_(2) − 4k + 8. With x = −1 for the first part and x = −2 for the second part, the sum of δ_k over all k ≥ 0 is

(1 − 8 + 8 + 24 + 56)/(8e) − 2(4 + 8 + 8)/(8e²) = 81/(8e) − 5/e².

The terms for k = 0, …, 5 have the sum 367/120. As D(5) = 0, the limit of D(n) is 81/(8e) − 5/e² − 367/120. ∎

## 6. Remarks

- **A check without integrals.** For n = 6 the theorem is a statement about 720 orders. The path gives 3970 coloured vertices with colour 1 or 2 in all orders together, and the spider gives 3930. The file [Six.lean](Six.lean) lets Lean 4 count both.
- **The ratio per vertex.** For the path, Q(P_n)/n tends to 2∫₀¹ (1 − e⁻ᵗ)(t − 1 + e⁻ᵗ) dt = e⁻². So E₂(P_n)/n tends to 1 − e⁻² = 0.8646…. By the theorem, the same is true for the spider. The theorem is about a constant difference, not about this ratio.
- **What is only computed.** The best tree for each n ≤ 16, by the exact recursion for all trees. Whether some family of trees has a ratio below 1 − e⁻² in the limit is open here. See the README.
