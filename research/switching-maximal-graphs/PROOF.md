# Deleting a vertex from a graph with the most edges in its switching class: the proofs

This page belongs to [README.md](README.md), which has the question, the references and the status. No human expert has read it. Section 1 has the statements, Section 2 the tools, Section 3 the orders without an example, Section 4 the seven vertices, Section 5 the examples for all other orders, Section 6 the deletion of many vertices. The program [check.py](check.py) tests the statements with whole numbers, and [lean/](lean/) has a proof of the two theorems in Lean 4.

## 1. The statements

All graphs are finite and simple. *Switching* a set U of vertices in a graph G exchanges edges and non-edges between U and the other vertices. G is *s-maximal* if no graph obtained by switching has more edges. We call a vertex v of an s-maximal graph G *good* if G − v is s-maximal, and we call G *stuck* if it has at least one vertex and no good vertex.

**Theorem 1.** A stuck graph with n vertices exists exactly for n = 7, 9, 11 and for every n ≥ 13. For n = 7 the complement of the 7-cycle is the only one.

**Theorem 2.** For every k ≥ 1 there is an s-maximal graph with n = 7ᵏ vertices with this property: if a non-empty set of vertices is deleted and an s-maximal graph remains, then at least 2n/49 vertices were deleted.

## 2. The tools

For two different vertices write σ(u, v) = +1 if uv is an edge of G, and −1 if not. For a set U let

S(U) = the sum of σ(u, v) over all u in U and all v outside U.

This is the number of edges minus the number of non-edges between U and the rest. Switching U changes the number of edges by −S(U). So we have the criterion of the paper (Lemma 2.5):

**(1)** G is s-maximal if and only if S(U) ≥ 0 for every set U.

S(U) does not change if U is replaced by its complement. If h(U) is the number of non-edges between U and the rest, then S(U) = |U|(n − |U|) − 2h(U).

For a vertex v let s(v) be the sum of σ(v, u) over all other vertices u. This is 2d(v) − (n − 1), where d(v) is the degree. For a set U without v let ℓ_v(U) be the sum of σ(v, u) over u in U. In G − v the number S(U) becomes

**(2)** S′(U) = S(U) − ℓ_v(U).

Further S(U ∪ {v}) = S(U) + s(v) − 2ℓ_v(U), so 2S′(U) = S(U) + S(U ∪ {v}) − s(v). If G is s-maximal, this gives

**(3)** S′(U) ≥ −s(v)/2.

This is the calculation with which the paper proves its Theorem 3.14.

## 3. No stuck graph with 1 to 6, 8, 10 or 12 vertices

Let G be stuck. For every v there is a set U without v with S′(U) ≤ −1, so s(v) ≥ 2 by (3).

Let n be even. Then S′(U) is a sum of |U|(n − 1 − |U|) terms ±1. This number of terms is even, so S′(U) is even and S′(U) ≤ −2. Then s(v) ≥ 4. As s(v) is a sum of n − 1 terms ±1, it is odd, and s(v) ≥ 5.

So s(u) ≥ r for all u, with r = 2 if n is odd and r = 5 if n is even. Take a vertex v and a set U in G − v with S′(U) < 0. Let k = |U|. We can replace U by its complement in G − v, so we may suppose that k ≤ (n − 1)/2. For each u in U, the sum of σ(u, w) over the vertices w of G − v outside U is at least s(u) − 1 − (k − 1). So

S′(U) ≥ k(r − k).

(The proof of Proposition 3.2 in the paper counts in the same way.)

This is negative only for k ≥ r + 1. As 2k ≤ n − 1, we get n ≥ 2r + 3. So n ≥ 7 if n is odd. If n is even, then n ≥ 13, so n ≥ 14. ∎

The bound says a little more: in a stuck graph every degree is at least (n + 1)/2 for odd n and at least (n + 4)/2 for even n.

## 4. Seven vertices

Let H be the complement of G.

**The complement of the 7-cycle is stuck.** Here H is the 7-cycle. A set U with k vertices has h(U) ≤ 2k. So S(U) ≥ k(7 − k) − 4k = k(3 − k) ≥ 0 for k ≤ 3, and G is s-maximal. H − v is a path with six vertices. Let U be every second vertex of the path. Then all 5 edges of the path leave U, and S′(U) = 9 − 10 = −1.

**It is the only one.** Let G be stuck with n = 7. By Section 3, s(v) ≥ 2 for all v, so every vertex has degree at most 2 in H. Take v and a set U in G − v with S′(U) < 0 and k = |U| ≤ 3. Then k(6 − k) < 2h(U) ≤ 4k. This leaves only k = 3 and h(U) ≥ 5. So:

(∗) For each v, the graph H − v has at least 5 edges between two sets of three vertices.

H − v has six vertices with degree at most 2, so at most 6 edges.

- *Six edges.* Then all degrees in H − v are 2, and v is isolated in H. H − v is a hexagon, because two triangles have at most 4 edges between two sets. If we delete a vertex of the hexagon instead of v, only 4 edges remain. This contradicts (∗).
- *Five edges.* They all go between the two sets, so H − v has no odd cycle. It is a path with six vertices, or it has a cycle. In the second case it is a 4-cycle and one more edge ab. Then in H the vertex v can only be joined to a and b. Delete a vertex of the 4-cycle instead of v. This leaves two edges, and at most three edges on v, a, b. Of these three at most two go between two sets. That is at most 4, a contradiction to (∗).

So H − v is a path with six vertices, for every v. H has 5 + d edges, where d is the degree of v in H. So all vertices have the same degree d in H, and 7d = 2(5 + d). This gives d = 2. So v is joined to the two ends of the path, and H is a 7-cycle. ∎

## 5. Stuck graphs for all other orders

**The base graph.** Let t be 1 or 2. Take seven classes 0, 1, …, 6 with t vertices each. Two vertices are *not* adjacent in G₀ if their classes are neighbours on the 7-cycle, and adjacent otherwise. So for t = 1 this is the complement of the 7-cycle. The graph for t = 2 has 14 vertices. In it we call the vertices of class i i′ and i″.

**The signs.** Every vertex b outside class 0 gets a sign s(b):

- t = 1: s = + for 1, 2, 3 and s = − for 4, 5, 6.
- t = 2: s = + for 1′, 1″, 2′, 2″, 3′, 4′ and s = − for 3″, 4″, 5′, 5″, 6′, 6″.

The sum of all signs is 0.

**Adding pairs.** Add m pairs x₁, y₁, …, x_m, y_m. The 2m further vertices are adjacent to each other and to the vertices of class 0. Outside class 0, every x_j is adjacent to the vertices with sign +, and every y_j to the vertices with sign −. The new graph G has n = 7t + 2m vertices.

**The formula.** Let U be a set in G. Let A be its part in the base graph, and T the number of vertices of class 0 in A. Let c be the number of further vertices in U, and δ the number of x_j in U minus the number of y_j in U. Let L be the sum of the signs over A, and S₀(A) the number S for the base graph. The sums of all signs are 0, so

S(U) = S₀(A) + T(2m − c) + (t − T)c + c(2m − c) − 2δL. (4)

Put D = |δ|. Then D ≤ c. The vertices outside U have the difference −δ, so also D ≤ 2m − c. This gives T(2m − c) + (t − T)c ≥ tD and c(2m − c) ≥ D², and

S(U) ≥ S₀(A) + D² + tD − 2D|L|. (5)

**G is s-maximal** for t = 1 and all m ≥ 0, and for t = 2 and m = 0 or m ≥ 2. This needs the smallest value of S₀(A) for each |L|, over all sets A of the base graph (from check.py; Lean checks the inequalities that are used below, not the numbers themselves):

| absolute value of L | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|---|
| t = 1, smallest S₀(A) | 0 | 0 | 2 | 8 | – | – | – |
| t = 2, smallest S₀(A) | 0 | 1 | 0 | 5 | 12 | 21 | 28 |

- *t = 1.* The product (D − |L|)(D − |L| + 1) of two neighbouring whole numbers is not negative. So D² + D − 2D|L| ≥ −|L|(|L| − 1). By the table S₀(A) ≥ |L|(|L| − 1), and S(U) ≥ 0.
- *t = 2.* We have D² + 2D − 2D|L| = (D + 1 − |L|)² − (|L| − 1)². For |L| ≥ 3 the table gives S₀(A) ≥ (|L| − 1)², and S(U) ≥ 0. For |L| ≤ 1 the left side is not negative. For |L| = 2 it is D² − 2D, which is negative only for D = 1. Then c and 2m − c are at least 1 and their sum is at least 4. So c(2m − c) ≥ 3, and with (4) S(U) ≥ 0 + 2 + 3 − 4 > 0.

**No vertex b of the base graph is good.** Without the class of b, the other six classes form a path in the complement. Take every second class of this path. There are two ways to do this, and at least one of them, A, does not use class 0. Six pairs of neighbouring classes separate A from the rest, so S₀(A) = 3t · 4t − 2 · 6t² = 0. By (4) with T = c = δ = 0 also S(A) = 0. Exactly one of the three classes in A is a neighbour of the class of b. So ℓ_b(A) = 2t − t = t, and S′(A) = −t < 0 by (2).

**No x_j and no y_j is good.** The number ℓ(A) is L for x_j and −L for y_j, if A does not meet class 0. So it is enough to have two such sets A with S₀(A) = 0, one with L > 0 and one with L < 0:

- t = 1: the sets 1, 3, 5 with L = 1 and 1, 4, 6 with L = −1.
- t = 2: the classes 1, 2, 4, 6 with L = 2 and the classes 1, 3, 5, 6 with L = −2.

Each of these four sets (or its complement) consists of three classes of which no two are neighbours. So S₀(A) = 0 as above.

This gives stuck graphs for all odd n ≥ 7, for n = 14 and for all even n ≥ 18.

**Sixteen vertices.** Take the vertices 0, …, 15. Two of them are not adjacent if their difference modulo 16 is ±1, ±3 or 8. For all 2¹⁶ sets S(U) ≥ 0 (checked by check.py and by the Lean kernel). Let U be the set 1, 3, 5, 7, 10, 12, 14. Then S(U) = 1 and ℓ₀(U) = 3. So S′(U) = −2 for the vertex 0, and by rotation no vertex is good. Together with Sections 3 and 4 this proves Theorem 1. ∎

## 6. Many vertices have to be deleted

**The graphs.** In this section G₀ is not the base graph of Section 5, but a graph with one vertex. Let G_k arise from the complement of the 7-cycle, if every vertex is replaced by a copy of G_{k−1}. So G_k has seven classes with N = 7ᵏ⁻¹ vertices each. Inside a class it is G_{k−1}. Two classes are completely joined, or not joined at all if they are neighbours on the cycle.

Let some vertices be deleted, so that class i has a_i vertices left. If U contains u_i of them, then

S(U) = Σ_i S_i + Σ τ(i, j) u_i (a_j − u_j), sum over all i ≠ j. (6)

Here S_i is the number S for the part of U in class i of what is left of G_{k−1}, and τ(i, j) is −1 for neighbours on the cycle and +1 otherwise.

**G_k is s-maximal.** Use induction. Now all a_i = N, and all S_i ≥ 0. The second sum in (6) is of degree one in each u_i, because i ≠ j. So on the cube 0 ≤ u_i ≤ N it is smallest at a corner. At a corner it is N² times a value S for the complement of the 7-cycle, so it is not negative.

**Seven conditions.** Suppose that what is left is s-maximal. For a class c take all vertices that are left in the classes c + 2, c + 4, c + 6 (modulo 7) as U. Then S_i = 0 for all i, and (6) gives

Q_c = Σ τ(i, j) a_i a_j ≥ 0, sum over i in {c+2, c+4, c+6} and j in {c, c+1, c+3, c+5}. (7)

Let M be the largest a_i, e_i = M − a_i ≥ 0, and E = Σ e_i. In (7) the terms with M² cancel: there are 12 pairs, and 6 of them have the sign −. The terms with M come only from c, c+1, c+3 and c+5, and

Q_c = M Λ_c + q_c, Λ_c = e_{c+3} + e_{c+5} − e_c − e_{c+1}, q_c = Σ τ(i, j) e_i e_j ≤ E²/4.

For the last step: q_c is at most the product of the sum of e_i over the three classes and the sum over the four classes. These two sums add up to E.

By rotation we may suppose e₀ = 0. Then

E = −(Λ₀ + 2Λ₁ + 4Λ₂ + 4Λ₄ + 2Λ₅ + Λ₆).

(To check this, compare the coefficients. On the right side e₁, …, e₆ have the coefficient 1, and e₀ has the coefficient −6.) The weights have the sum 14. By (7) we have −MΛ_c ≤ q_c ≤ E²/4, so ME ≤ 14E²/4, that is 2ME ≤ 7E². So **either E = 0, or 2M ≤ 7E.**

**The induction.** We show: if R ≥ 1 vertices are deleted from G_k and an s-maximal graph is left, then 49R ≥ 2 · 7ᵏ. This is clear for k = 0. Let k ≥ 1. We have R = 7(N − M) + E.

- *E > 0.* Then 7R ≥ 49(N − M) + 7E ≥ 2(N − M) + 2M = 2N. So 49R ≥ 14N = 2 · 7ᵏ.
- *E = 0.* Then every class has lost the same number N − M ≥ 1 of vertices. Take U as all vertices that are left in the classes 2, 4, 6, together with any set Y in class 0. In (6) the second sum is 0 without Y, and a vertex of class 0 changes it by M times (−1 + 1 + 1) − (−1 + 1 + 1) = 0. So S(U) = S₀, the number S of the set Y in what is left of class 0. So S₀ ≥ 0 for all Y, and what is left of G_{k−1} in class 0 is s-maximal. By induction 49(N − M) ≥ 2N. With R = 7(N − M) we get 49R ≥ 14N = 2 · 7ᵏ. ∎

**The constant 2/49 is not the best one.** For classes of at most N vertices that are not all of the same size, a program finds that at most 17N/3 of the 7N vertices can remain, for every N ≤ 15 (check.py repeats this for N ≤ 6). So 4/21 instead of 2/49 may be true in Theorem 2. We have not proved this.
