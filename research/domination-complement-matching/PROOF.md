# Domination numbers of a graph and its complement, and the matching number: the proof

This page belongs to [README.md](README.md), which has the question, the references and the status. No human expert has read it. The inequalities μ(G) ≥ pq (Theorem 1) and n ≥ 2pq (the first half of Theorem 2) are also proved in Lean 4, see [lean/](lean/). The sharper bound n ≥ 2pq + 2 and Theorem 3 are not in Lean. Section 1 has the statements, Section 2 the tools, Section 3 the number of vertices, Section 4 the matching, Section 5 the case of equality.

## 1. The statements

G is a finite graph with n ≥ 1 vertices, and H is its complement. γ(G) is the domination number, and μ(G) is the matching number. A vertex dominates itself and its neighbours. Put

p = γ(G) − 1 and q = γ(H) − 1.

**Theorem 1.** μ(G) ≥ pq.

**Theorem 2.** n ≥ 2pq. More exactly, if p, q ≥ 1, then n ≥ 2pq + 2, with one exception: the 3 × 3 rook graph, where p = q = 2 and n = 9.

**Theorem 3.** Equality μ(G) = pq holds only for graphs without edges and for the 3 × 3 rook graph.

If p = 0 or q = 0, then pq = 0. So Theorems 1 and 2 are clear, and equality in Theorem 1 means that G has no edge. **From now on p, q ≥ 1.**

No p vertices dominate G. So for any p or fewer vertices some other vertex is not adjacent to any of them. The same is true for q and H. In other words:

- **(P)** any set of at most p vertices has a common neighbour in H;
- **(Q)** any set of at most q vertices has a common neighbour in G.

In particular neither graph has an isolated vertex. If G and H change places, p and q change places too.

## 2. Tools

**Lemma 1.** Every vertex has at least (q − 1)p + 1 neighbours in G and at least (p − 1)q + 1 neighbours in H. If q ≥ 2, any two vertices have at least (q − 2)p + 1 common neighbours in G. If p ≥ 2, any two vertices have at least (p − 2)q + 1 common neighbours in H.

*Proof.* Let X be a set of vertices and j ≥ 0. Suppose that any j or fewer vertices have a common G-neighbour that lies in X. We show |X| ≥ jp + 1 by induction on j. For j = 0, X is not empty. Let j ≥ 1. Take T ⊆ X with |T| = min(p, |X|). By (P) some vertex w is not adjacent in G to any vertex of T. Let X′ be the set of G-neighbours of w in X. Any j − 1 vertices together with w have a common neighbour in X, and it lies in X′. So |X′| ≥ (j − 1)p + 1. As X′ and T are disjoint, X is larger than T. So |T| = p and |X| ≥ jp + 1.

By (Q) this can be used for the set of G-neighbours of one vertex, with j = q − 1, and for the set of common G-neighbours of two vertices, with j = q − 2. The other half follows by exchanging G and H. ∎

**Lemma 2 (Ore).** A set U of vertices in which every vertex has a neighbour in U contains a set D with |D| ≤ |U|/2 that dominates U. The proof shows more: if D is a smallest set in U that dominates U, then U∖D also dominates U.

*Proof.* Let D be as in the last sentence and u ∈ D. If u had no neighbour in U∖D, it would have one in D, and D∖{u} would still dominate U. ∎

**Lemma 3 (Jaeger and Payan, 1972).** γ(G)γ(H) ≤ n for every graph.

*Proof.* Let a = γ(G). Divide the vertices into a classes such that each class has a *centre*, that is a vertex of the class which dominates the whole class. Choose such a partition with as many centres in total as possible (a class can have several). Suppose that some class A has fewer than γ(H) vertices. Then A does not dominate H. So some w outside A is adjacent in G to all vertices of A. Let w be in the class B. If w is a centre of B, then w dominates A ∪ B, and a − 1 vertices dominate G. This is impossible. If w is not a centre of B, move it to A. The centres of A stay centres, w becomes one, and B loses none. This contradicts the choice. ∎

**The Tutte–Berge theorem.** μ(G) is the smallest value of (n + |S| − o(S))/2 over all sets S of vertices. Here o(S) is the number of components with an odd number of vertices in G − S.

Take a set S with the smallest value, and let c₁, c₂, … be the sizes of the components of G − S. Put r = Σ ⌊cᵢ/2⌋. Then n = |S| + 2r + o(S), so

μ(G) = |S| + r. (1)

Let I be the set of the vertices that are components of G − S by themselves. All neighbours of a vertex of I are in S. The other components are called *large*. By Lemma 2, a set D with at most r vertices dominates all large components together.

## 3. The number of vertices

We prove Theorem 2. Suppose that n ≤ 2pq + 1.

**p = 1 or q = 1.** By Lemma 3, n ≥ (p + 1)(q + 1) = 2pq + 2. This is a contradiction.

**p, q ≥ 3.** Put N = n − 1 ≤ 2pq. Let x be the smallest degree in G and y the smallest degree in H. So the largest degree in G is N − y. Let v be a vertex with x neighbours in G. Count the pairs (u, w) in which u ≠ v and w is a common G-neighbour of u and v. By Lemma 1 there are at least AN of them, with A = (q − 2)p + 1. On the other hand there are x choices for w, and then at most N − y − 1 for u. The same can be done in H, with B = (p − 2)q + 1. So

x(N − y − 1) ≥ AN and y(N − x − 1) ≥ BN. (2)

In particular x(N − y) > AN and (N − x)y > BN. By the Cauchy–Schwarz inequality, √(x(N − y)) + √((N − x)y) ≤ N. So √A + √B < √N, and A + B + 2√(AB) < N ≤ 2pq. As A + B = 2pq − 2p − 2q + 2, this gives AB < (p + q − 1)². With p = 3 + i and q = 3 + j,

AB − (p + q − 1)² = −9 + 6i + 6j + 2i² + 2j² + 16ij + 4ij(i + j) + i²j².

This is positive if i + j ≥ 2. So {p, q} is {3, 3} or {3, 4}. The degrees of a vertex in G and in H add up to N, so x + y ≤ N.

- *{3, 4}.* By symmetry p = 3 and q = 4. Then A = 7, B = 5, x ≥ 10, y ≥ 9, and 19 ≤ N ≤ 24 by Lemma 3. By (2), x ≥ 7N/(N − 10), because y ≥ 9. This is at least 12. Hence y ≥ 5N/(N − 13), which is at least 11. Once more x ≥ 7N/(N − 12) ≥ 14, and then y ≥ 5N/(N − 15) ≥ 13. So x + y > N, a contradiction. (All these fractions grow when N gets smaller, so N = 24 is the worst case.)
- *{3, 3}.* Here A = B = 4, x, y ≥ 7 and 15 ≤ N ≤ 18. If N ≤ 17, then (2) and x + y ≤ N have no solution: from x ≥ 7 we get y ≥ 4N/(N − 8) > 7, so y ≥ 8, in the same way x ≥ 8, then y ≥ 4N/(N − 9) ≥ 68/8 and so y ≥ 9, and also x ≥ 9. But x + y ≤ 17. Let N = 18, so n = 19. Now y ≥ 72/10, so x, y ≥ 8. If x ≥ 9, then y ≥ 72/8 = 9, so x = y = 9, and all degrees are 9. This is impossible with 19 vertices. So x = 8, and in the same way y = 8. Now (2) holds with equality for every vertex v of degree 8. So all G-neighbours of a vertex with G-degree 8 have the largest G-degree 10, that is H-degree 8. All H-neighbours of a vertex with H-degree 8 have the H-degree 10, that is G-degree 8. Let a, b, c be the numbers of vertices with G-degree 8, 10, 9. Two vertices with G-degree 8 are not adjacent in G. Two vertices with G-degree 10 are adjacent in G. A vertex with G-degree 9 is adjacent in G to none of the first kind and to all of the second kind. Count the G-edges between the first and the second kind: 8a = b(10 − (b − 1) − c). With m = b + c and a = 19 − m this gives 8(19 − m) = b(11 − m) ≤ m(11 − m) for m ≤ 11, so m² − 19m + 152 ≤ 0. But the discriminant 361 − 608 is negative. For m > 11 the right side b(11 − m) is not positive, but a = 19 − m is positive because x = 8 occurs. This is a contradiction.

**p = 2 or q = 2.** By symmetry let p = 2. By (P) any two vertices have a common neighbour in H. We cover H step by step. For a set Z of vertices let R(Z) be the set of the vertices that Z does not dominate in H. By the definition of q, R(Z) is not empty if |Z| ≤ q. So we have a contradiction if q vertices dominate H. Let y be the smallest degree in H, and g = n − 1 − y. By Lemma 1, y ≥ q + 1. The first vertex can be a vertex of largest degree Δ in H, and it leaves r₁ = n − 1 − Δ ≤ g vertices. If r vertices are left, there are two ways to go on:

- (a) Some vertex leaves at most rg/n of them. For each of the r vertices is dominated in H by at least y + 1 vertices. So on average a vertex dominates r(y + 1)/n of them.
- (b) Some vertex leaves at most r − 2, because any two vertices have a common neighbour in H.

If at most 2(q − j) are left after j steps, (b) leads to a contradiction. By Lemma 3, n ≥ 3q + 3. For q = 2 this gives n = 9 and γ(G) = γ(H) = 3, and the search over all graphs with nine vertices ([small_graphs.cpp](small_graphs.cpp)) finds only the 3 × 3 rook graph. This is the exception.

*q ≥ 9.* Here g ≤ n − q − 2 ≤ 3n/4, because n ≤ 4q + 1. Also r₁ ≤ 3q − 1. After three steps (a), at most 27(3q − 1)/64 are left, that is at most 2q − 8. (For q ≥ 11 this is clear. For q = 9 and 10 round down after each step: 26, 19, 14, 10 and 29, 21, 15, 11.) Four steps are done, so (b) finishes.

*3 ≤ q ≤ 8.* The program goes through all n from 3q + 3 to 4q + 1 with the two rules, for y = Δ = q + 1. The number left grows with g and with r₁, so this is the worst case. Only seven pairs (q, n) remain: (3, 12), (3, 13), (4, 15), (4, 16), (4, 17), (5, 20), (5, 21).

- *(4, 15).* If Δ ≥ 6, the numbers are 8, 4, 2, 0 after 1, 2, 3, 4 steps. If Δ = 5, all degrees in H are 5, which is impossible with 15 vertices.
- *(3, 12), y ≥ 5.* If Δ ≥ 6, the numbers are 5, 2, 0. Let all degrees be 5. The first vertex v leaves six vertices. Each of them is dominated by six vertices, which gives 36 pairs. A neighbour x of v dominates at most three of the six, because v, x and a common neighbour of the two are not among them. The five neighbours give at most 15, and v gives none. So the six vertices themselves give at least 21, and one of them dominates at least four of the six. Then the numbers are 6, 2, 0.
- *(3, 13), y ≥ 5.* If Δ ≥ 7, the numbers are 5, 2, 0. If Δ = 5, all 13 degrees are 5, impossible. Let Δ = 6 and let v have degree 6 in H, so its degree in G is 6. The smallest degree in G is 13 − 1 − 6 = 6 and the largest is at most 7, because y ≥ 5. In G two vertices have at least three common neighbours. As in (2), the G-neighbours of v give at most 6·(7 − 1) = 36 = 3·12 pairs. So all of them have degree 7 in G and 5 in H. These are the six vertices that v leaves, and each is dominated in H by six vertices, 36 pairs in all. If a vertex dominates four of them, we finish as before. Otherwise the six neighbours of v and the six vertices themselves give at most 3 each. So each gives exactly 3. Then H has degree 2 at every vertex inside the set of the six. So this part of H is a hexagon or two triangles. In both cases two vertices dominate it, and with v there are only three.
- *(5, 20).* As g ≤ 13 and r₁ ≤ 13, step (a) leaves at most 8 after two steps. Each of the eight is dominated by at least seven vertices, 56 pairs. The two chosen vertices give none. The other 18 cannot all give at most 3. So some vertex leaves at most four, and (b) finishes: 13, 8, 4, 2, 0. If fewer than 8 are left, it is only easier: 7 becomes at most 4 by (a).
- *(5, 21).* Here g ≤ 14. If Δ ≥ 7, then r₁ ≤ 13, and at most 8 are left after two steps. If Δ = 6, all degrees are 6 and r₁ = 14. The 14 vertices are dominated by seven vertices each, 98 pairs. A neighbour of v gives at most 4, by the same argument as above, so the neighbours give at most 24. The 14 vertices themselves give at least 74, so one of them gives at least 6. Again at most 8 are left. If 7 or fewer are left, (a) leaves at most 4, and (b) finishes. So let W be the set of the eight vertices that are left.
  For a vertex z let A(z) be the set of the vertices of W that z dominates. If |A(z)| ≥ 4 for some z, at most four are left, and (b) finishes. So |A(z)| ≤ 3 for all z. If two sets A(z) with three elements are disjoint, then after these two steps two vertices are left, and one more step finishes. So any two of these *triples* meet. Let σ be the sum of all |A(z)|. Each vertex of W is in at least seven sets, so σ ≥ 56. The two chosen vertices have A(z) = ∅. Let t be the number of the z with a triple. From the other 19 vertices we get σ ≤ 3t + 2(19 − t), so t ≥ 18. There are two cases: σ = 56 and t = 18, or σ = 57 and t = 19. (If t = 19, then σ = 57.)
  Let T be the triple of z₀. Each element of W is in at least seven sets, so the elements of T are in at most 21 + (σ − 56) sets, counted together. The set T itself counts three times, and each other triple at least once. So the *excess* is at most 21 + (σ − 56) − 3 − (t − 1) ≤ 1. Here the excess is the sum of |A(z) ∩ T| − 1 over the other triples and of |A(z) ∩ T| over the sets that are not triples. For a pair e ⊂ W let c(e) be the number of sets A(z) that contain e. The sum of c(e) − 1 over the three pairs e ⊂ T is at most the excess: a set A(z) other than T that contains just one pair of T adds 1 to the sum and at least 1 to the excess, and a further copy of T would make the excess 2. So this sum is at most 1 for each triple, and at most 19 for all triples together. On the other hand every pair of W is in some A(z), by (P). The sets have at least 3·18 + 1 = 55 pairs in all, and W has 28. So the sum of c(e) − 1 over all e ⊂ W is at least 27. A pair with c(e) ≥ 2 is in a triple, because at most one set with two elements exists. So the sum over all triples is at least 27, a contradiction.
- *(3, 12), (3, 13), (4, 16), (4, 17), y = q + 1.* These four cases are done by computer. Let v have q + 1 neighbours in H, and let M be the set of these. By (P), M dominates H, and every vertex of M has a neighbour in M. No q vertices dominate H. So for each x ∈ M some vertex w(x) is dominated by x and by no other vertex of M. It is neither v nor in M. So H contains the known part v, M, w(x) on 2q + 3 vertices, and there are at most six further vertices. The program [equality_sat.py](equality_sat.py) writes this and (P) and (Q) as a formula of propositional logic. Two SAT solvers (CaDiCaL and Glucose) find that it cannot be satisfied. The referee session repeated this with another encoding, in which q + 1 need not be the smallest degree. It checked the proofs of the solver (format LRAT) with a separate program. These files are not on this page.
- *(4, 16) and (4, 17), y ≥ 6.* The numbers are 9, 5, 2, 0 and 10, 5, 2, 0.

This proves Theorem 2. For the weaker n ≥ 2pq no SAT solver and no search is needed. In that case only (4, 15) remains, and the {3, 3} case ends before N = 18. ∎

## 4. The matching

We prove Theorem 1, and that equality holds only in one more case, which is treated in Section 5. Use S, r, I and D from Section 2. So μ(G) = |S| + r.

**Case 1: I is not empty.** Let x ∈ I. All neighbours of x are in S. By Lemma 1, |S| ≥ (q − 1)p + 1. If r ≥ p, then |S| + r > pq. Let r ≤ p − 1.

*Claim: some y ∈ I has at least p − 1 − r non-neighbours in S.* Suppose not. Then x has fewer than p − 1 − r. Take a set T with (S without the neighbours of x) ⊆ T ⊆ S and |T| = min(p − 1 − r, |S|). The set T ∪ {x} ∪ D has at most p vertices. It dominates S, because x or T does. It dominates the large components, because D does. And it dominates I: a vertex w ∈ I has fewer than p − 1 − r non-neighbours in S and at least one neighbour in S, so T contains a neighbour of w. So p vertices dominate G. This is a contradiction.

Lemma 1 for this y gives |S| ≥ (q − 1)p + 1 + (p − 1 − r) = pq − r. So μ(G) ≥ pq.

**Case 2: I is empty and o(S) ≥ |S| + 2.** *Let q = 1.* Then S ∪ D dominates G. So μ(G) = |S| + r ≥ γ(G) = p + 1 > pq. *Let q ≥ 2.* There are at least two components. A vertex u outside S has a common neighbour with a vertex of another component, and it lies in S. So S dominates G and |S| ≥ p + 1. Let C be a smallest component of odd size, |C| = 2e + 1. Then e ≥ 1. All neighbours of a vertex of C are in S ∪ C, so |S| + 2e ≥ (q − 1)p + 1. As r ≥ e·o(S) ≥ e(|S| + 2),

μ(G) ≥ |S| + e(|S| + 2) = (|S| + 2e) + e|S| ≥ (q − 1)p + 1 + p + 1 > pq.

**Case 3: o(S) ≤ |S| + 1.** Then μ(G) ≥ (n − 1)/2. By Theorem 2, n ≥ 2pq + 2 or G is the 3 × 3 rook graph. In the first case μ(G) > pq, because μ(G) is an integer. The rook graph has nine vertices and a matching with four edges, and pq = 4. This is equality.

This proves Theorem 1. For the inequality alone, n ≥ 2pq is enough in Case 3: μ(G) ≥ (n − 1)/2 ≥ pq − 1/2. ∎

## 5. Equality

It remains to show that equality is impossible in Case 1. Suppose that μ(G) = pq and I ≠ ∅. Choose S with the smallest value in the Tutte–Berge theorem and, among these, with as many vertices as possible.

*Every component C of G − S is then odd, and C − z has a perfect matching for every z ∈ C* (this is well known). For if C is even, add one of its vertices to S. The number of odd components grows by at least 1, so the value stays the smallest. If C is odd and C − z has no perfect matching, Tutte's theorem gives a set S′ ⊂ C − z such that C − z − S′ has at least |S′| + 2 odd components. Then S ∪ {z} ∪ S′ has |S′| + 1 more vertices and at least |S′| + 1 more odd components. Both contradict the choice of S.

By Case 1 the following holds. Always r ≤ p − 1 and |S| = pq − r. Every vertex of I has at most p − 1 − r non-neighbours in S, by Lemma 1. Some x₀ ∈ I has exactly so many. Let T₀ be the set of these, |T₀| = p − 1 − r. So **every set of p − r vertices of S dominates I**, and T₀ ∪ {x₀} dominates S.

**p = 1.** Then r = 0, |S| = q, and every vertex of I is adjacent to all of S. The vertices are S ∪ I. Let s ∈ S and x ∈ I. By (Q) the q vertices of (S∖{s}) ∪ {x} have a common neighbour. It is a neighbour of x, so it is in S, and it is s. So any two vertices of S are adjacent. Then one vertex of S dominates G, against γ(G) = 2.

**q = 1.** Then |S| + r = p. As G has no isolated vertex, S dominates I. So S ∪ D dominates G with p vertices, a contradiction. **From now on p, q ≥ 2.**

(3) *Any q − 1 vertices of S have a common neighbour in S.* For these vertices and x₀ have a common neighbour. So the complement of the graph G[S] has a domination number of at least q.

**r ≤ 1.** Let T be a set of p − r vertices of S. Then T ∪ D has at most p vertices and dominates I and the large components. So it does not dominate S. So γ(G[S]) ≥ p − r + 1. By (3) and Lemma 3, |S| ≥ (p − r + 1)q. For r = 0 this is pq + q, for r = 1 it is pq. But |S| = pq − r. This is a contradiction.

**r ≥ 2.** So p ≥ 3. Let C be a large component with 2e + 1 vertices.

(4) *The domination number of C is e, and every vertex of C has at most e + 1 neighbours in C.* By Lemma 2 the domination number is at most e. If it were smaller, we could choose D with r − 1 vertices. Let s ∈ S∖T₀. Then T₀ ∪ {x₀, s} ∪ D has p vertices. It dominates S and the large components, and T₀ ∪ {s} dominates I. This is a contradiction. If a vertex z of C has d neighbours in C, then z and the 2e − d vertices of C that z does not dominate, together dominate C. So e ≤ 2e + 1 − d.

(5) *A vertex y ∈ C with d neighbours in C has at most p − 1 − r + d non-neighbours in S.* This follows from Lemma 1 and |S| = pq − r. By (4) and e ≤ r this is at most p.

**r ≥ 2 and q ≥ 3.** S∖T₀ has pq − r − (p − 1 − r) = (q − 1)p + 1 ≥ 2p + 1 vertices. By (5) each vertex of a large component is adjacent to more than half of them. The large components have at most 3r vertices in all. Choose r vertices of S∖T₀ one after the other, each time one that dominates more than half of the vertices still left. The number left goes from 3r to 0: for r = 2 it is 6, 2, 0, for r = 3 it is 9, 4, 1, 0, and for r ≥ 4 we have 3r < 2ʳ. Let A be the set of the chosen vertices. Then T₀ ∪ {x₀} ∪ A has at most p vertices. It dominates S and the large components. It also dominates I: we can add vertices of S∖T₀ to A until |A| = r, and p − 1 vertices of S dominate I. This is a contradiction.

**r ≥ 2 and q = 2.** Now |S| = 2p − r. By (3) the graph G[S] has no isolated vertex. Let A ⊆ S be a smallest set that dominates S. By Lemma 2, |A| ≤ p − ⌈r/2⌉, and S∖A also dominates S.

Let A′ ⊂ S be a set with p vertices that contains A or contains S∖A. (Such a set exists for A. For S∖A see below.) It dominates S and I. So it does not dominate some vertex y of a large component C with 2e + 1 vertices. By Lemma 1, y has at least p + 1 neighbours. At most |S| − p = p − r of them are in S. So at least r + 1 are in C. By (4) there are at most e + 1 ≤ r + 1. So e = r, and C is the only large component. The vertex y has exactly r + 1 neighbours in C, and its neighbours in S are exactly the vertices of S∖A′. So different sets A′ give different vertices y. We call them the *special* vertices.

*r ≤ 3.* Let y be special and K the set of the r − 1 vertices of C that y does not dominate. By (4) no r − 1 vertices dominate C. So no two vertices of K are adjacent, since otherwise {y} ∪ K without one of the two would dominate C. No neighbour z of y in C has two neighbours u, u′ in K, since otherwise {y, z} ∪ K∖{u, u′} would dominate C. Every vertex of C has at least two neighbours in C: if z′ were the only neighbour of z, then C − z′ would have no perfect matching. So the vertices of K have at least two neighbours each among the r + 1 neighbours of y in C, and these are different. So 2(r − 1) ≤ r + 1.

*A has p − ⌈r/2⌉ vertices.* If |A| ≤ p − r, add vertices of S until A has p − r. Together with D these are at most p vertices, and they dominate G, a contradiction. So |A| ≥ p − r + 1. For r = 2 and for r = 3 this is p − ⌈r/2⌉. Hence S∖A has p − ⌊r/2⌋ = p − 1 vertices, and A′ exists for it too.

*r = 2.* Now |S| = 2p − 2 and |A| = |S∖A| = p − 1. The sets A ∪ {s} with s ∈ S∖A give p − 1 special vertices, and their neighbours in S are (S∖A)∖{s}. The sets (S∖A) ∪ {s} with s ∈ A give p − 1 more, with the neighbours A∖{s}. As p ≥ 3, these sets are not empty, and all special vertices are different. They have degree 3 in C, and C has five vertices. So 2(p − 1) ≤ 5, that is p = 3. Then there are four special vertices. Let z be the fifth vertex of C. It has at least p + 1 = 4 neighbours in G. Its degree in C is at most 3. So it has a neighbour in S, say in A (otherwise exchange A and S∖A). Now A dominates S. As p − r = 1, it also dominates I. In C it dominates z and the two special vertices whose neighbours in S are in A. The other two special vertices have three neighbours each in C. So each of them is adjacent to all but one of the others, and some vertex d ∈ C dominates both. So A ∪ {d} dominates G with three vertices. As p = 3, this is a contradiction.

*r = 3.* Now p ≥ 4, |S| = 2p − 3, |A| = p − 2 and |S∖A| = p − 1. The sets A ∪ {s, s′} give (p − 1)(p − 2)/2 special vertices, whose neighbours in S are p − 3 ≥ 1 vertices of S∖A. The sets (S∖A) ∪ {s} give p − 2 more, whose neighbours in S are p − 3 vertices of A. So there are at least 5 special vertices for p = 4 and at least 9 for p ≥ 5. But C has seven vertices. So p = 4, and at least five vertices of C have degree 4 in C. Let y be one of them and K = {u, u′}. By the argument above, the four neighbours of y are a, b, which are adjacent to u, and a′, b′, which are adjacent to u′, and there are no other edges at u and u′. So u and u′ have degree 2, and the other five vertices have degree 4. So each of a, b, a′, b′ has exactly two neighbours among these four, and the four form a cycle. The vertices a and a′ dominate C: they dominate y, u and u′, and any two vertices of a cycle with four vertices dominate the cycle. So the domination number of C is at most 2. By (4) it is 3, a contradiction.

This proves Theorem 3. ∎

## 6. Remarks

- **What the computer did.** The case n = 9 with p = q = 2 is a search over all graphs with nine vertices (three seconds). The four cases (3, 12), (3, 13), (4, 16), (4, 17) with smallest degree q + 1 in H were done by SAT solvers. They are needed only for "n ≥ 2pq + 2" and for the case of equality. The inequalities μ(G) ≥ pq and n ≥ 2pq do not need them, and they are proved in Lean. The short lists for small q in Section 3 were made with [check.py](check.py) and can be done by hand.
- **The same proof gives the product bound for both graphs.** The theorem can be used for G and for H. So both μ(G) and μ(H) are at least pq.
