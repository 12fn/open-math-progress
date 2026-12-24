# Regular digraphs with an MM-partition: the proof

This page belongs to [README.md](README.md), which has the problem, the references and the status. No human expert has read the proof. A proof in Lean 4 is in [lean/](lean/), and [check.py](check.py) tests the statements for small k.

## 1. The definition

Let k ≥ 1. All digraphs are finite. We look at a digraph and a colouring of its edges with 2k + 1 colours, such that

- (a) there are no loops, no two equal edges and no two opposite edges;
- (b) k edges leave each vertex and k edges enter it;
- (c) the edges at one vertex, entering or leaving, have different colours;
- (d) if e is an edge from x to y with colour c, then each other colour occurs on an edge that enters x or on an edge that leaves y.

Condition (c) says that each colour class is a matching of the underlying graph. Condition (d) says that the partition is edge-domatic. We call this an *MM-digraph* of degree k. In the paper, the underlying graph is an undirected graph that is regular of degree 2k. So opposite edges are not allowed. They would be impossible anyway: by (b), k edges enter x and k edges leave y. If there is an edge from y to x, it is counted twice here, and only 2k − 1 edges are left for the 2k other colours in (d).

A *k-set* is a set of k colours, and a *(k+1)-set* is a set of k + 1 colours. We write A + c and A − c for adding and removing one colour. The number of k-sets is C(2k + 1, k), and there are equally many (k+1)-sets.

**Theorem.**
1. There is an MM-digraph of degree k with C(2k + 1, k) vertices.
2. In each MM-digraph of degree k, all k-sets occur equally often as the set of outgoing colours. So the number of vertices is a multiple of C(2k + 1, k).
3. For every t ≥ 1 there is a strongly connected MM-digraph of degree k with t · C(2k + 1, k) vertices.

## 2. What happens along an edge

Let x be a vertex of an MM-digraph. Let O(x) be the set of colours that leave x. Let P(x) be the set of colours that do not enter x. By (b) and (c), O(x) is a k-set, P(x) is a (k+1)-set, and O(x) ⊂ P(x). The one colour in P(x) but not in O(x) is missing at x.

**Lemma 1.** If an edge of colour c goes from x to y, then c ∈ O(x), c ∉ P(y) and O(y) = P(x) − c.

*Proof.* The first two statements are clear. By (d), each colour other than c enters x or leaves y. So P(x) − c ⊂ O(y). Both sets have k elements. ∎

## 3. The number of vertices

**Lemma 2.** Let Q be a (k+1)-set and c ∈ Q. Then there are as many vertices x with P(x) = Q as vertices y with O(y) = Q − c.

*Proof.* The vertices z with P(z) = Q and O(z) = Q − c are counted on both sides. We leave them out and compare

- X, the vertices x with P(x) = Q and O(x) ≠ Q − c, and
- Y, the vertices y with O(y) = Q − c and P(y) ≠ Q.

Let x ∈ X. O(x) is a k-set inside Q and not Q − c, so c ∈ O(x). Let y be the end of the edge of colour c that leaves x. By Lemma 1, O(y) = Q − c and c ∉ P(y). So P(y) ≠ Q, and y ∈ Y.

Let y ∈ Y. If c did not enter y, then c ∈ P(y), so P(y) = O(y) + c = Q, which is excluded. So some edge of colour c enters y, from x say. By Lemma 1, P(x) − c = O(y) and c ∈ P(x), so P(x) = Q. As c ∈ O(x), we have O(x) ≠ Q − c. So x ∈ X.

By (c), at most one edge of colour c leaves x, and at most one enters y. So the edges of colour c give a bijection between X and Y. ∎

*Proof of part 2.* Let N(A) be the number of vertices y with O(y) = A. By Lemma 2, N(A) = N(B) if A and B are k-sets inside one (k+1)-set. If A and B are any two different k-sets, take a ∈ B∖A and b ∈ A∖B. Then A and A + a − b lie inside A + a, and A + a − b has one more colour in common with B. After at most k such steps we reach B. So N(A) = t is the same for all k-sets, and there are t · C(2k + 1, k) vertices. ∎

By Lemma 2, each (k+1)-set Q is also P(x) for exactly t vertices x.

## 4. The construction

**A matching by brackets.** Write the colours 1, …, 2k + 1 on a circle. For a k-set A put "(" at the colours in A and ")" at the others. Match the brackets around the circle: remove two neighbours "(" and ")" in this order, and go on with the rest. All k opening brackets find a partner, and one ")" stays alone. Let m(A) be its colour and P(A) = A + m(A).

The map A ↦ P(A) is injective. In the bracket picture of P(A), only the lonely bracket has changed, to "(". The k pairs are still matched, and the bracket at m(A) stays alone. So P(A) determines m(A) and A. The numbers of k-sets and (k+1)-sets are equal. So **each (k+1)-set is P(A) for exactly one k-set A.** This is the only property that we use. Any other perfect matching between the k-sets and the (k+1)-sets with A ⊂ P(A) will do.

**The digraph.** The vertices are the k-sets. For each k-set A and each c ∈ A there is an edge of colour c from A to P(A) − c.

*Proof of part 1.* The colours that leave A are the k colours of A, and the ends P(A) − c are different from each other and from A.

*Entering edges.* Let c be a colour and B a k-set. If an edge of colour c goes from A to B, then c ∉ B and P(A) = B + c. By the property of the matching, A is determined by B and c. Moreover A ≠ B, since c ∈ A. So P(B) ≠ P(A) = B + c, and c is not m(B). Conversely, let c ∉ P(B), and let A be the k-set with P(A) = B + c. If c ∉ A, then A = B and c ∈ P(B), a contradiction. So c ∈ A, and an edge of colour c goes from A to P(A) − c = B. So the entering colours at B are the k colours outside P(B), once each.

This gives (b) and (c): the colours at B are those of B and those outside P(B).

*Condition (d).* For the edge of colour c from A to B = P(A) − c, the colours outside P(A) enter A, and the colours of P(A) − c leave B. These are all colours except c.

*Condition (a).* There are no loops and no two equal edges. Suppose that there are edges from A to B and from B to A. Then A and B are different k-sets inside P(A), and both are inside P(B). So P(A) = A ∪ B = P(B), and A = B, a contradiction. ∎

**This digraph is strongly connected.** Let R be the set of vertices that can be reached from a vertex x. No edge leaves R. The number of edges that begin in R equals the number of edges that end in R, k times the number of vertices in R. So no edge enters R from outside. Hence R with its edges is again an MM-digraph. By part 2 it has at least C(2k + 1, k) vertices, so R is everything.

## 5. Every multiple

Let t ≥ 1 and let D be the digraph of Section 4. Fix one vertex x₀ of D. The new vertices are the pairs (x, i), where x is a vertex of D and i is a number modulo t. For each edge of D from x to y with colour c, and each i, there is an edge of colour c from (x, i) to (y, i) if x ≠ x₀, and to (y, i + 1) if x = x₀.

The colours that enter (x, i) and leave (x, i) are the same as at x. So (b), (c) and (d) hold. A loop, two equal edges or two opposite edges would give the same in D. So (a) holds.

*Strongly connected.* In D there is a directed path from any vertex x to x₀. Stop when x₀ is reached for the first time. This path does not leave x₀, so it leads from (x, i) to (x₀, i). An edge that leaves x₀ and such a path back lead from (x₀, i) to (x₀, i + 1). So all (x₀, j) can be reached from (x, i). A directed path in D from x₀ to y gives a path from some (x₀, j) to any given (y, l). ∎

## 6. All examples

The proofs above also describe all MM-digraphs of degree k. Take a finite set of vertices. Give each vertex x a k-set O(x) and a (k+1)-set P(x) ⊃ O(x), such that for some number t each k-set is O(x) for exactly t vertices and each (k+1)-set is P(x) for exactly t vertices. For each (k+1)-set Q and each c ∈ Q let X(Q, c) and Y(Q, c) be the sets X and Y of Lemma 2. They have the same number of elements. Choose any bijection from X(Q, c) to Y(Q, c), and draw an edge of colour c from each x to its image.

**Proposition.** This is always an MM-digraph, and every MM-digraph arises in this way.

*Proof.* The second statement is Section 3. For the first one, let x be a vertex. For each c ∈ O(x), x lies in X(P(x), c). For each c ∉ P(x), x lies in Y(O(x) + c, c). There are no other cases. So the colours of O(x) leave x, and the colours outside P(x) enter x, once each. This gives (b) and (c). For an edge of colour c from x to y we have O(y) = P(x) − c. This gives (d), and also that the k edges that leave x have different ends. As c is in O(x) but not in O(y), x ≠ y and O(x) ≠ O(y). As P(y) ≠ P(x), the argument in Section 4 with P(x) = O(x) ∪ O(y) excludes opposite edges. ∎

For t = 1 each of the bijections has at most one choice. So the MM-digraphs with C(2k + 1, k) vertices are, up to the names of the vertices, exactly those of Section 4, one for each perfect matching between the k-sets and the (k+1)-sets.

## 7. Remarks

- **Computed, not proved by hand:** for k = 2 there are 60 perfect matchings. Up to renaming the colours there are 3 kinds, with 6, 24 and 30 matchings. The bracket rule is in the second kind, and the example of the paper in the third. The three kinds are different even as undirected graphs without colours (computed by the referee).
- **Another example.** Take as vertices all even arrangements of the 2k + 1 colours on places O₁, …, O_k, M, I₁, …, I_k. For each j there is an edge whose colour is the entry on O_j. It moves this entry to I_j, the entry on M to O_j, and the entry on I_j to M. This is an MM-digraph with (2k + 1)!/2 vertices. Here t = k! (k + 1)!/2. *Proof.* Each edge applies one of k cycles of three places. So an even arrangement stays even. These cycles are different, and none is the inverse of another one. This gives (a) and (b). The colours that leave x stand on O₁, …, O_k in x, and the colours that enter x stand on I₁, …, I_k in x. This gives (c). Let the edge from x to y move the colour c from O_j to I_j. The entries of y on O₁, …, O_k are those of x on M and on the other places O_i. Together with the entries of x on I₁, …, I_k these are all colours except c. This gives (d). ∎
- **If the graph and its colours are given.** Let G be a connected undirected graph, regular of degree 2k, with a partition of the edges into 2k + 1 matchings. Suppose that it can be directed so that (b) and (d) hold. Then the set O(x) at one vertex x determines all directions. In fact, O(x) also determines the set I(x) of the entering colours, since the 2k colours at x are given. Let y be a neighbour of x, and c the colour of the edge between them. If c ∈ O(x), then O(y) consists of all colours except c and those of I(x). If c ∈ I(x), then I(y) consists of all colours except c and those of O(x). Both follow from (d). So O(y) is known, and one can go on through G. So it is enough to try the C(2k, k) possible sets O(x) at one vertex. (This remark was added by the referee.)
- **What the Lean proof covers:** the theorem of Section 1, all three parts. The final theorems state part 2 only for the number of vertices. That all k-sets occur equally often is the lemma `count_const`. Sections 6 and 7 are not in Lean.
