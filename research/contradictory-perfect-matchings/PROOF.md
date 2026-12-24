# Intractable sets of perfect matchings: the proof

This page belongs to [README.md](README.md), which has the question, the references, the credits and the status. No human expert has read it. Section 1 has the statement, Section 2 the simplest case, Sections 3 to 7 the general case, Section 8 the lower bounds 6 and 3 for all graphs, and Section 9 remarks. The program [check.py](check.py) tests the statements of Sections 2 to 7 on examples. Section 2 is also proved in Lean 4 ([lean/](lean/)).

"1-factor" is another word for perfect matching. Sums of sets of edges are taken modulo 2, so f + g is the set of the edges that are in exactly one of f and g.

## 1. The statement

**Definitions** (Little and Rendl, pages 249 and 250). Give every edge of a graph G a direction. A set S of 1-factors is *intractable* if (a) every edge is in an even number of members of S, and (b) an odd number of members have a minus sign. (The members of a set are different, and the empty set does not have property (b).) An *alternating circuit* is a sum f + g of two 1-factors that is a single circuit. It is *clockwise even* if the number of its edges directed in one sense of travel is even; as its length is even, the sense does not matter. A set of alternating circuits is *intractable* if (a) every edge is in an even number of them, and (b) an odd number of them are clockwise even.

**Known facts** (Kasteleyn; quoted by Little and Rendl). Two 1-factors f, g have the same sign if and only if f + g contains an even number of clockwise even circuits. If (a) holds, then (b) does not depend on the directions. A graph is non-Pfaffian if and only if it has an intractable set of 1-factors, and if and only if it has an intractable set of alternating circuits.

**The graphs G(k, M)** (Norine and Thomas, Section 3). Let C be the cycle with the vertices 1, …, 2k + 1, with indices modulo 2k + 1, and let M be a matching of C, possibly empty. The graph has the vertices u_i, v_i (i = 1, …, 2k + 1), w₁ and w₂, and the edges

- u_i v_i for all i;
- u_i u_{i+1}, v_{i+1} w₁ and v_i w₂, if {i, i + 1} is not in M;
- u_i v_{i+1} and v_i u_{i+1}, if {i, i + 1} is in M.

**Theorem.** Let N = 2k + 1 − |M|, and let k ≥ 2, or k = 1 and M empty. So N ≥ 3. In G(k, M)

1. the smallest intractable sets of 1-factors have exactly 2N members;
2. the smallest intractable sets of alternating circuits have exactly N members.

**Corollary.** For every N ≥ 3 there is a non-Pfaffian graph with the minimum 2N for 1-factors and N for circuits. (For odd N take M empty and 2k + 1 = N. For even N take |M| = 1 and 2k = N.) By Section 8 these are all the values that occur in any graph. For N ≥ 4 both conjectures fail.

## 2. The simplest case: M empty

Let n = 2k + 1 be odd. Every v_i is adjacent to w₁, w₂ and u_i, and the u_i form a circuit.

**The 1-factors.** The vertices w₁ and w₂ are adjacent only to v's, and the v's only to u's and w's. So a 1-factor sends w₁ and w₂ to two of the v's and the other n − 2 of the v's to u's. The two remaining u's are matched to each other, so they are u_i and u_{i+1} for some i. Hence there are exactly 2n 1-factors:

- M_i with the edges u_i u_{i+1}, w₁ v_i, w₂ v_{i+1}, and u_j v_j for the other j;
- M_i′ with the edges u_i u_{i+1}, w₁ v_{i+1}, w₂ v_i, and u_j v_j for the other j.

**Property (a).** Let S be a set of 1-factors with property (a). The edge u_i u_{i+1} is only in M_i and M_i′. So S contains both or none. The edge w₁ v_i is only in M_i and M_{i−1}′. So S contains both or none. Going around the circuit, S is empty or it contains all 2n 1-factors. The set of all 1-factors has property (a): each edge u_i u_{i+1}, w₁ v_i, w₂ v_i is in two of them, and u_i v_i is in 2n − 4.

**Property (b).** The sum M_i + M_i′ is the circuit w₁ v_i w₂ v_{i+1}. Direct all edges at w₁ away from w₁ and all edges at w₂ towards w₂. Then a walk around this circuit goes along two of its edges and against two. So it is clockwise even, and M_i and M_i′ have opposite signs. Among all 2n 1-factors exactly n have a minus sign, and n is odd.

So the set of all 2n 1-factors is the only intractable set. For n = 5 it has 10 members. ∎

The fact that no smaller non-empty set has property (a) is in the paper of Norine and Thomas, in the proof of their Theorem 3.3.

## 3. Segments and types

Now let M be any matching as in the Theorem. An index that is not covered by M is a *single*. An edge {i, i + 1} of M is a *pair* (i, i + 1). These are N *segments* S_1, …, S_N in cyclic order, with |M| pairs and N − |M| singles. The numbers of segments are taken modulo N.

- S_j and S_{j+1} are joined by one edge f_j between u's, from the last u of S_j to the first u of S_{j+1}. These N edges are different, because N ≥ 3, and there are no other edges between u's.
- For a single i, v_i is adjacent to w₁ and to w₂. For a pair (i, i + 1), v_i is adjacent to w₁ but not to w₂, and v_{i+1} to w₂ but not to w₁. So w₁ has exactly one edge to each segment, and w₂ too.

As in Section 2, a 1-factor sends w₁ and w₂ to two v's, 2k − 1 of the u's to the other v's, and the two remaining u's to each other. So it contains exactly one edge f_j. All other u's are matched inside their segments. Counting in each segment, S_j and S_{j+1} send one v each to w₁ or w₂, and the other segments send none. The 1-factor has the *type* (j, +) if w₁ goes to S_j and w₂ to S_{j+1}, and the type (j, −) if w₁ goes to S_{j+1} and w₂ to S_j.

The segments S_j and S_{j+1} are *touched*. In them the type determines everything: in a pair one u is on f_j, one v goes to w₁ or w₂, and the other u is matched to the other v. In an untouched single i we have u_i v_i. An untouched pair (i, i + 1) is either *straight*, with u_i v_i and u_{i+1} v_{i+1}, or *crossed*, with u_i v_{i+1} and u_{i+1} v_i. All choices are possible and independent of each other.

## 4. Signs

Direct the edges as follows: from w₁ to every v, from every v to w₂, and in each pair (i, i + 1): v_i → u_i, u_i → v_{i+1}, v_{i+1} → u_{i+1}, v_i → u_{i+1}. The other directions are arbitrary.

**The sign depends only on the type.** Straight and crossed differ by the circuit v_i u_i v_{i+1} u_{i+1}. Three of its edges have one sense and one the other. So it is clockwise odd, and the sign does not change.

**The types (j, +) and (j, −).** Take one 1-factor of each of the two types, with the same choices in all untouched pairs. Their sum is a circuit: a path from w₁ to w₂ in S_j and a path from w₁ to w₂ in S_{j+1}.

- In a single i the path is w₁ v_i w₂. Both edges are directed towards w₂.
- If S_j is a pair (i, i + 1), then f_j uses u_{i+1}, and the path is w₁ v_i u_i v_{i+1} w₂. All four edges are directed towards w₂.
- If S_{j+1} is a pair (i, i + 1), then f_j uses u_i, and the path is w₁ v_i u_{i+1} v_{i+1} w₂. Exactly one edge, v_{i+1} → u_{i+1}, is directed towards w₁.

Go from w₁ to w₂ through S_j and back through S_{j+1}. The number of edges in the direction of travel is 2 or 4 on the way to w₂. On the way back it is 0 if S_{j+1} is a single, and 1 if it is a pair. So the circuit is clockwise even exactly if S_{j+1} is a single. Hence (j, +) and (j, −) have opposite signs if and only if S_{j+1} is a single. The number of types with a minus sign therefore has the same parity as the number of singles, which is N − |M| = 2k + 1 − 2|M|. So

(1) an odd number of the 2N types have a minus sign.

## 5. Sets with property (a)

Let A be a set of 1-factors with property (a), and let n(j, +) and n(j, −) be the numbers of its members of each type. The edge f_j is in exactly the members of the types (j, +) and (j, −). So n(j, +) and n(j, −) have the same parity. The edge from w₁ to S_j is in exactly the members of the types (j, +) and (j − 1, −). So n(j, +) and n(j − 1, −) have the same parity. Hence all 2N numbers have the same parity. If they are even, then the number of minus signs in A is even. If they are odd, then it is odd by (1). So

(2) A is intractable if and only if all 2N numbers n(j, +), n(j, −) are odd.

In particular an intractable set has at least 2N members.

## 6. An intractable set with 2N members

Let P_j be the 1-factor of type (j, +) in which all untouched pairs are straight. Let R_j be the 1-factor of type (j, −) in which S_{j−1} is crossed, if it is a pair, and all other untouched pairs are straight. (S_{j−1} is untouched, because N ≥ 3.) Let A be the set of all P_j and R_j. We check property (a).

- The edge f_j is in P_j and R_j. The edge from w₁ to S_j is in P_j and R_{j−1}. The edge from w₂ to S_j is in P_{j−1} and R_j.
- Let S_j be a single i. Then u_i v_i is in all members except P_j, R_j, P_{j−1} and R_{j−1}, so in 2N − 4.
- Let S_j be a pair (i, i + 1). The four members that touch it contain one edge each inside it: P_j has u_i v_{i+1}, R_j has u_i v_i, P_{j−1} has u_{i+1} v_i, and R_{j−1} has u_{i+1} v_{i+1}. One other member, R_{j+1}, is crossed there. The remaining 2N − 5 are straight. So u_i v_{i+1} and u_{i+1} v_i are in 2 members each, and u_i v_i and u_{i+1} v_{i+1} in 2N − 4 each.

So A has property (a) and one member of each type. By (2) it is intractable. This proves part 1. It also shows again that G(k, M) is non-Pfaffian, which is Theorem 3.2 of Norine and Thomas.

## 7. Circuits

**At least N.** Let {C_1, …, C_t} be an intractable set of alternating circuits, and let C_i = g_i + h_i with 1-factors g_i, h_i. In the list g_1, h_1, …, g_t, h_t every edge occurs an even number of times. The number of minus signs in the list is odd, because g_i and h_i have opposite signs exactly if C_i is clockwise even. Delete equal 1-factors from the list two at a time. What remains is an intractable set with at most 2t members. So 2t ≥ 2N.

**N are enough.** Let D_j = P_j + R_{j+1}. We show that D_j is a single circuit. The three segments S_j, S_{j+1}, S_{j+2} are different. In every other segment both 1-factors are straight, and so they are equal there. In S_j, S_{j+1}, S_{j+2} the sum is, in this order:

- *in S_j a path from w₁ to the last u of S_j.* For a single i it has the edges w₁ v_i, v_i u_i. For a pair (i, i + 1), P_j has w₁ v_i and u_i v_{i+1}, and R_{j+1} is crossed there. The sum has the edges w₁ v_i, v_i u_{i+1};
- *the edge f_j;*
- *in S_{j+1} a path from its first to its last u.* For a single i both 1-factors have w₂ v_i. The sum is empty, and f_j and f_{j+1} meet in u_i. For a pair (i, i + 1), P_j has w₂ v_{i+1} and u_{i+1} v_i, and R_{j+1} has w₂ v_{i+1} and u_i v_i. The sum has the edges u_i v_i, v_i u_{i+1};
- *the edge f_{j+1};*
- *in S_{j+2} a path from its first u to w₁.* P_j is straight there. For a single i the sum has the edges u_i v_i, v_i w₁. For a pair (i, i + 1), R_{j+1} has w₁ v_i and u_{i+1} v_{i+1}. The sum has the edges u_i v_i, v_i w₁.

So D_j is one circuit. Each member of A occurs in exactly one D_j. So the sum of all D_j is empty, and the number of clockwise even D_j has the same parity as the number of minus signs in A, which is odd. The circuits D_1, …, D_N are different, because D_j contains f_j and f_{j+1} and no other of the edges f_1, …, f_N, and N ≥ 3. So {D_1, …, D_N} is an intractable set with N members. ∎

For M empty there is a simpler choice: the N = n circuits w₁ v_i w₂ v_{i+1}.

## 8. The lower bounds 6 and 3 in every graph

We write these bounds out for completeness. Little and Rendl already note that the number of members is even. Let S be an intractable set of 1-factors. Every vertex is in one edge of each member, and each edge is in an even number of members. So |S| is even. |S| = 2 is impossible, because the two members would be equal. Let |S| = 4 and S = {g_1, g_2, g_3, g_4}. Then g_1 + g_2 = g_3 + g_4. The circuits in this sum tell whether g_1 and g_2 have the same sign, and also whether g_3 and g_4 have the same sign. So the number of minus signs is even, and S is not intractable. Hence |S| ≥ 6. By the first argument of Section 7 an intractable set of alternating circuits has at least 3 members.

## 9. Remarks

- **Where the conjectures are true.** Both are true for bipartite graphs and for near bipartite graphs. We use two theorems, as they are stated in the paper of Fischer and Little (2001). *Little (1975):* a bipartite graph G is non-Pfaffian if and only if it contains an even subdivision J of K_{3,3} such that G − V(J) has a 1-factor. *Fischer and Little:* a near bipartite graph G is non-Pfaffian if and only if it contains a subgraph J such that G − V(J) has a 1-factor, and repeated contraction of odd circuits to single vertices makes J into an even subdivision of K_{3,3}, Γ₁ or Γ₂. Here Γ₁ and Γ₂ are two cubic graphs with 12 vertices. Γ₁ is G(2, M) with two edges in M. For each of the three graphs the paper prints an intractable set of six 1-factors. These six can be divided into three pairs such that the sum of each pair is a single circuit (tested in check.py). So these three circuits are an intractable set too. We carry the six 1-factors over to G, in three kinds of steps.
  - *An edge xy is replaced by a path x a b y.* A 1-factor with xy gets xa and by instead, any other gets ab. Direct the path from x to y, if xy went from x to y.
  - *H comes from J by the contraction of an odd circuit X to the vertex x.* For each edge of H at x choose one edge of J from which it comes, with the same direction. The edge of a 1-factor f of H at x then ends in a vertex c of X. The path X − c has an even number of vertices, so it has exactly one 1-factor. Add it to f. Direct the edges of X all around X.
  - *G has more vertices than J.* Add the same 1-factor of G − V(J) to all six.

  Property (a) stays true. In the first step xa and by are in as many members as xy was, and ab is in the others. In the second step an edge of X is added to f exactly if c is in a certain subset of the vertices of X, and each edge at x is in an even number of members. The sum of two of the 1-factors has the same number of circuits as before. A circuit through xy gets two more edges, both in the direction of xy. A circuit through x gets a path of X with an even number of edges (or none), and they all have the same sense. So a circuit stays clockwise even or clockwise odd, and property (b) stays true. Hence G has an intractable set of six 1-factors and one of three alternating circuits. By Section 8 the minima are 6 and 3.
- **Small graphs.** The smallest counterexamples here have 12 vertices. We do not know whether there are smaller ones. In about 181,000 random non-Pfaffian graphs with 10 vertices, reduced until no edge could be removed, the minimum was always 6. This is weak evidence and not a proof: the same program found the minimum 6 in all of about 55,000 graphs with 12 vertices, where counterexamples exist.
