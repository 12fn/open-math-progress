# Maximal route systems: the proofs

This page belongs to [README.md](README.md), which has the question, the references and the status. No human expert has read it. Section 1 has the definitions, Section 2 the complete multipartite graphs and with them the counterexamples, Section 3 the blocks, and Section 4 the small graphs. The program [check.py](check.py) tests every section exactly.

## 1. Definitions

Graphs are finite and have no loops or multiple edges. A *path* of G is a sequence of one or more **distinct** vertices, each adjacent to the next. We write paths as words: u v w. Greek letters stand for sequences, which may be empty. S(G) is the set of all shortest paths: a path is in S(G) if no path with the same first and the same last vertex is shorter.

Let G be connected. A *route system* on G is a set R of paths of G with the following properties, for all vertices u, v and all sequences α, β, γ, δ (L. Nebeský 1994, p. 408):

- **I.** If u and v are adjacent, then u v ∈ R.
- **II.** If α ∈ R, then the reversal of α is in R.
- **III.** If u α v ∈ R, then u α ∈ R.
- **IV.** If α u β v γ ∈ R and u δ v ∈ R, then α u δ v γ ∈ R.
- **V.** For all u, v there is a path in R with first vertex u and last vertex v.

R consists of paths. So if IV gives a sequence with a repeated vertex, then R is not a route system. All contradictions below are of this kind.

By II and III, every subpath of a path in R is in R. S(G) is a route system (stated in the paper). A route system is *maximal* if no other route system contains it. The paper proves that S(G) is maximal if G is bipartite, and conjectures the converse.

## 2. Complete multipartite graphs

The vertices of G are divided into nonempty *parts*. Two vertices are adjacent exactly if they lie in different parts. There are at least three parts. Then G is connected and contains a triangle, so it is not bipartite. Two vertices u, u' of the same part have distance 2, and every vertex s of another part gives a shortest path u s u'. So S(G) consists of the single vertices, the edges in both directions, and these paths u s u'.

**Theorem 2.** S(G) is a maximal route system if and only if

(∗) at most one part has exactly one vertex, and at most two parts have one or two vertices.

**Theorem 1** follows: for n ≥ 6 the part sizes 1, 2, n − 3 satisfy (∗).

### 2.1 The condition is sufficient

Let (∗) hold, and let R be a route system that contains S(G). A *triangle route* is a path u v w in R with three vertices in three different parts.

**Step 1.** *No triangle route a d x ends in a part with at least three vertices.* Let y, z be two further vertices of the part of x.

| in the shortest path | put | for | result | so in R |
|---|---|---|---|---|
| z a x | a d x | a x | z a d x | z a d |
| x a y | x d a | x a | x d a y | d a y |
| z d y | z a d | z d | z a d y | z a d y |

Now put d a y for d y in z a d y. The result z a d a y visits a twice. This is a contradiction.

**Step 2.** *There is no triangle route u v w at all.* By (∗), one of the three parts has at least three vertices. By Step 1 and II it is not the part of u or w, so it is the part of v. By (∗), the parts of u and w do not both have only one vertex. By II we may assume that there is a second vertex u' in the part of u. In u w u' put u v w for u w: u v w u' ∈ R. So v w u' ∈ R. Its reversal u' w v is a triangle route that ends in the part of v. This contradicts Step 1.

**Step 3.** *There is no path u v w t with four vertices in R.* Otherwise u v w ∈ R. By Step 2, u and w lie in the same part. As t is adjacent to w, it is adjacent to u. So u t w ∈ S(G). Put u v w t for u t: the result u v w t w visits w twice.

So by III, all paths in R have at most three vertices, and those with three vertices are of the form u s u'. Hence R = S(G). ∎

### 2.2 The condition is necessary

If (∗) does not hold, we give a route system that contains S(G) properly.

**Case A: two parts {u} and {w} with one vertex.** Take v in a third part and let R = S(G) ∪ {u v w, w v u}. I, II, III and V are clear. For IV, we look at a path p in R and at the pairs of its vertices for which something can be put in.

- The new path u v w: for a pair of neighbours in it, R has only the edge. For the ends u, w there are u w and u v w. Both results are in R.
- A path s t s' with s, s' in the same part: it does not contain both u and w, because s and s' are not alone in their part. So only elements of S(G) can be put in, and the result is in S(G).
- The edge u w: put in u v w. The result is u v w. Other edges do not change.

**Case B: three parts with one or two vertices.** Let them be contained in {a, b}, {p, q}, {x, y}, where a part with one vertex is {a}, {p} or {x}. Write the letters in a circle:

a p x b q y (and back to a).

Opposite letters belong to the same part, and neighbours in the circle belong to different parts. Let N be the set of all paths with three or four consecutive letters of the circle, in both directions, for which all these letters are vertices of G. Let R = S(G) ∪ N. The set N is not empty, because it contains a p x. This path is not in S(G). The ends of a path in N with three vertices are two steps apart in the circle. So they are adjacent in G, and the path is determined by its ends. The ends of a path in N with four vertices are opposite, so they form a part.

I, II and V are clear. III: if we remove the last vertex of a path in N, then a path in N or an edge is left. IV: let p ∈ R, and let δ ∈ R have the same ends as a subpath of p. The result must be in R. If δ replaces all of p, the result is δ. If δ is an edge that replaces the same edge, nothing changes. The other cases are these.

- *p = u s u' in S(G), and δ replaces u s.* The ends of δ are adjacent, so δ = u t s ∈ N, with three consecutive letters. So u is a letter of the circle, and its part is {u, u'}, where u' is opposite to u. This is the letter that follows after u, t, s. So the result u t s u' is in N. The case that δ replaces s u' is the same after reversal.
- *p = u t s in N.* Two neighbours in p are neighbours in the circle. No path in N has such ends. So nothing changes.
- *p = u t s u' in N.* For neighbours in p nothing changes, as before. For the pair u, s the possible δ are u s and u t s. The first one gives u s u' ∈ S(G), the second one gives p. The pair t, u' is the same after reversal.

So R is a route system. ∎

*Examples.* For the part sizes 1, 1, 1 (the triangle) one gets N = {a p x, x p a}. For 1, 2, 2 the circle without the letter b is p x, q y a, and N consists of the subpaths of q y a p x with three or four vertices.

## 3. Blocks

A *block* of a connected graph G with at least two vertices is a maximal connected subgraph without a cut vertex of its own. An edge that lies in no cycle is a block.

**Theorem 3.** S(G) is a maximal route system on G if and only if S(B) is a maximal route system on B for every block B of G.

We use well-known facts. Two blocks have at most one vertex in common. For given vertices u ≠ v, all paths from u to v run through the same blocks in the same order, and they change from one block to the next at the same cut vertices. So every path is divided into *pieces*, one for each of these blocks, and the ends of the pieces depend only on u and v. Conversely, if one replaces a piece by another path in the same block with the same ends, the result is a path. So a path is shortest if and only if all its pieces are shortest. A shortest path in G between two vertices of B lies in B. Hence S(B) is the set of the paths of S(G) that lie in B.

*If.* Let R be a route system on G that contains S(G), and let B be a block. The paths of R that lie in B form a route system on B: for IV, note that a result has only vertices of B. It contains S(B), so it is equal to S(B). Now let p ∈ R. Its pieces are subpaths, so they are in R, and hence they are shortest. So p ∈ S(G).

*Only if.* Suppose that for one block B there is a route system Q on B that contains S(B) properly. Let R be the set of all paths of G whose piece in B, if there is one, is in Q, and whose other pieces are shortest. R contains S(G) and Q, so it is larger than S(G). I, II and V are clear. III: if the last vertex is removed, only the last piece changes. It loses its last vertex, or it was an edge and disappears. IV: let p = α u β v γ ∈ R and u δ v ∈ R. The paths u β v and u δ v have the same blocks and the same cut vertices. In each of these blocks a subpath of the piece of p is replaced by the piece of u δ v, with the same ends. By IV in S(C) or in Q, the new piece is of the required kind. The pieces are still paths in the same blocks as before, so the result is a path, and it is in R. ∎

**Consequences.** A graph has a maximal S(G) if each of its blocks is bipartite or satisfies (∗). In particular, one may attach any tree to a counterexample.

## 4. Small graphs

This section is a computation ([check.py](check.py)).

**How it is decided whether S(G) is maximal.** Let R be a route system that contains S(G) properly, and let p be a path in R outside S(G) with as few vertices as possible. Then p without its last vertex and p without its first vertex are in S(G). There are finitely many such p. For each of them the program adds p to S(G) and applies II, III and IV again and again. If a sequence with a repeated vertex appears for every p, then S(G) is maximal. If for some p the process ends without such a sequence, the result is a larger route system.

**Results.** For all connected graphs with at most 5 vertices that are not bipartite, S(G) is not maximal. The program tests all five axioms for each larger system that it has found. So the conjecture is true for at most 5 vertices. Among the 95 graphs with 6 vertices that are not bipartite there are exactly two with a maximal S(G): K(1, 2, 3), and K(1, 2, 3) without one edge from the single vertex to the part with three vertices. For 7 vertices there are 40 among 809.

As a test of the program, S(G) came out maximal for all 72 bipartite connected graphs with at most 7 vertices, as Nebeský's Theorem 3 says.
