# Zonal labellings of cubic maps: Conjecture 4.5 of Chartrand, Egan and Zhang follows from known results

**This is not a new theorem.** The conjecture was posed in 2023 and we found no paper that says it is settled, but two published results already give it. This page puts them together and adds a self-contained proof and a computer check.

**The conjecture.** G. Chartrand, C. Egan, P. Zhang, "Zonal graphs revisited", Bull. Inst. Combin. Appl. 99 (2023) 133–152, Conjecture 4.5: in a zonal labelling of a cubic map, complementing the labels of exactly r vertices never gives another zonal labelling when r is odd. The paper proves r = 1 and r = 3.

**Why it follows.**
1. Theorem 5.4 of the same paper: every zonal labelling ℓ comes from a proper 3-edge-colouring in which ℓ(x) records whether the three colours appear clockwise or anticlockwise at x.
2. L. H. Kauffman, "Map coloring and the vector cross product", J. Combin. Theory Ser. B 48 (1990) 145–154: in such a colouring of a plane cubic graph, the numbers of clockwise and anticlockwise vertices are congruent mod 4. That proof pairs the vertices and uses the fact that two closed curves cross an even number of times, which is also the idea of the proof below.
3. So the number of 1s has the same parity in every zonal labelling of the map, and an odd number of changes is impossible (see the corollary below).

The same congruence appears for triangulations, as a fact about Heawood signings, in E. G. Belaga (1972; Theoret. Comput. Sci. 263 (2001) 123–137) and in S. Eliahou, S. Gravier and C. Payan, J. Combin. Theory Ser. B 84 (2002) 118–125, Corollary 1.6. Eliahou, Gravier and Payan credit Penrose and Vigneron. The link between zonal labellings and edge colourings is also studied by Bowling and Xie, Aequationes Math. 98 (2024). We have not established who proved the congruence first.

## The statement

Let M be a cubic map: a connected, bridgeless, cubic plane graph, parallel edges allowed. A zonal labelling gives each vertex the label 1 or 2 so that the labels around every face, the outer one included, sum to 0 mod 3. Write n₁ and n₂ for the number of vertices with each label.

**Theorem.** n₁ − n₂ ≡ 0 (mod 4) for every zonal labelling of M.

**Corollary (Conjecture 4.5).** Let N = n₁ + n₂ be the number of vertices, which is even because M is cubic. The theorem gives n₁ ≡ N/2 (mod 2), so n₁ has the same parity in every zonal labelling of M. Complementing r labels changes n₁ by a sum of r terms ±1, which is odd when r is odd. So the result is not zonal. ∎

## A self-contained proof

**Step 0: face boundaries are simple.** A loop at a vertex would make its third edge a bridge, so M has no loops. Suppose the boundary walk of a face F passed a vertex v twice. It would use two different corners at v. Any two of the three corners at a cubic vertex share an edge, so F would lie on both sides of that edge. In a connected plane graph such an edge is a bridge, and M has none. So each face passes each of its vertices exactly once.

**Step 1: from labels to edge colours.** Fix a zonal labelling x. Let H be the medial graph of M: put a point on each edge of M, and for each corner of each face join the points on the two edges that form it. H is connected and plane. Its faces are a triangle around each vertex of M and one face inside each face of M. Orient the three corners at v clockwise around v, and give each the increment x(v), or −x(v) when crossed backwards.

The increments around every face of H sum to 0 in Z₃:
- Around the triangle at v the sum is 3x(v) = 0.
- A walk once round a face F of M crosses all its corners in the same sense, one at each vertex by Step 0. The sum is ±(the sum of the labels around F) = 0.

Every closed walk in H then has sum 0. For a simple cycle, add the boundary walks of the faces inside it: inner edges cancel and the cycle remains. A general closed walk splits into simple cycles and immediate reversals. So, starting from any value at one point, the increments define a function c from the edges of M to Z₃.

Since x(v) ≠ 0, the three edges at v receive the colours c, c + x(v), c + 2x(v) in clockwise order, which are all different. So c is a proper 3-edge-colouring, and x(v) says whether the colours 0, 1, 2 appear clockwise (x = 1) or anticlockwise (x = 2) at v.

**Step 2: what each edge of colour 2 contributes.** The edges of colour 2 form a perfect matching, so they pair up the vertices. Take such an edge e = uv, drawn vertically with u at the top, and look at the sides on which the colour-0 edges leave its ends.

| Colour 0 at u | Colour 0 at v | Labels of u, v | Contribution to n₁ − n₂ |
|---|---|---|---|
| left | left | 1, 2 | 0 |
| left | right | 1, 1 | +2 |
| right | left | 2, 2 | −2 |
| right | right | 2, 1 | 0 |

So n₁ − n₂ is a sum of terms ±2, one for each edge of colour 2 at which the colour-0 ends leave on opposite sides. Call these edges *crossing*. It remains to show that their number is even.

**Step 3: the number of crossing edges is even.** Let A be the union of the edges coloured 0 or 2, and B the union of the edges coloured 1 or 2. Each is a disjoint union of simple closed curves, and the two families share exactly the edges of colour 2. Make them meet in points instead, as follows. Enclose each edge of colour 2, with its ends, in a small disc that meets the rest of the drawing only in the four stubs of the edges leaving u and v. The discs can be chosen disjoint, because edges of colour 2 share no vertices. Inside each disc, replace the drawing by one chord joining the two colour-0 stubs and one joining the two colour-1 stubs.

The four stubs alternate around the disc exactly when e is a crossing edge. The two chords then meet in one point, where they cross. Otherwise they are disjoint. Outside the discs the two families do not meet. So the new families A′ and B′ still consist of simple closed curves, and they cross once for each crossing edge and nowhere else.

Follow a curve of A′ once around. It switches between the inside and the outside of a given curve of B′ at each crossing, and it ends where it began. So any two such curves cross an even number of times. The number of crossing edges is therefore even, and n₁ − n₂, a sum of an even number of terms ±2, is divisible by 4. ∎

## Checks

- **Exhaustive, by the AI referee:** every connected cubic map on the sphere with at most 14 vertices, up to orientation-preserving isomorphism. That is 306,595 maps, including 3,574 bridgeless ones and, among those, 3,340 with parallel edges. All 114,232 zonal labellings satisfy the theorem, and no two labellings of one map differ in an odd number of vertices (`audit-astra/enumerate.cpp`, `audit-astra/counts.csv`).
- **Larger examples:** `python3 comp/zonal.py 1 400` lists every zonal labelling of 408 maps, namely prisms with 3 to 10 sides and 400 random 3-connected maps on up to 22 vertices (repeats are possible).

An AI referee from a second vendor checked the proof line by line (`audit-astra/AUDIT.md`). It found the theorem true and asked for more detail in two places, now Step 0 and Steps 1 and 3 above. It worked without access to the source paper. A separate search of the literature then found the earlier results listed above.

**Status.** The congruence is published and peer reviewed (Kauffman 1990 and the other papers above). The write-up here is not checked in Lean and has not been read by a human mathematician.
