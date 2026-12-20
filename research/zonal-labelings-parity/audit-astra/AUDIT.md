# Referee report on zonal labellings of cubic maps

**Verdict — SOUND WITH GAPS.** The mod-4 theorem is true under README.md line 7, and it proves Conjecture 4.5 as quoted on line 3. The proof as written applies a transverse intersection count to curves that share whole edges. The local replacement below closes that gap. I found no counterexample. The supplied test also has a blind spot for the stronger theorem.

**Source limit.** The folder supplied only `README.md` and `comp/zonal.py`. I worked offline. I could not verify the original wording, the authors' definitions of a map or zone, the reported special cases, the prior-work attributions, or novelty. The conclusions about the paper are conditional on the quotation. Line numbers refer to the supplied files.

## Issues by location

| Location | Severity | Reason and disposition |
|---|---|---|
| README 21–25 | Minor proof gap | The original intersections are segments. Evenness for transverse intersections needs a justification that each counted segment gives one crossing, each other segment zero, and no others appear. Disjoint discs give exactly this. |
| README 15, 17 | Minor exposition | Face sums implying a potential is standard but unstated in detail. Bridgelessness alone does not force simple facial boundaries in general. The degree-three assumption supplies the missing reason. Both arguments are given below. |
| `comp/zonal.py` 33, 49–53 and README 27 | Moderate, computational evidence only | The histogram is correct, but `len(r)>1` would accept a nonempty histogram supported only at 2. It tests only parity constancy. Check `any(k != 0 for k in r)` separately. The recheck below recovers the claimed result for a reproducible run. |
| README 27 and `comp/zonal.py` 5–6, 43–53 | Low, reproducibility and coverage | The default is 300 trials plus 8 prisms. No seed or command is recorded in the README. The script prints a summary and keeps counts only. Random growth starts only at the tetrahedron. The 408 are instances, with repeats possible, and omit digons. |
| README 1, 3, 5, 7 | External verification open | The cited paper is absent. The outer-face ambiguity is immaterial under the stated rule. The bridge cases for two natural conventions are treated below. No priority conclusion follows from this audit. |

## Proof audit

**README 7, 9, 11 — Quantifiers and conclusion.** Work on a fixed finite connected cubic plane multigraph. By handshaking, \(3N=2|E|\), so \(N\) is even. Since \(n_1-n_2=2n_1-N\), divisibility by 4 is equivalent to \(n_1\equiv N/2\pmod 2\). Flipping exactly \(r\) distinct labels, of which \(a\) were 1, changes \(n_1\) by \(r-2a\). For odd \(r\) this contradicts the required parity. Conversely any two binary labellings differ by complementing precisely their disagreement set. This addresses every odd size in the quotation. Parity constancy alone would leave the common parity unspecified.

**README 7, 17 — Boundaries and the outer face.** A loop uses two slots at a cubic vertex and forces its third edge to be a bridge. Thus there are no loops in scope. A repeated boundary visit would use two distinct corners at a vertex. Among three slots any two corners share an edge, so the same face would be on both sides of that edge. In a connected plane graph such an edge is a bridge, since an edge on a cycle has different faces on its two sides. This also works for two parallel edges forming a cycle. A digon visits its two vertices once each and forces opposite labels.

Line 7 explicitly includes the unbounded region. Each vertex belongs to three different faces. Summing all face sums gives \(3\sum_v x(v)\), zero modulo 3. Any single face equation therefore follows from the rest, in particular the outer one. Even a source counting only bounded regions would give the same result here.

**README 15–17 — Medial graph and integration.** Put a point on each edge and join across each corner in its own small sector. Keep every corner arc, even if endpoints coincide with those of another arc. The triangles connect all incident edge points at each vertex, giving connectivity. Their interiors and the residual regions of the old faces exhaust the faces of the medial graph. For instance, with three parallel edges on two vertices one gets two triangles and three digons.

Give a clockwise triangle arc increment \(x(v)\) and its reverse \(-x(v)\). The triangle sum vanishes. Every clockwise arc has its triangle on the same side, so traversing an old region with that region consistently on one side takes either all forward or all reverse increments. This includes both arcs of a digon and also the outer walk. Hence every facial sum vanishes. For a simple cycle, sum the oriented boundary walks on its inside. Interior edges cancel and the cycle remains, even for a 2-cycle. Splitting closed walks at repeated vertices and cancelling immediate reversals gives zero on every closed walk. Integrating from a base point is path independent over \(\mathbb Z_3\).

**README 19 — Tait colouring.** Around each vertex the values are \(c,c+x,c+2x\). Both allowed increments generate \(\mathbb Z_3\), yielding three distinct colours. Cyclic shifts preserve the sign, and reversing the order exchanges labels 1 and 2. The initial colour is arbitrary, giving three global translations for a given labelling. No bijection with named colourings is needed.

**README 21 — Components.** Each colour class is a perfect matching. Each two-colour union is 2-regular and loopless. A component of length two is a Jordan curve just as a longer cycle is. The shared matching edges include all common vertices. Outside them the families are disjoint by planarity.

**README 22–23 — Sign test.** Straighten the matching edge locally, with \(u\) above \(v\), and spread the other two ends at each vertex to left and right in the given rotation. These sides refer to a small neighbourhood, independent of any later bends. Clockwise from colour 2 the next side is left at \(u\) and right at \(v\). The order \((2,0,1)\) means 1 and \((2,1,0)\) means 2.

| Side of 0 at \(u\) | Side of 0 at \(v\) | Labels \((u,v)\) | Crossing count after replacement | Contribution |
|---|---|---|---:|---:|
| Left | Left | (1,2) | 0 | 0 |
| Left | Right | (1,1) | 1 | +2 |
| Right | Left | (2,2) | 1 | −2 |
| Right | Right | (2,1) | 0 | 0 |

**README 25 — Required justification.** Thicken each closed matching edge, including both endpoints, to a disc meeting the rest of the drawing in four short stubs. The discs can be chosen disjoint because the matching edges are vertex-disjoint. Even if a parallel edge joins the same two endpoints, leave its middle outside, with two distinct ports on the boundary. Inside each disc join the two 0 ports by a chord and the two 1 ports by another chord in round disc coordinates. The ports alternate exactly when the 0 stubs leave on opposite sides. Alternating ports give exactly one transverse crossing. Otherwise the chords are disjoint. This preserves the pairing within each family and introduces no intersections elsewhere.

Each resulting component is still a simple closed curve. Following a component of one family around a full circuit toggles inside/outside of any fixed component of the other family once per crossing. It returns to its starting side. Summing these even counts over component pairs proves that an even number of matching edges contribute \(\pm2\). Both signs are 2 modulo 4, proving line 9.

### If bridges or loops are admitted

With boundary occurrences counted, the outer equation is still redundant by corner counting. A loop bounds an empty monogon on one side and fails its equation. Without loops the medial argument works with repeated visits. A Tait colouring is impossible across a bridge. On one shore \(S\), \(3|S|=2|E(S)|+1\) forces odd size, so each of the three perfect matchings would have to use the unique cut edge.

Even counting each boundary vertex only once per face cannot rescue a bridged map. Contract each component of the graph with all bridges deleted, retaining the bridges between components to obtain a tree. Take a leaf component \(K\), with just one attachment to the rest. Every edge of \(K\) lies on a cycle in \(K\). All its faces except the attachment face are unchanged faces of the original map with no repeated vertices, by the same corner argument at degree two or three. If one equation is omitted, choose a leaf whose unchanged faces avoid it. There are at least two leaves and their unchanged faces are disjoint as sets of faces.

A loop in this leaf would make the leaf just that loop and force an unchanged monogon. Otherwise keep a short stub for the bridge. Form the medial triangles of the vertices of \(K\), using the stub as one edge point. All faces except the attachment region now have zero increment sum, from triangles and unchanged faces. The last sum is zero by cancellation over all medial faces. Integration colours all three slots at each vertex, including the stub. Each colour must occupy an odd number of stubs by the same shore parity argument, impossible with one stub. Thus both conventions give no bridged examples, even with one face omitted.

## Independent enumeration

I found no `plantri` on the path. I wrote [enumerate.cpp](enumerate.cpp) from scratch. It covers all connected oriented sphere maps of the indicated orders, up to orientation-preserving isomorphism. Each choice of outer face is covered by the same equations. Labellings are assignments to the vertices of a representative, with no quotient by automorphisms or complementation.

| Vertices | All maps | Bridgeless | Of those with parallel edges | Zonal assignments | Unordered pairs on one map |
|---:|---:|---:|---:|---:|---:|
| 2 | 2 | 1 | 1 | 2 | 1 |
| 4 | 6 | 2 | 1 | 6 | 7 |
| 6 | 26 | 4 | 3 | 22 | 63 |
| 8 | 191 | 14 | 11 | 134 | 759 |
| 10 | 1,904 | 66 | 57 | 942 | 9,483 |
| 12 | 22,078 | 409 | 372 | 9,140 | 165,102 |
| 14 | 282,388 | 3,078 | 2,895 | 103,986 | 3,236,757 |
| **Total** | **306,595** | **3,574** | **3,340** | **114,232** | **3,412,172** |

**Zero failures on either test.** For every map I tried every binary mask, tracing faces by reversing a dart then taking the next clockwise dart. I evaluated label sums directly with multiplicities. On each solution I tested \((2\operatorname{popcount}(x)-N)\bmod 4\). Separately, on each unordered pair of distinct solutions I tested whether the popcount of their XOR was odd. Neither test relies on a colouring. The two-vertex triple edge gave two opposite assignments. All 3,340 bridgeless maps with parallel edges had digons. There were no solutions on 4,885 loopless bridged maps or 298,136 maps with loops. On these maps I also used distinct vertices per face and found no assignment failing at most one equation.

As diagnostics after both tests I propagated colours from a fixed dart, checked the cyclic increments and matching, traced both sets of components, and checked alternation of the four ports against label equality. I found 479,250 touches and 308,818 crossings, with even intersection counts for every component pair. [counts.csv](counts.csv) gives the breakdown. Its last column counts assignments failing exactly one distinct-vertex equation, which is automatically zero in the bridgeless classes.

**Why the generation is exhaustive.** Start at a distinguished dart, scan the three root slots clockwise, and recurse at first visits, scanning the two remaining slots after the parent dart. Cut along this depth-first search tree. The other edge ends occur in contour order and pair without crossing in the complementary disc, hence close in stack order. The later end must be at the same vertex or an ancestor of the earlier end. Otherwise the search would have taken that edge to a new vertex. Thus each open end requires one already pending slot for its future close. The generator branches on tree edge, open, and legal close. Conversely the resulting tree and noncrossing matching reconstruct a sphere map, and the ancestor check ensures the same search. The action word determines the rooted map. Keeping the least word over all starting darts removes duplicates.

I checked the rerooting multiplicities against the generated rooted totals. I also weighted each rooted map by its spanning tree count from a Laplacian minor. For an independent count of these marked maps, the three ordered root slots support a forest of planted binary trees with \(N-1\) internal vertices. With \(C=1+zC^2\), the number of shapes is \([z^{N-1}]C^3=3\binom{2N+1}{N-1}/(2N+1)\). Pair the \(N+2\) free ends by an arbitrary noncrossing matching, giving a further Catalan factor \(C_{N/2+1}\). Here the marked tree can be any spanning tree. Both checks agreed at every order, including 11,824,384 rooted maps and 10,039,179,150 rooted maps with a marked tree at order 14.

## Submitted code and reproduction

In `comp/zonal.py` lines 8–23 the two reversed edge occurrences are split in neighbouring faces and the selected face is cut into two consistently oriented walks. This works for the simple inputs used. Vertex pairs alone would be ambiguous for parallel edges. Lines 25–29 check incidence counts and Euler's formula, insufficient by themselves to certify an embedding. Lines 30–42 correctly prune when the last vertex of a face is assigned and restore all sums on return. Lines 44–48 build the stated prisms and use 1–9 insertions from the tetrahedron. The reporting limitations are listed above.

I used seed 1, the script's default, and requested 400 trials. [recheck.py](recheck.py) runs the submitted code, checks the oriented vertex links, Euler characteristic, simplicity and connectivity after every pair of vertex deletions, then row reduces each face matrix modulo 3. Trying both nonzero values on every free variable and rejecting zero pivot values reproduced every residue histogram. All 3,412 assignments on the 408 instances had residue 0. All 99,198 within-instance pairs had even distance. These are separate from the exhaustive counts.

Run from this folder with assertions enabled. The C++ run used one core and about 40 seconds here. A second build with undefined-behaviour checks agreed through order 12.

```sh
export TMPDIR="$PWD"
ulimit -v 4000000
g++ -std=c++20 -Wall -Wextra -pedantic -O3 enumerate.cpp -o enumerate
./enumerate 14 > rerun.csv
cmp counts.csv rerun.csv
python3 -B recheck.py
```
