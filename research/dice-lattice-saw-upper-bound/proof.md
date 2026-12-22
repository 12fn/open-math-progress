# A certified upper bound for self-avoiding walks on the dice lattice

**Theorem.** Let \(c_n(v)\) count vertex-self-avoiding walks of \(n\) edges
starting at \(v\) in the dice lattice \(D(3.6.3.6)\). For every \(v\),
the limit exists, is independent of \(v\), and satisfies
\[
   \mu=\lim_{n\to\infty} c_n(v)^{1/n}
   \ \le\ \sqrt{\frac{2794375^2-1}{10^{12}}}
   \ <\ 2.794375 .
\]
The square root comes from grouping two original edges. A smaller
certificate gives the same statement with \(2799798\) in place of
\(2794375\), hence also beats the requested \(2.801160\).

## 1. Graph and limiting convention

In the plane use a unit basis at \(60^\circ\), and write the triangular
lattice as \(\mathbb Z^2\). Its neighbors of the origin in cyclic order are
\[
 d_0=(1,0),\ d_1=(0,1),\ d_2=(-1,1),\ d_3=(-1,0),\
 d_4=(0,-1),\ d_5=(1,-1).
\]
Use indices modulo six. Take one vertex for each lattice point (a hub) and
one for each elementary triangular face. Join a hub to the faces containing
it. To see the dual identification, construct kagome by joining midpoints
of successive sides of each elementary triangle. The small midpoint
triangles surround the face centers and the remaining hexagons surround
the lattice points. A midpoint segment separates precisely the triangle of
that face from the hexagon of their common corner. Dualizing therefore
gives exactly our incidence graph. Hubs have degree six, face vertices
degree three. Translations and rotations act transitively on each type,
including both orientations of triangle.

Write \(A_n,B_n\) for the two starting counts, respectively, and put
\(E_m=A_{2m}\). Splitting a walk after \(2m\) edges ends the prefix at a
hub. Ignoring intersections with the prefix gives
\(E_{m+k}\le E_m E_k\). Also \(1\le E_m\le 6^{2m}\). The upper bound is trivial (at most 6 choices per edge); the lower bound
holds because a straight ray of hubs, with any incident face chosen at each step, uses distinct
faces, so at least one walk of each length exists. Thus \(E_m^{1/(2m)}\) tends to some \(\mu\). Indeed for any
\(k\ge1\) write \(m=jk+r\), \(0\le r<k\), and bound
\(\log E_m\le j\log E_k+\max_{0\le s<k}\log E_s\).
The limsup of \((\log E_m)/(2m)\) is at most the infimum of
\((\log E_k)/(2k)\), which also bounds the liminf below.

Deleting the last edge has at most six preimages, so
\(E_{m+1}/6\le A_{2m+1}\le 6 E_m\). Taking \((2m+1)\)-st roots gives
the same limit. Deleting the first edge from a fixed start gives
\(A_{n+1}\le 6 B_n\) and \(B_n\le 3 A_{n-1}\) for \(n\ge1\), by the
two transitivity statements. Hence \(B_n^{1/n}\) has the same limit
as well. This proves the equivalence with the convention in
[Alm, §1.1](https://citeseerx.ist.psu.edu/document?doi=17863725272f56f85b6ace259e9b8724f7db96b3&repid=rep1&type=pdf#page=2).

## 2. Coordinates for one pair of edges

A pair starting and ending at hubs uses two different corners of a face.
At a hub placed at \(0\), a move is an ordered pair
\((u,v)=(d_i,d_{i\pm1})\). The walk goes through the face
\(\{0,u,v\}\) to \(u\). The unused corner \(v\) distinguishes the two
possible faces on the same directed hub edge. Each such choice gives
exactly one pair of dice edges. Initially there are twelve choices.

After any pair, place the new tip at \(0\), its predecessor hub at
\(b=(-1,0)\) and the unused corner of the incoming triangle at
\(c=(-1,1)\). The change **from new coordinates to old** for the
just-executed move is
\[
       F_{u,v}(x,y)=(1+x)u+yv .
\]
It maps \(0,b,c\) to \(u,0,v\), respectively. The linear part is an
isometry of the triangular lattice since \(u,v\) are consecutive
unit directions forming a lattice basis. In particular the six
directions map to \(\pm u,\pm v,\pm(v-u)\), with cyclic order preserved
or reversed. This justifies repeated use of the same local rule including
reflections. The frame is fixed once the past walk is fixed.

At a noninitial hub the two moves with \(u=b\) hit the predecessor,
and \((c,b)\) uses the incoming face. On removing those three choices
the ordered list of surviving index pairs is
\[
 (0,1),\ (0,5),\ (1,2),\ (1,0),\ (2,1),\
 (4,5),\ (4,3),\ (5,0),\ (5,4).
\]
We only need that every genuine continuation occurs among them.
For instance an unused corner may itself be a visited hub, which is
allowed because the walk does not go to it.

## 3. A sufficient finite certificate

A row \(i\) consists of a set \(S_i\) of hub offsets, a positive integer
\(w_i\), and a successor index for each of the nine ordered moves.
The first row has \(S_1=\{b\}\). The intended invariant is that every
site in \(S_i\) has been visited before the current hub, in the current
coordinates. No assertion that the rest of the lattice is vacant is made.

* If \(u\in S_i\), omit the move, encoded by successor zero.
* Otherwise the successor must be a row \(j\) with
  \[
          F_{u,v}(S_j)\subseteq S_i\cup\{0\}.
          \tag{1}
  \]
* Write \(M_{ij}\) for the number of moves with successor \(j\).
  For fixed positive integers \(P,Q\) check at every row
  \[
            Q\sum_j M_{ij} w_j\le P w_i .
            \tag{2}
  \]
  This is a sum over individual moves even when their successors coincide.

After the first pair, row 1 satisfies the invariant. If it holds at row
\(i\), any genuine next pair avoids \(S_i\). Equation (1) ensures the
invariant holds at its successor, since the old tip now belongs to the
past. Induction covers all walks, with no requirement that every row be
reachable or every listed continuation feasible. For any fixed first
pair, a sequence of labeled moves reconstructs the actual walk by composing
the displayed coordinate changes. Thus the branching counts do not
identify distinct walks that happen to reach the same state.

In particular for \(m\ge0\),
\[
   E_{m+1}\le 12 (M^m\mathbf{1})_1
       \le 12 (M^m w)_1
       \le 12 w_1 (P/Q)^m .
       \tag{3}
\]
Here \(\mathbf{1}\le w\) and multiplication by a nonnegative matrix
preserves entrywise inequalities, so the last inequality follows by
induction from (2). No spectral approximation, irreducibility or
convergence of a numerical iteration is needed. Taking roots of order
\(2m+2\) proves \(\mu\le\sqrt{P/Q}\). The Lean proof performs this
induction directly on the exact walk recursion.

## 4. The finite step

Each line of a certificate has eleven fields. In order they are the
hexadecimal mask for \(S_i\), the decimal weight, and the nine decimal
successor indices in §2 order. Rows are numbered from 1. Bits are
numbered from 0, least significant first. For ring \(r=1,\dots,6\)
take \(i=0,\dots,5\) and, for each \(i\), take \(s=0,\dots,r-1\)
in order. The corresponding offset is
\((r-s)d_i+s d_{i+1}\). These rings exclude the origin. There is
no assumption that all previously visited points on the rings are stored.

The exact checked instances have \(Q=10^{12}\) and \(P=a^2-1\).

| Witness | Rows | \(a\) | Reproduce the integer inequalities |
|---|---:|---:|---|
| [large.cert](large.cert) | 48,000 | 2,794,375 | `./run python3 check.py large.cert 2794375` |
| [small.cert](small.cert) | 3,447 | 2,799,798 | `./run python3 check.py small.cert 2799798` |

[check.py](check.py) is a self-contained verification of (1)–(2),
the start condition, positivity and successor ranges. It constructs the
fan by splitting coordinate squares along a diagonal, walks the rings
in order, and tests the affine image of every remembered point directly.
It uses unbounded integers. The [Lean check](lean/faithfulness.md)
computes the local checks separately and proves their implication for
the limit. Since \(P<a^2\), (3) gives strict bounds at the indicated
millionths.

## 5. How the witnesses were found

The larger search starts with the singleton back site. It proposes
memories by shifting current remembered sets into the next frame,
including the old tip and clipping to six rings. For each available move
it indexes all proposed subsets of that shifted set in a trie. Given
approximate weights, a policy chooses a cheapest compatible subset.
The search alternates this choice with power iterations. To reduce the
pool it estimates how much worse a second choice would be, weighted by
estimated incoming mass. Reinjecting a little mass at the start keeps
transient early states useful. The smaller search starts from four rings
and uses chains of single-site deletions. Both searches are heuristic.
Floating-point calculations select witnesses only. Sections 1–4 and
the supplied integers suffice without running either search.

The walk projection and oriented frame were suggested in
shortlist item 3 (unpublished note). The transfer-matrix tradition
includes [Alm](https://doi.org/10.1088/0305-4470/38/10/001).
[Pönitz and Tittmann](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v7i1r21/pdf/)
used finite-memory automata. In particular the justification for dropping
visited sites, alternatives selected by policy iteration and integer
positive-vector certification follow the approach of
[Juan Hernandez](https://zenodo.org/records/24624179), developed further
in [Hernandez's December paper, §§2–4](https://zenodo.org/records/24986341).
We claim the dice bound, without a priority claim for these general methods.
