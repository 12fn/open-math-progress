# Cup stacking on complete binary trees: targets other than the root

This note continues `../proof.md` (Theorem A: the root of T_h is solvable for every h >= 3; Theorem B: every vertex of
T_4, T_5, T_6 is solvable). It is about Conjecture 5.1 of Veselovac (final thesis, J. J. Strossmayer University of
Osijek, 2022) = Conjecture 30 of Fay-Hurlbert-Tennant (Discrete Math. 347 (2024) 114097, arXiv:2310.06192), in its
correct form:

> **Conjecture.** For every h >= 4, every vertex of the complete binary tree T_h is a solvable target.

**What is proved here.**

* **Theorem D (all vertices, small heights).** Every vertex of T_h is solvable for every 4 <= h <= 14.
  For these h the proof is a plain replay: an explicit move list for every depth was generated and checked move by
  move (lists for T_7, ..., T_12 are stored).
* **Theorem C (bounded depth, all heights).** For every h >= 4, every vertex of T_h of depth at most 14 is solvable.
* **Theorem R (reduction).** The Conjecture follows from the statement "X(m, c) holds for all m >= 14 and
  2 <= c <= m + 2" about a one-sided *export problem* (Section 2), and for each fixed c that statement is a finite
  problem (four consecutive values of m).

**What is not proved.** The Conjecture itself. Vertices of depth > 14 in T_h, h > 14, are open; in particular the
leaves. Section 6 explains where the method stops.

**Status of the ingredients.** Theorems C and D are computer-assisted. The paper part consists of Lemmas 0-4 below
(each a few lines) and of the following results of `../proof.md`, which was audited once (`../audit-opus/REPORT.md`,
verdict "sound") but is unrefereed: Lemmas 2.1-2.3, the Mix Lemma (Lemma M), and, only for trees of height above
about 2000, Theorem A and Corollary 7.3 (the Step Theorem). Every finite statement is checked by `check.py` in this
directory (plain Python 3, standard library only, exact integer arithmetic), which shares no code with the search
programs and none with `../checker.py`. The finite statements are labelled **[K n]** and listed in Section 5.

## 0. Rules and notation

As in `../proof.md`, Section 0. A position puts a non-negative number of cups on each vertex of a tree. A move takes
the whole stack of a vertex u, of size k >= 1, onto a vertex v; it is legal iff

* (R1) v is non-empty, and
* (R2) dist(u, v) = k.

Initially every vertex of T_h carries one cup. A vertex r is *solvable* if some sequence of legal moves ends with all
cups on r. T_h has root at depth 0 and leaves at depth h; the *height* of a vertex is h minus its depth. Automorphisms
of T_h act transitively on each depth level, so solvability depends only on the depth of r. We write

    A(h, t):   the vertices of depth t of T_h are solvable        (0 <= t <= h).

Vertices are numbered as in a binary heap (root 1, children of v are 2v and 2v + 1); the vertex 2^t has depth t.
For a vertex s of a tree, D(s) denotes s together with its descendants.

Known: A(0,0), A(1,0), A(1,1), A(2,1), A(3,0), A(3,2), A(3,3) hold and A(2,0), A(2,2), A(3,1) fail (thesis; `../proof.md`
[C1]). A(h, 0) holds for all h >= 3 (Theorem A of `../proof.md`). A(h, t) holds for h = 4, 5, 6 and all t (Theorem B there).

## 1. Tools taken from `../proof.md`

**Lemma 2.2 (locality) and Lemma 2.3 (the target never moves)** are used in the following combined form.

**Lemma 0 (transport).** Let G and G' be trees, W a set of vertices of G, and phi : W -> V(G') injective with
dist_G'(phi(x), phi(y)) = dist_G(x, y) for all x, y in W. Let M be a sequence of moves of G, legal from a position P,
all of whose sources and targets lie in W, and let S be the set of vertices that occur as a source in M. Let P' be a
position of G' with P'(phi(x)) = P(x) for x in S and P'(phi(x)) >= P(x) for x in W \ S. Then phi(M) is legal from P'.
It changes only the stacks on phi(W), and the number of cups it adds to (or removes from) phi(x) is the number M adds
to (or removes from) x.

*Proof.* Play the two games in parallel. By induction on the number of moves made, the stack on phi(x) equals the
stack on x for every x in S, and is at least as large for x in W \ S (the same cups are added on both sides, and
vertices outside S never lose cups). So for a move u -> v of M with stack size k: phi(u) carries k cups, phi(v) is
non-empty (R1), and dist(phi(u), phi(v)) = dist(u, v) = k (R2). QED

In all applications below the only vertex with P' > P is a vertex that collects cups (the target r, or the sink).

**Bands.** Fix K >= 0. In a complete binary tree, the *band* is the set of vertices of height <= K, a *block* is D(b)
for a vertex b of height K, and an *object of type (a, j)* is a stack of size a >= 1 on a vertex of height j <= K; its
*weight* is a + j.

**Definition B (band conversion).** For integers w >= 1, K >= 0, Lam >= K we say that B(w, K, Lam) holds if there is a
sequence of moves in T_Lam, legal from one cup on every vertex and with all sources and targets of height <= K, after
which every non-empty stack on a vertex of height j <= K has size exactly w - j. (All objects have weight w.)

Facts. (i) The same moves can be played in D(s) for any vertex s of height Lam in any complete binary tree
(Lemma 0; heights and distances inside D(s) are those of T_Lam). (ii) B(w, K, Lam) implies B(w, K, Lam + 1)
(play it below both children of the root).

Sources of band conversions:

* *Certificates.* A **band certificate** for (w, K) at level Lam is the data of Definition 3.1 of `../proof.md`
  ("shave certificate") with the single change that L0 = K is allowed (one block, c_1 = 1) and with Lmax = Lam
  not required to be at most w: integers K <= L0 <= Lam, L1; base options (P_t, c_t, M_t) with sum c_t = 2^(L0-K);
  steps (L, (b, j), i, k, u) with L0 < L <= Lam, 0 <= i, j <= K, k, u >= 1. With unit(L) = 2^max(0, L-1-L1),
  a = 2L - i - j and n = u * unit(L), define X_(L0) = sum_t c_t P_t and

      X_L = 2 * (X_(L-1) - used_L + made_L),
      used_L(b, j) = sum of n over steps (L, (b, j), i, k, u)  +  sum of k * n over steps of level L whose mover type (a, i) is (b, j),
      made_L(b + k a, j) = sum of n over steps (L, (b, j), i, k, u).

  It is *valid* if (1) each M_t is legal in T_K from one cup per vertex and leaves the population P_t; (2) a >= 1 for
  every step; (3) used_L <= X_(L-1) pointwise for every L; (4) every type in X_Lam has weight w.
  **Lemma S.** A valid band certificate for (w, K) at level Lam gives B(w, K, Lam). Moreover, if Leff is the largest
  level of a step (Leff = L0 if there are no steps), it gives B(w, K, Leff).
  *Proof.* This is Lemma 3.2(a) of `../proof.md`; its proof is by induction on L from L0 to Lam and does not use
  L0 > K or Lam <= w (for L0 = K the base case is one block played by M_1). In short: if both child subtrees of a
  vertex s of height L carry the population X_(L-1), reserve in each of them, for every step, n receivers of type
  (b, j) and k n movers of type (a, i), all distinct (possible by (3)); a mover below one child and a receiver
  below the other are at distance (L - i) + (L - j) = a (Lemma 2.1), the mover has size a, so each receiver can take
  k movers of its step from the other side. For the last sentence: X_Lam = 2^(Lam-Leff) X_Leff has the same types as
  X_Leff, so the certificate cut off at level Leff is valid. QED
* *States.* A state (v, l, n) of `../proof.md` (Definition 4.1) is exactly a witness of B(v, 3, l). States are
  produced there by Lemma M from *mix certificates* (Definition 4.3), and:
  **Corollary 7.3 of `../proof.md`.** For every v >= 1000 there is a state (v, l, n) with 4 l <= v + 16.

**[K1]** `check.py` verifies 310 band certificates (101 new ones in `sc/`, the others are the shave certificates
of `../certs/` and `../certs_state/`) and the 2009 mix certificates of `../mixc/` against Definitions 3.1 / 4.3,
with its own code. Let lev(w, K) be the smallest Lam for which B(w, K, Lam) is obtained in this way (infinite if none).
Result used below: lev(w, 3) is finite for every 76 <= w <= 2020.

## 2. Export problems

**Definition Z.** Let m >= 0, l >= 0, c >= l + 1. The *host* H(m, l, c) is the tree consisting of a path
a_0, a_1, ..., a_c and a copy of T_m whose root is g = a_c. The *sink* is a_0, the *tail* is {a_(c-l), ..., a_(c-1)}
(the l vertices directly above g). Z(m, l, c) is the statement: from the position with one cup on every vertex of
T_m, of the tail and on the sink, and no cup on a_1, ..., a_(c-l-1), there is a sequence of legal moves, none of which
has source a_0, that ends with all cups on a_0.

Empty vertices stay empty (R1), so such a sequence uses only T_m, the tail and the sink. By Lemma 0 the same moves
work if the sink carries any larger number of cups. A vertex x of T_m at depth d below g is at distance c + d from
the sink. We write X(m, c) := Z(m, 1, c) ("T_m together with the parent of its root, exported to a vertex at distance c
from the root of T_m") and Y(m, c) := Z(m, 0, c).

In heap coordinates: a_i = 2^i, T_m = D(2^c) truncated at height 0; `check.py` uses these.

**Lemma 1 (descent to the target).** Let 1 <= l <= t <= h. Suppose that A(h-l, t-l) holds, that Z(h-1, l, t+1) holds,
and that Y(h-1-d, t+1-d) holds for d = 1, ..., l-1. Then A(h, t) holds.

For l = 1 this reads: A(h-1, t-1) and X(h-1, t+1) imply A(h, t).

*Proof.* Let r have depth t in T_h and let rho = p_0, p_1, ..., p_t = r be the path from the root to r. For d < t let
g_d be the child of p_d that is not on the path; D(g_d) is a complete binary tree of height h-1-d, and g_d is at
distance t - d + 1 from r. The vertex set of T_h is the disjoint union of D(p_l), of {p_0, ..., p_(l-1)} and of
D(g_0), ..., D(g_(l-1)).

Step 1. D(p_l) is a copy of T_(h-l), closed under paths, in which r has depth t - l. By A(h-l, t-l) and Lemma 0 there
are legal moves inside D(p_l) after which all cups of D(p_l) are on r. Nothing else is touched.

Step 2. For d = l-1, l-2, ..., 1: map the host H(h-1-d, 0, t+1-d) to T_h by sending a_i to the vertex of the path at
distance i from r (so a_0 -> r and a_(t-d) -> p_d) and its tree to D(g_d). This is an isometric embedding (the path from
r to p_d continues by the edge p_d g_d into D(g_d)). By Y(h-1-d, t+1-d) and Lemma 0 (applied to W = the sink and the
tree; r is never a source and may carry any positive number of cups; the cups on the path vertices are irrelevant
because these vertices are not in W) all cups of D(g_d) can be moved to r.

Step 3. Map the host H(h-1, l, t+1) to T_h in the same way: a_i -> the path vertex at distance i from r, tree -> D(g_0).
Its tail {a_(t+1-l), ..., a_t} is mapped onto {p_(l-1), ..., p_0}, which still carry one cup each. By Z(h-1, l, t+1) and
Lemma 0 all cups of p_0, ..., p_(l-1) and of D(g_0) can be moved to r. Now every cup is on r. QED

**Lemma 2 (shaving).** Let 0 <= K < m and c >= l + 1. If B(m + c, K, Lam) holds for some Lam <= m and Z(m-K-1, l, c)
holds, then Z(m, l, c) holds.

*Proof.* In the host H(m, l, c) call the vertices of T_m of height <= K *bottom vertices*. The sets D(s), s a vertex
of T_m of height Lam, are disjoint and contain all bottom vertices. Play the band conversion in each of them (Fact (i);
Lemma 2.2). Now every non-empty bottom stack has height j <= K and size m + c - j; its depth below g is m - j, so its
distance to the sink is c + m - j, its size. The sink is non-empty. Hence all bottom stacks jump to the sink. No
other vertex has been touched. The vertices of T_m of height > K form a copy of T_(m-K-1) with root g; together with
the path a_0 ... a_c this is the host H(m-K-1, l, c), isometrically embedded, in its initial position except that the
sink carries more cups. By Z(m-K-1, l, c) the remaining cups can be moved to the sink. QED

**Lemma 3 (splitting).** Let m >= 1 and c >= l + 1. If Z(m-1, l+1, c+1) and Y(m-1, c+1) hold, then Z(m, l, c) holds.

*Proof.* Let g_1, g_2 be the children of g in H(m, l, c). The path a_0 ... a_c g_1 with the tree D(g_1) is a host
H(m-1, l+1, c+1): its tail is g together with the old tail. The path a_0 ... a_c g_2 with D(g_2) is a host
H(m-1, 0, c+1). Their vertex sets (tail and tree) are disjoint and cover the tail and the tree of H(m, l, c). Play the
first, then the second (Lemma 0: only the sink is shared, and it only gains cups). QED

**Lemma 4 (tall trees).** Let c >= l + 1 and m >= 4 with m + c >= 1000 and c <= 3m - 16. If Z(m-4, l, c) holds,
then Z(m, l, c) holds.

*Proof.* By Corollary 7.3 of `../proof.md` there is a state of weight v = m + c at a level Lam with
4 Lam <= v + 16 = m + c + 16 <= 4m. So B(m + c, 3, Lam) holds with Lam <= m; apply Lemma 2 with K = 3. QED

Lemma 1 with l = 1, iterated, gives for 0 <= t <= h and e = h - t:

    A(h, t)  follows from  A(e, 0)  and  X(e + i - 1, i + 1)  for  i = 1, ..., t.                         (2.1)

(The subtree below the target is collected by a root solution; the i-th ancestor of the target, together with the
subtree hanging off it, is exported to the target, which is at distance i + 1 from the root of that subtree.)

## 3. The theorems

All finite hypotheses are established by `check.py`, which builds the following tables bottom-up.

* **Table Z** [K3]: Z(m, l, c) is entered if (a) an explicit move list for it is stored and replays correctly in the
  host ("direct", [K2]); or (b) for some K in {1, 2, 3}: m - K - 1 >= 0, Z(m-K-1, l, c) is in the table and
  lev(m + c, K) <= m (Lemma 2 with Lemma S / Lemma M and Fact (ii)); or (c) Z(m-1, l+1, c+1) and Z(m-1, 0, c+1) are in
  the table (Lemma 3). Range: l <= 6, m + c <= 2020.
* **Table R** [K4]: root-solvability A(h, 0) for h <= 2020, h != 2, re-derived from explicit root solutions for
  h in {1, 3, 4, 5, 6, 7} and the rule "B(h, K, Lam) with K < h, Lam <= h, and A(h-K-1, 0) imply A(h, 0)". (This is
  Lemma 3.2(b) with Theorem 3.3 of `../proof.md`: after the band conversion every band stack has size h - j = its depth
  and jumps to the root, which has height h > K and is untouched; the vertices of height > K form a copy of T_(h-K-1)
  with the same root. The table is [C5] of `../proof.md`, recomputed with independent code.)
* **Table A** [K5]: A(h, t) is entered if t = 0 and h is in table R; or an explicit solution is stored (those of
  `../certs_allv/`, h <= 6, replayed here); or, for some 1 <= l <= min(6, t), the hypotheses of Lemma 1 are in the
  tables: A(h-l, t-l), Z(h-1, l, t+1) and Z(h-1-d, 0, t+1-d) for d = 1..l-1.

For m >= 0 and c >= 2 write **G(m, c)** for the statement "for some 1 <= l <= min(6, c-1): Z(m, l, c) and
Y(m-d, c-d) for d = 1..l-1 are in table Z". G(h-1, t+1) is the export hypothesis of Lemma 1 for the pair (h, t);
X(m, c) in the table implies G(m, c) (l = 1).

**Theorem D.** For every h with 4 <= h <= 14 and every t with 0 <= t <= h, A(h, t) holds.

*Proof.* [K5]: all these pairs are in table A. QED

[K6] makes this independent of Lemmas 0-3, of Lemma S and of the table logic: for every pair (h, t) with 4 <= h <= 14
the chain was expanded into an explicit list of 2^(h+1) - 2 moves on T_h, and the list was replayed move by move under
(R1), (R2), ending with all cups on the vertex 2^t. (The lists for h = 7, ..., 12 are stored in `explicit/`; the others
are regenerated by `python3 check.py explicit 16`, which does the same for all available chains up to T_16.)

**Theorem C.** Let D = 14. For every h >= 4 and every 0 <= t <= min(D, h), A(h, t) holds.

*Proof.* [K7] establishes, with HB = 12:

1. for every c with 2 <= c <= D + 1: G(m, c) holds for every m with HB <= m <= 2020 - c, and Z(m, 1, c) is in table Z
   for the four values m = 2017 - c, ..., 2020 - c;
2. A(h, t) is in table A for all 4 <= h <= max(HB + 1, D + 3) and 0 <= t <= min(D, h).

*Claim 1: for all 2 <= c <= D + 1 and all m >= HB, the export hypothesis of Lemma 1 for (h, t) = (m + 1, c - 1) holds
with some run length l <= c - 1.* For m <= 2020 - c this is G(m, c). For m > 2020 - c we show X(m, c) (the case l = 1)
by induction on m using Lemma 4 with l = 1: m + c >= 2021 >= 1000, c <= D + 1 <= 3m - 16, and X(m-4, c) holds by 1
(if m - 4 <= 2020 - c, since then m - 4 >= 2017 - c) or by induction.

*Claim 2: A(h, t) holds for all h >= 4 and 0 <= t <= min(D, h).* Strong induction on h. For h <= max(HB + 1, D + 3)
this is 2. Let h > max(HB + 1, D + 3). For t = 0 it is Theorem A of `../proof.md`. For 1 <= t <= min(D, h) take the run
length l <= t given by Claim 1 for m = h - 1 >= HB and c = t + 1 <= D + 1. Then h - l >= h - D >= 4 and
0 <= t - l <= min(D, h - l), so A(h-l, t-l) holds by induction. The other hypotheses of Lemma 1 are Claim 1. QED

*Dependencies.* For h <= 2020 - D the proof of Theorem C uses only certificates checked here, Lemmas 0-3, Lemma S and
Lemma M (the root case A(e, 0), e <= 2020, comes from table R). For larger h it uses Theorem A and Corollary 7.3 of
`../proof.md`, i.e. the Step Theorem.

**Theorem R (what remains).** (a) If X(m, c) holds for all m >= 14 and all 2 <= c <= m + 2, then the Conjecture holds.
(b) Let c >= 2 and m_1 >= max(4, (c + 16)/3, 76 - c). If X(m, c) holds for the four values m = m_1, ..., m_1 + 3, then
X(m, c) holds for every m >= m_1.

*Proof.* (a) By Theorem D, A(h, t) holds for 4 <= h <= 14. For h > 14 use induction on h and Lemma 1: A(h, 0) is
Theorem A; for t >= 1, A(h-1, t-1) holds by induction and X(h-1, t+1) is assumed (m = h - 1 >= 14, c = t + 1 <= m + 2).
(b) [K8]: for every 76 <= v <= 2020 the tables contain a state of weight v at a level Lam with 4 Lam <= v + 16; for
v >= 1000 this is Corollary 7.3. So for m >= m_1 + 4 there is B(m + c, 3, Lam) with 4 Lam <= m + c + 16 <= 4m, and
Lemma 2 with K = 3 reduces X(m, c) to X(m-4, c). QED

So for each fixed c the family X(m, c), m >= m_1, is a finite problem; what is missing for the Conjecture is a way to
produce these base cases for all c at once, i.e. to handle pairs (m, c) with c > 3m - 16: see Section 6.

## 4. How the certificates were found (not needed for correctness)

* `zs.py`, `xs.py`: explicit solutions of Z(m, l, c) for m <= 5 (occasionally 6) by a CP-SAT model of the merge
  forest (each vertex chooses the vertex it jumps to; the jump length must equal 1 + the total length of the jumps
  into it). "Infeasible" answers of the solver are recorded in `*.inf` files only as search information; nothing in
  the proofs depends on them.
* `gen.py`, `minlev.py`, `tgt.py`: band certificates of small weight at low level by an integer program over the
  level-by-level merge counts of Definition 3.1 (block populations from `../blocks*.pkl`).
* `build_explicit.py`: writes the explicit move lists in `explicit/` using the expansion routine of `check.py`.

Lemma 3 is what makes the small cases cheap: a tree T_m with tail is cut into its two halves, the left one inheriting
the tail plus the old root, so that every search runs on fewer than 70 vertices.

## 5. The finite computations

All by `python3 check.py` (about 1 s). `python3 check.py explicit 16` adds [K6].

| # | Statement | Data |
|---|-----------|------|
| K1 | 310 band certificates valid (Definition 3.1 with L0 >= K); 2009 mix certificates valid (Definition 4.3), processed in increasing weight, each using only states verified before | `sc/`, `../certs/`, `../certs_state/`, `../mixc/` |
| K2 | 331 explicit solutions of export problems Z(m, l, c) replay in the host under (R1), (R2), the sink never moving, all cups ending on the sink | `zc/`, `xc/` |
| K3 | table Z (rules (a), (b), (c) of Section 3) | computed |
| K4 | table R: A(h, 0) for h <= 2020, h != 2 | `../certs/direct_h*.json` and K1 |
| K5 | table A; Theorem D: all (h, t) with 4 <= h <= 14 | 24 explicit solutions of `../certs_allv/` (replayed) and K2-K4 |
| K6 | for 4 <= h <= 16, every available chain of K5 expanded into an explicit move list on T_h and replayed (complete for h <= 14); the stored lists `explicit/h{7..12}_t*.json` replayed | `python3 check.py explicit 16` |
| K7 | hypotheses 1, 2 of Theorem C for D = 14, HB = 12; also A(h, t) in table A for all 4 <= h <= max(HB + 1, D + 3), t <= min(D, h) | computed from K3, K5 |
| K8 | for 76 <= v <= 2020 a verified state of weight v at level Lam with 4 Lam <= v + 16 | K1 |

The values mG(c) printed by the program (G(m, c) established for all mG(c) <= m <= 2020 - c):

    mG(2)=0, mG(3)=2, mG(4)=1, mG(5)=3, mG(6)=2, mG(7)=2, mG(8)=3, mG(9)=4, mG(10)=4, mG(11)=6, mG(12)=4, mG(13)=3, mG(14)=11, mG(15)=12, mG(17)=19

## 6. Where the method stops, and what a proof of the Conjecture needs

By (2.1) a target of depth t and height e in T_h needs X(m, c) for c = 2, ..., t + 1 and m = e + c - 2; so the pairs
that matter are 2 <= c <= m + 2, and a leaf needs the whole diagonal c = m + 2: the subtree T_m hanging off the
path to the leaf must be turned into stacks of weight 2m + 2.

Lemma 2 with K = 3 turns the bottom band of T_m into objects of weight m + c provided a state of that weight exists at
a level <= m. The states of `../proof.md` are built by merging two objects of half the weight across a subtree of
height about a quarter of the weight, so their level is about (m + c)/4; this is <= m iff c <= 3m (up to constants).
Repeating, X(m, c) is reduced to X(m - 4q, c) as long as c <= 3(m - 4q) - 16, i.e. down to a tree of height about c/3
that has to be turned into stacks of weight about 4/3 c: Theorem R(b). For bounded c this ends in finitely many
small cases, which is Theorem C. For c comparable to m (deep targets) it ends at height about m/3, and there the
bottom band would need a state of weight about 4k in a tree of height k, i.e. at a level below a quarter of its weight;
further up the ratio weight / level grows without bound (the top log_2 c layers hold fewer than c cups per subtree).
Two things are therefore missing for the Conjecture:

1. band conversions B(v, 3, Lam) (or with thicker bands) at levels Lam much smaller than v/4, down to about
   2 log_2 v, for all v. Small examples exist (weight 32 at level 6, weights 15 to 18 at level 4, [K1]); they use
   receivers that absorb several movers. The number n of objects must satisfy v - 3 <= 15 * 2^(Lam-3) / n <= v,
   so for K = 3 conversions cannot exist for all v at levels below about 2 log_2 v (remark, not used).
2. a construction for the top O(log c) layers of the exported tree, where no single band can be converted on its own.

Neither is attempted here. In the tables the limit shows up as the first missing entries: T_15: depths [15]; T_16: depths [15, 16]; T_17: depths [15, 16, 17]. The smallest c for which G(m, c) is not established for all large m is c = 16: the small cases Z(5, l, c) it needs were not found by the search within its time limits (they are not known to be unsolvable).

## 7. Where to look for mistakes

1. Lemma 1: the identification of the host of X(h-1, t+1) inside T_h (sink = target, tail = root of T_h, tree = the
   half not containing the target). The explicit replays [K6] exercise exactly this composition for h <= 16.
2. Lemma 2 for l >= 1 and Lemma 3: that the tail is unaffected by the shaving step and is handed to the left half in
   the splitting step. Also exercised by [K6] (every rule occurs in the expanded chains; see the counts printed by
   `check.py explicit`).
3. For m + c > 2020 Theorem C rests on Corollary 7.3 of `../proof.md` (Step Theorem), and for h > 2020 on Theorem A.
   Those were audited once and are unrefereed.
4. `check.py` re-implements the verification of Definitions 3.1 and 4.3 of `../proof.md` rather than importing
   `../checker.py`; the two programs agree on the set of root-solvable heights up to 2020 (only h = 2 missing).
5. The allowance L0 = K in band certificates is new here (Lemma S); certificates using it are among those expanded in [K6].
6. Novelty was not re-checked for this note beyond what `../audit-opus/REPORT.md` reports (no proof of the root case
   or of the conjecture in the literature as of 2026-12-18; Fay-Hurlbert-Tennant report computer verification only for
   very small h). No systematic literature search was done.
