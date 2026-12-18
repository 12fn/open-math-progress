# Cup stacking (frog jumping) on complete binary trees: the root of T_h is solvable for every h >= 3

**What this document claims.**

* **Theorem A.** The root of the complete binary tree T_h is a solvable target for every h >= 3 (and for h = 0, 1;
  not for h = 2). This is the root case of Conjecture 5.1 of Veselovac / Conjecture 30 of Fay-Hurlbert-Tennant.
* **Theorem B.** Every vertex of T_h is a solvable target for h = 4, 5, 6.

The proof of Theorem A is computer-assisted: a pencil-and-paper induction (Sections 2-4, 6, 7) whose base cases
and whose finitely many numerical hypotheses are verified by a small independent program (`checker.py`, plain
Python, exact integer / rational arithmetic). Every finite computation is labelled **[C n]** and listed in Section 9
with the command that re-runs it.

**What it does not claim.** Non-root vertices for h >= 7 are not settled (Section 10). The argument was written and
checked by one author in one day and has not been refereed; Section 11 lists the places a referee should look at first.

## 0. The game and the conjecture

Sources read for the rules: A. Veselovac, MSc thesis (Zagreb 2022), Sections 1 and 5; Fay, Hurlbert, Tennant,
"Cup stacking in graphs", Discrete Math. 347 (2024), arXiv:2310.06192, Section 1 and Conjecture 30; MathOverflow 370694
and Math.SE 3800570 (questions by the thesis author); Gregor, Merino, Mütze, Verciani (lists trees as open).
They agree on the following rules.

**Game.** G is a finite connected graph. Initially every vertex carries one cup (frog). A *stack* is the set of
cups on a vertex; its *size* is the number of cups. A move takes the whole stack of a vertex u, of size k >= 1,
and puts it on a vertex v, where it merges with the stack of v. The move is legal iff

* (R1) v is non-empty, and
* (R2) dist_G(u, v) = k exactly.

A vertex r is *solvable* (a solvable target) if some sequence of legal moves ends with all |V(G)| cups on r.

**Trees.** T_h is the complete binary tree of height h: 2^(h+1) - 1 vertices, root at depth 0, leaves at depth h.
The *height* of a vertex is h minus its depth (leaves: height 0; root: height h). Automorphisms of T_h act
transitively on each depth level, so solvability of a vertex depends only on its depth.
Vertices are numbered as in a binary heap: root 1, children of v are 2v and 2v+1.

**Known (thesis, Section 5).** T_1: every vertex solvable. T_2: only the depth-1 vertices. T_3: every vertex except
those of depth 1. (Re-derived here by exhaustive search, [C1].) The thesis reports root solutions found by hand
for h <= 20 and states:

**Conjecture 5.1 (Veselovac).** For every h >= 4, every vertex of T_h is solvable.

Fay-Hurlbert-Tennant restate it as their Conjecture 30. As printed there the range of h includes small heights for
which the statement is false (T_2 root, T_3 depth 1); the correct form is h >= 4.

## 1. Overview of the proof of Theorem A

1. *Shaving* (Section 3; the idea is in the thesis). If the cups of the bottom K+1 layers of T_h can all be sent to
   the root without touching the other vertices, then root-solvability of T_h follows from that of T_(h-K-1).
2. *The level game* (Sections 3, 4). Two stacks sitting at heights i, j in different halves of a subtree of height L
   are at distance 2L - i - j. So a stack of size a at height i ("an object of type (a, i)", of *weight* a + i) can
   jump across the subtree of height L exactly onto stacks at height j = 2L - a - i. An object of weight h can jump to
   the root. The task becomes a bookkeeping problem about multisets of types, level by level, with no reference to
   individual vertices. With K = 3, a *state of weight v at level l* is a way to turn the bottom 4 layers of T_l
   into objects that all have weight v.
3. *Mixing* (Lemma M, Section 4). Take states for several consecutive weights v0, v0+1, ..., place them in the
   2^N subtrees of height l below a vertex of height l + N in chosen proportions, and pair every object with an object
   in the opposite half at the right level so that the merged object has weight h = 2 v0 + d. If every object is
   used exactly once this is a state of weight h, at a level of about h/4. The conditions are a small integer
   transportation problem on a graph with at most 24 nodes.
4. *Explicit range* (Section 5). States for 3 <= ... small weights come from an integer program; from them 2009 mix
   certificates give states for every weight up to 2020. All are checked with exact integers [C3-C5].
5. *Induction step* (Sections 6, 7). If the states of all weights in [1000, h) are *good* (level at most
   v/4 + 4, and the four heights 0..3 each carry a fraction within 1/5000 of 1/4 of the objects), then a good
   state of weight h exists: the transportation problem has an explicit real solution given by a fixed rational
   matrix applied to the data, which stays non-negative for all near-uniform inputs; the mixing proportions are
   corrected on a dyadic grid to keep the output uniform; and a real solution is rounded to an integer one.
   The finitely many inequalities needed are verified in exact rational arithmetic [C7]; the base range
   [1000, 2007] of good states is part of the explicit range [C6].

## 2. Three elementary lemmas

**Lemma 2.1 (distance).** Let S be the subtree of T_h formed by a vertex s of height L and its descendants.
Let x, y lie below different children of s, at heights i and j. Then dist(x, y) = (L - i) + (L - j) = 2L - i - j.

*Proof.* The x-y path passes through their lowest common ancestor, which is s; the distance from s to a descendant
of height i is L - i. QED

**Lemma 2.2 (locality).** Legality of a move u -> v depends only on the current size of the stack on u, on
whether v is non-empty, and on dist(u, v). Hence if move sequences A and B touch disjoint sets of vertices (as sources
or targets) and each is legal when played alone from a position P, then A followed by B is legal from P and produces
on the vertices of A the result of A and on those of B the result of B.

*Proof.* Immediate from (R1), (R2): a move changes only the stacks on its two end vertices. QED

**Lemma 2.3 (the target never moves).** Let r be solvable in G by the move sequence M. Then no move of M has source
r. Consequently M is still legal and still ends with all cups on r if initially r carries any number c >= 1 of cups
(and every other vertex one cup).

*Proof.* If a move had source r, r would be empty afterwards; an empty vertex is never the target of a later move
(R1) and never a source, so r would stay empty, a contradiction. So r is only ever a target. The sizes of all other
stacks are then independent of c and r is non-empty throughout, so (R1), (R2) hold for every move as before. QED

## 3. Shaving the bottom K+1 layers

Fix h and 0 <= K < h. *Bottom vertices* are the vertices of height <= K. A *block* is the subtree formed by a vertex
of height K and its descendants (a copy of T_K). For a vertex s of height L >= K write S(s) for the set of bottom
vertices among s and its descendants; S(s) is a union of 2^(L-K) blocks and initially contains
2^(L-K) (2^(K+1) - 1) cups.

An *object of type (a, j)* is a non-empty stack of size a on a bottom vertex of height j; its *weight* is a + j.
The *population* of a set of bottom vertices in a position is the multiset of the types of its non-empty stacks.
An object of weight h can jump to the root whenever the root is non-empty: its vertex has depth h - j = a.

**Definition 3.1 (shave certificate for (h, K)).** Data:

* integers L0, L1, Lmax with K < L0 <= Lmax <= h (L1 is only a scaling parameter for writing large numbers);
* *base options*: triples (P_t, c_t, M_t), t = 1..m, where c_t >= 1 with sum_t c_t = 2^(L0-K), M_t is a sequence of
  moves inside T_K, and P_t is a multiset of types;
* *steps*: tuples (L, (b, j), i, k, u) with L0 < L <= Lmax, 0 <= i, j <= K, k >= 1, u >= 1.

Put unit(L) = 2^max(0, L-1-L1); for a step put a = 2L - i - j and n = u * unit(L). Define multisets X_L by
X_(L0) = sum_t c_t P_t and, for L0 < L <= Lmax,

    used_L(b, j)  = sum of n      over steps (L, (b, j), i, k, u)                       (as receiver)
                  + sum of k * n  over steps (L, (b', j'), i', k, u) with (2L - i' - j', i') = (b, j)   (as mover)
    made_L(c, j)  = sum of n over steps (L, (b, j), i, k, u) with b + k*a = c
    X_L = 2 * (X_(L-1) - used_L + made_L).

The certificate is *valid* if (1) every M_t is legal in T_K from one cup per vertex and leaves population P_t;
(2) a >= 1 for every step; (3) used_L <= X_(L-1) pointwise for every L; (4) every type in X_(Lmax) has weight h.

**Lemma 3.2 (soundness).** Given a valid shave certificate for (h, K):

(a) for every vertex s of height Lmax in T_h there is a move sequence, legal from the initial position and using
only vertices of S(s), after which the population of S(s) is X_(Lmax);

(b) there is a legal move sequence in T_h after which every bottom vertex is empty, every non-bottom vertex other
than the root still carries exactly its own cup, and the root carries all the other cups. No non-bottom vertex
other than the root is used, and the root is never a source.

*Proof.* Claim(L), L0 <= L <= Lmax: for every vertex s of height L there is a sequence Q_s using only vertices of
S(s), legal from the initial position, after which the population of S(s) is X_L.

Claim(L0): S(s) consists of 2^(L0-K) blocks. Use option t for exactly c_t of them and play M_t transported into the
block (a block is closed under paths, so distances are preserved, and heights inside a block equal heights in T_h).
Each is legal alone by (1), so by Lemma 2.2 the concatenation is legal and gives sum_t c_t P_t = X_(L0).

Claim(L-1) => Claim(L): let s have height L with children s', s''. Play Q_(s') and Q_(s'') (Lemma 2.2); both
S(s') and S(s'') have population X_(L-1). For each step (L, (b, j), i, k, u), with a, n as above, reserve in S(s')
n objects of type (b, j) (receivers) and k*n objects of type (a, i) (movers), and likewise in S(s''), all reserved
objects over all steps of level L being distinct; this is possible precisely by (3). Attach to each receiver in
S(s') exactly k movers of the same step in S(s''), and symmetrically, and move every mover onto its receiver.
Such a move is legal: the mover was reserved only as a mover, so it still has size a and stands at height i below one
child of s; its receiver stands at height j below the other child; by Lemma 2.1 their distance is 2L - i - j = a
(R2); the receiver is non-empty (R1). Afterwards each child subtree has population X_(L-1) - used_L + made_L (a
receiver of type (b, j) has become (b + k*a, j)), so S(s) has population X_L.

(a) is Claim(Lmax). For (b): the sets S(s), s of height Lmax, partition the bottom vertices. Play all Q_s
(Lemma 2.2). By (4) every non-empty bottom stack has size a and height j with a = h - j = its distance to the root.
The root has height h > K, is untouched and non-empty. So these stacks jump to the root one after the other. QED

**Theorem 3.3 (reduction).** Let 0 <= K < h. If there is a legal move sequence as in Lemma 3.2(b) and the root of
T_(h-K-1) is solvable, then the root of T_h is solvable.

*Proof.* The vertices of height > K form a copy T' of T_(h-K-1) with the same root, with the same distances as in
T_h. After the sequence all bottom vertices are empty, every vertex of T' has one cup except the root, which has
more. By Lemma 2.3 a solution of the root of T_(h-K-1) is legal here and brings everything to the root. QED

For h-K-1 = 0 the second hypothesis is vacuous. The reduction must never land on T_2.

## 4. States and the Mix Lemma (K = 3)

From now on K = 3: bottom vertices have heights 0..3, a block is a T_3 (15 cups), and objects have types (a, j),
0 <= j <= 3 (j is called the *kind*).

**Definition 4.1 (state).** For integers v >= 4, l >= 3 and a vector n = (n_0, n_1, n_2, n_3) of non-negative
integers, (v, l, n) is a *state* if there is a move sequence in T_l, legal from one cup per vertex and using only
vertices of height <= 3, after which the population of the vertices of height <= 3 consists of exactly n_j objects of
type (v - j, j) for j = 0..3 and nothing else. (All objects have weight v.)

Facts. (i) Counting cups: sum_j n_j (v - j) = 15 * 2^(l-3). (ii) The same moves can be played in S(s) for any
vertex s of height l in any T_h with h >= l (heights and distances inside the subtree below s are those of T_l).
(iii) If (v, l, n) is a state so is (v, l+1, 2n) (play it in both halves; Lemma 2.2). (iv) By Lemma 3.2(a), a valid
shave certificate for (v, 3) with top level Lmax gives the state (v, Lmax, n) where n_j is the multiplicity of (v-j, j)
in X_(Lmax).

**Lemma 4.2 (a state shaves four layers).** If (h, l, n) is a state with l <= h, h >= 4, and the root of T_(h-4)
is solvable, then the root of T_h is solvable.

*Proof.* Play the state in S(s) for every vertex s of height l of T_h (Lemma 2.2); these sets partition the bottom
vertices. Every bottom stack now has weight h, hence size equal to its depth, and jumps to the root (which has height
h > 3 and is untouched). This is the situation of Lemma 3.2(b) with K = 3; apply Theorem 3.3. QED

**Definition 4.3 (mix certificate).** Data: integers h, v0 >= 4, d, l >= 3, N >= 0, top; a list of *components*
c = 1..r, each a tuple (s_c, l_c, n^c, t_c); a list of *pairs* (c, i, c', j, x). Put L0 = l + N. It is *valid* if

1. h = 2 v0 + d;
2. for every component, s_c >= 0, t_c >= 1, l_c <= l, and (v0 + s_c, l_c, n^c) is a state; sum_c t_c = 2^N;
3. for every pair: x >= 1; 0 <= i, j <= 3; i = s_c + s_c' - d; v0 + s_c + j is even; the *level*
   lam = (v0 + s_c + j)/2 satisfies L0 + 1 <= lam <= top; and v0 + s_c - i >= 1;
4. (every object is used exactly once) for every component c and kind q,
   sum of x over pairs (c, q, *, *, x) + sum of x over pairs (*, *, c, q, x) = t_c * 2^(l - l_c) * n^c_q;
5. top <= h.

Its *output* is the vector F * 2^(top - L0), where F_j = sum of x over pairs with receiver kind j.

Reading: a pair (c, i, c', j, x) says that x objects of component c and kind i (movers) jump onto x objects of
component c' and kind j (receivers).

**Lemma M (Mix Lemma).** A valid mix certificate with output n yields the state (h, top, n).

*Proof.* Let q be a vertex of height L0 in T_top. Its 2^N descendants of height l are roots of disjoint subtrees;
assign t_c of them to component c (possible by 2). In a subtree assigned to c, play the state of component c in
each of its 2^(l - l_c) subtrees of height l_c (Facts (ii), (iii); Lemma 2.2). Now S(q) contains, for each c and
kind k, exactly Y_(c,k) := t_c 2^(l-l_c) n^c_k objects of type (v0 + s_c - k, k), which we label (c, k). By 4 we can
give every object of S(q) exactly one *role*: for each pair p = (c, i, c', j, x), x of the objects labelled (c, i)
become "movers of p" and x of the objects labelled (c', j) become "receivers of p". Do this for every vertex q of
height L0, so that every S(q) has the same numbers of each role.

Now treat the levels lam = L0+1, ..., top in increasing order. At level lam, for every vertex s of height lam and
every pair p of level lam: each of the two child subtrees of s has height lam - 1 >= L0, hence consists of
2^(lam-1-L0) sets S(q) and contains x 2^(lam-1-L0) movers of p and equally many receivers of p. Match the movers of p
below one child bijectively with the receivers of p below the other child, in both directions, and move each mover
onto its receiver. Legality: a mover of p = (c, i, c', j, x) has not been touched since its state was built (it has
exactly one role, and pairs are processed once), so it has size a = v0 + s_c - i >= 1 and height i; its receiver is
non-empty, has height j and lies below the other child of s; by Lemma 2.1 the distance is
2 lam - i - j = v0 + s_c - i = a. Moves below different vertices s, or for different pairs, involve disjoint
objects, so the order is irrelevant (Lemma 2.2).

After level top every object has been used: each receiver of p has received exactly one mover and is now a stack of
size (v0 + s_c - i) + (v0 + s_c' - j) at height j, of weight 2 v0 + s_c + s_c' - i = 2 v0 + d = h (by 3 and 1); every
mover has left. In T_top there are 2^(top - L0) sets S(q), so the number of objects of kind j is F_j 2^(top-L0).
All moves used only vertices of height <= 3. QED

Lemma M is the only place where mix certificates enter; its implementation in the checker is additionally
cross-checked by expanding four certificates into explicit moves on real trees [C8].

## 5. The explicit range: weights up to 2020

**[C2]** Explicit move lists solving the root of T_h for h = 1, 3, 4, 5, 6, 7 are replayed under (R1), (R2).

**[C3]** 123 shave certificates (K in {1, 2, 3}) for heights 7 <= h <= 130 are verified against Definition 3.1.

**[C4]** 86 shave certificates with K = 3 (weights between 21 and 78) are verified and converted into states by
Fact (iv). Then 2009 mix certificates are verified against Definition 4.3 in increasing order of h, each one using
only states already verified (their weights are smaller than h); each gives a new state by Lemma M. The result is
a state (v, l, n) with l <= v for every v with 76 <= v <= 2020 (and for many smaller v).

**[C5]** Chain. Root-solvability of T_h is established for h = 0 (trivial), h = 1, 3, 4, 5, 6, 7 by [C2], and then
for every h from 8 to 2020 in increasing order either by a shave certificate (h, K) of [C3] with h-K-1 already
established (Theorem 3.3 with Lemma 3.2) or by a state of weight h at a level l <= h with h-4 already established
(Lemma 4.2). The program prints which one is used for each h; T_2 is never used.

**[C6]** For every v with 1000 <= v <= 2007 one of the verified states (v, l, n) is *good* in the sense of
Definition 7.1 below (checked with exact rational arithmetic).

## 6. A rounding lemma

Let Gamma be a finite multigraph, loops and parallel edges allowed, with node set P and edge set E. Its incidence
matrix A (rows P, columns E) has A_(a,e) = number of ends of e at a (so 2 for a loop at a).

**Lemma 6.1.** Let Y be a vector of even non-negative integers indexed by P, and let x0 be a real vector indexed by
E with x0 >= 0 and A x0 = Y. Then there is an integer vector x >= 0 with A x = Y and |x_e - x0_e| <= 2 for all e.

*Proof.* Write x0 = 2 (q + z) with q = floor(x0 / 2) (integer, >= 0) and z in [0, 1)^E. Then
A z = Y/2 - A q =: b is an integer vector. Let Gamma' be the bipartite graph with node set P x {1, 2} in which every
edge e of Gamma with ends a, a' is replaced by the two edges e' = {(a,1), (a',2)} and e'' = {(a',1), (a,2)}. The
vector y with y_(e') = y_(e'') = z_e satisfies 0 <= y <= 1 and has "degree" b_a at both (a,1) and (a,2) (a loop at a
contributes y_(e') + y_(e'') = 2 z_e to each, as it should). So the polytope { y : 0 <= y <= 1, degree of y at
(a, k) equals b_a for all a, k } is non-empty. Its constraint matrix is the incidence matrix of a bipartite graph,
which is totally unimodular, and all bounds are integers, so the polytope has an integral point y* (Hoffman-Kruskal).
Put z*_e = (y*_(e') + y*_(e''))/2 in {0, 1/2, 1}. Then (A z*)_a = (degree of y* at (a,1) + degree at (a,2))/2 = b_a.
Finally x = 2 (q + z*) is integral, non-negative, satisfies A x = 2 A q + 2 b = Y, and |x - x0| = 2 |z* - z| <= 2. QED

## 7. The induction step

**Constants.** eps = 1/5000, V = 1000, N = 20.

**Definition 7.1.** A state (v, l, n) is *good* if 4 l <= v + 16 and |n_j / |n| - 1/4| <= eps for j = 0, 1, 2, 3,
where |n| = n_0 + n_1 + n_2 + n_3.

**Theorem 7.2 (Step Theorem).** Let h >= 2V + 8 and suppose that for every v with V <= v < h there is a good state of
weight v. Then there is a good state of weight h.

The proof uses the following data, one set for each residue r of h modulo 4 (file `asym.json`):

| r = h mod 4 | d | m | 16 * theta0 | u | w |
|---|---|---|---|---|---|
| 0 | 4 | 6 | (1, 2, 4, 4, 3, 2) | (0,-1,1,0,0,0) | (0,0,-1,0,0,1) |
| 1 | 1 | 4 | (5, 5, 3, 3) | (-1,1,0,0) | (0,-1,0,1) |
| 2 | 2 | 4 | (3, 3, 5, 5) | (-1,0,1,0) | (0,0,-1,1) |
| 3 | 3 | 6 | (2, 3, 4, 4, 2, 1) | (0,0,-1,0,1,0) | (0,0,-1,1,0,0) |

Note d = r (mod 4), so v0 := (h - d)/2 is an even integer. *Classes* are c = 0, ..., m-1, class c having weight
v0 + c. The *pair graph* has node set P = {(c, k) : 0 <= c < m, 0 <= k <= 3} and edge set

    E = { (c, i, c', j) : 0 <= c, c' < m,  i = c + c' - d,  0 <= i <= 3,  0 <= j <= 3,  j = c (mod 2) }

(an edge joins the nodes (c, i) and (c', j); it is a loop if they coincide; |E| = 40, 24, 24, 40 for r = 0..3).
Since v0 is even, "j = c (mod 2)" is the condition "v0 + c + j even" of Definition 4.3. Let A be the incidence
matrix of the pair graph, B the 4 x E matrix with B_(j,e) = 1 iff the receiver kind of e is j, and C the
(4m+1) x E matrix consisting of A and the row B_0. The file contains a rational E x (4m+1) matrix R. Columns of R are
indexed by the nodes (c, k) and one extra index "beta". From R define, for e in E, classes c and kinds k, j:

    rho_(e,c)[k] = R[e, (c,k)] + R[e, beta] / 8
    Dm_(j,c)[k]  = (B R)[j, (c,k)] + (B R)[j, beta] / 8 - 1/8.

For a vector z of length 4 write z.1 for the sum of its entries and ||z|| for the sum of their absolute values.
Further constants (all computed exactly by the checker):

    gamma = (7/2 + 6 eps) / (V - 2),      eta = (1 + gamma) eps + gamma / 4            (eta = 0.001078...)
    M0    = the 2 x 2 matrix with rows j = 2, 3 and columns  sum_c u_c Dm_(j,c).1 / 4 ,  sum_c w_c Dm_(j,c).1 / 4
    dM    = eta * max_(j=2,3) sum_c (|u_c| + |w_c|) ||Dm_(j,c)||
    mu    = ||M0^-1|| / (1 - ||M0^-1|| dM)          (|| || = maximum absolute row sum)
    astar = mu * eta * max_(j=2,3) sum_c theta0_c ||Dm_(j,c)||
    zeta_c = (|u_c| + |w_c|) (astar + 2^-N)
    kM    = (maximum absolute row sum of M0) + dM

**[C7] Numerical hypotheses, verified exactly for each r:**

* (N1) C R = I (identity of size 4m+1).
* (N2) Dm_(0,c) = 0 for all c, and sum_c theta0_c Dm_(j,c).1 = 0 for j = 1, 2, 3.
* (N3) det M0 != 0 and ||M0^-1|| dM < 1.
* (N4) theta0_c - zeta_c > 0 for all c; sum_c theta0_c = 1; sum_c u_c = sum_c w_c = 0.
* (N5) for every e in E:  sum_c lam_(e,c) >= 0, where lo_(e,c) = rho_(e,c).1 / 4 - eta ||rho_(e,c)|| and
  lam_(e,c) = (theta0_c - zeta_c) lo_(e,c) if lo_(e,c) >= 0, and (theta0_c + zeta_c) lo_(e,c) otherwise.
* (N6) 4 kM 2^-N / (1 - 4 eta) + 4 |E| / (2^N (1 - 3/V) (1 - 4 eta)) <= eps.
* (N7) V >= 4N + 25, N >= 5, 6 eps <= 1/2, and 2(m + 2) - d <= 16.

**Proof of Theorem 7.2.** Let r = h mod 4 and take d, m, theta0, u, w, R as above; v0 = (h - d)/2 is even.
Since h >= 2V + 8 and d <= 4 we have v0 >= V + 2, and v0 + m - 1 <= (h-1)/2 + 5 < h. So for each class c there is a
good state (v0 + c, l_c, n^c). Put l = max_c l_c and let Nc^c = 2^(l - l_c) n^c (a state at level l by Fact (iii)).

*Step 1: normalisation.* Let f^c = Nc^c / |Nc^c| (the kind distribution; |f^c_k - 1/4| <= eps) and
jbar_c = sum_k k f^c_k. Then |jbar_c - 3/2| <= (0+1+2+3) eps = 6 eps. By Fact (i), with Mass := 15 * 2^(l-3),

    |Nc^c| (v0 + c - jbar_c) = Mass,   so   Nc^c = (Mass / v0) g^c   with   g^c := f^c * v0 / (v0 + c - jbar_c).

Since 0 <= c <= 5, |c - jbar_c| <= 7/2 + 6 eps and v0 + c - jbar_c >= V - 2 (using 6 eps <= 1/2), so
|v0/(v0 + c - jbar_c) - 1| <= gamma and therefore

    |g^c_k - 1/4| <= (1 + gamma) eps + gamma/4 = eta      for all c, k.                                   (7.1)

*Step 2: the mixing weights.* For real theta = (theta_c) put Yhat_(c,k) = theta_c g^c_k, |Yhat| = sum of all its
entries, betahat = |Yhat|/8, and xhat = R (Yhat; betahat). By (N1): A xhat = Yhat and (B xhat)_0 = |Yhat|/8.
Since every column of A sums to 2, sum_e xhat_e = |Yhat|/2. Define delta_j = (B xhat)_j - |Yhat|/8. Then
delta_0 = 0, delta_1 + delta_2 + delta_3 = 0, and by the definition of Dm

    delta_j = sum_c theta_c Dm_(j,c) . g^c            (j = 1, 2, 3).

Consider theta = theta0 + alpha u + beta w. For j = 2, 3:
delta_j = e0_j + alpha Mg_(j,1) + beta Mg_(j,2), where e0_j = sum_c theta0_c Dm_(j,c) . g^c,
Mg_(j,1) = sum_c u_c Dm_(j,c) . g^c, Mg_(j,2) = sum_c w_c Dm_(j,c) . g^c. By (N2) and (7.1),
|e0_j| = |sum_c theta0_c Dm_(j,c) . (g^c - 1/4)| <= eta sum_c theta0_c ||Dm_(j,c)||, and the 2 x 2 matrix Mg differs
from M0 by a matrix of norm at most dM. By (N3), Mg is invertible with ||Mg^-1|| <= mu. Let (alpha*, beta*) be the
solution of Mg (alpha, beta)^T = -e0; then |alpha*|, |beta*| <= astar. Let alpha, beta be the nearest multiples of
2^(1-N) to alpha*, beta*. Then |alpha - alpha*|, |beta - beta*| <= 2^-N, hence

    |theta_c - theta0_c| <= zeta_c,       |delta_j| <= kM 2^-N  (j = 2, 3),       |delta_1| <= 2 kM 2^-N.     (7.2)

Put t_c = 2^N theta_c. Since 16 theta0_c is an integer, N >= 5, and 2^N alpha, 2^N beta are even integers, every
t_c is an even integer; t_c > 0 by (N4); and sum_c t_c = 2^N.

*Step 3: a non-negative real pairing.* For e in E, xhat_e = sum_c theta_c rho_(e,c) . g^c. By (7.1),
rho_(e,c) . g^c >= lo_(e,c), and by (7.2) and (N4), 0 < theta0_c - zeta_c <= theta_c <= theta0_c + zeta_c. Hence
theta_c rho_(e,c) . g^c >= lam_(e,c) in both cases of (N5), and xhat_e >= 0 by (N5).

*Step 4: integrality.* Put G = Mass * 2^N / v0 and Y_(c,k) = t_c Nc^c_k = G Yhat_(c,k). These are even
non-negative integers, x0 := G xhat >= 0 is real, and A x0 = Y. By Lemma 6.1 there is an integer vector x >= 0 with
A x = Y and |x_e - x0_e| <= 2.

*Step 5: the certificate.* Take the components (s_c, l_c, n^c, t_c) = (c, l_c, n^c, t_c), c = 0..m-1, the pairs
(c, i, c', j, x_e) for the edges e = (c, i, c', j) with x_e >= 1, the given h, v0, d, l, N, and top = the largest
level of a pair. Conditions of Definition 4.3: (1) holds. (2) holds by the above. (3): i, j are in range and
v0 + c + j is even by the definition of E; mover sizes v0 + c - i >= V - 3 >= 1; the level (v0 + c + j)/2 is at least
v0/2, and L0 = l + N <= (v0 + 5)/4 + 4 + N <= v0/2 - 1 because l_c <= (v0 + c)/4 + 4 (goodness) and v0 >= V >= 4N + 25
(N7); so every level is >= L0 + 1. (4) is A x = Y. (5): top <= (v0 + (m-1) + 3)/2 = (h - d)/4 + (m+2)/2 <= h/4 + 4 <= h
by (N7). By Lemma M, (h, top, n) is a state, where n = F 2^(top - L0) and F = B x.

*Step 6: the new state is good.* Level: 4 top <= h + 16 was just shown. Distribution: |F| = sum_e x_e = |Y|/2 =
G |Yhat| / 2, and |F_j - G (B xhat)_j| <= 2 |E|. Hence

    | F_j / |F| - 1/4 |  =  | F_j - G |Yhat| / 8 | / (G |Yhat| / 2)  <=  ( G |delta_j| + 2 |E| ) / (G |Yhat| / 2).

By (7.1), |Yhat| = sum_c theta_c (g^c . 1) >= 1 - 4 eta. Since the state of class 0 has at least one object, of size at
least v0 - 3, Mass >= v0 - 3 and G >= 2^N (1 - 3/V). With (7.2) the right-hand side is at most
4 kM 2^-N / (1 - 4 eta) + 4 |E| / (2^N (1 - 3/V)(1 - 4 eta)) <= eps by (N6). QED

**Corollary 7.3.** For every v >= V = 1000 there is a good state of weight v.

*Proof.* For 1000 <= v <= 2007 this is [C6]. For v >= 2008 = 2V + 8 use Theorem 7.2 and strong induction. QED

*Remarks.* (a) Why the mixing weights must be adjusted: for any pairing, the number of pairs is half the number of
objects, the total cup count is conserved, and the number of merged objects whose kind is not congruent to h mod 2
equals the number of input objects whose weight and kind are both not congruent to h mod 2. So two of the three
degrees of freedom of the output distribution are determined by the inputs and the weights theta; only one is free
(it is fixed by the row B_0). The correction (alpha, beta) steers the two determined ones; this is also where the
Diophantine nature of the problem (sum_j n_j (h - j) = 15 * 2^(l-3)) is absorbed. (b) The recipe of the proof was run
literally (exact rationals, rounding by at most 2) for every h from 2021 to 12000, each result being fed back as
input for later h and re-verified against Definition 4.3: all pairing values stayed above 0.005 x G and all
deviations below 10^-5 ([C8]; a sanity test, not part of the proof).

## 8. Proofs of Theorems A and B

**Theorem A.** For 3 <= h <= 2020 (and h = 0, 1) this is [C5]. Let h >= 2021 and assume the root of T_h' is
solvable for all 3 <= h' < h. By Corollary 7.3 there is a good state (h, l, n); l <= h/4 + 4 <= h. Since h - 4 >= 3, the
root of T_(h-4) is solvable, so by Lemma 4.2 the root of T_h is solvable. For h = 2 the root is not solvable [C1]. QED

**Theorem B. [C9]** For h = 4, 5, 6 and every depth t in 0..h, a move list bringing all cups of T_h to the vertex 2^t
(the leftmost vertex of depth t) is stored and replayed under (R1), (R2). By transitivity of Aut(T_h) on each depth
level this covers every vertex. (For h = 7 such lists exist for depths 0, 1, 3 only.) QED

## 9. All finite computations

Everything is checked by `checker.py` (about 430 lines of plain Python 3, standard library only, exact integers and
`fractions.Fraction`; it has its own distance and replay functions and does not import any search code).

| # | Statement | Command | Remarks |
|---|-----------|---------|---------|
| C1 | T_0..T_3: exact sets of solvable depths | `python3 checker.py small` | exhaustive, 3186714 positions for T_3, about 1 min |
| C2 | explicit root solutions, h = 1,3,4,5,6,7 (`certs/direct_h*.json`) | `python3 checker.py all` | replay |
| C3 | 123 shave certificates (`certs/shave_h*_K*.json`), Definition 3.1 | `python3 checker.py all` | block moves replayed, exact multiset arithmetic |
| C4 | 86 base states (`certs_state/`) and 2009 mix certificates (`mixc/`), Definitions 3.1, 4.3 | `python3 checker.py all` | exact integers (up to about 500 bits) |
| C5 | chain: root solvable for h = 0, 1 and 3 <= h <= 2020 | `python3 checker.py all` | prints the certificate used for each h |
| C6 | a good state for every weight in [1000, 2007] | `python3 checker.py all` | exact rationals |
| C7 | (N1)-(N7) for r = 0, 1, 2, 3 (`asym.json`) | `python3 checker.py asym` (also run by `all`) | exact rationals, < 1 s |
| C8 | cross-checks, not needed for the proof: (i) shave certificates with h <= 14 expanded to explicit moves on T_h and replayed; (ii) mix certificates expanded to explicit moves on T_top and replayed; (iii) the recipe of Theorem 7.2 executed for 2021 <= h <= 12000 | (i) `python3 checker.py all 14`; (ii) `python3 checker.py expandmix mixc/mix_h41_0.json mixc/mix_h49_0.json mixc/mix_h61_1.json mixc/mix_h69_0.json`; (iii) `stepgen.py 2021 12000` (needs OR-tools) | (ii): 7488, 30080, 241664, 968448 moves |
| C9 | all vertices for h = 4, 5, 6 (`certs_allv/`) | `python3 checker.py allv` | replay |

`python3 checker.py all 14 quiet` runs C2-C8(i) in well under a minute and ends with the lines

    good states (level <= v/4+4, every kind fraction within 1/5000 of 1/4) verified for every v in [1000,2007]: YES
    => by the Step Theorem (proof.md, Theorem 7.2) a good K=3 state exists for every weight v >= 1000
    => THE ROOT OF T_h IS SOLVABLE FOR EVERY h >= 3 (and h = 0, 1; not h = 2)

Trusted: the Python interpreter and `checker.py`. Not trusted, and irrelevant for correctness: everything that
*found* the certificates (`cs.py`, `blocks.py`, `game2.py`, `driver.py`, `basegen.py`, `base2.py`, `mixgen.py`,
`regen.py`, `mkcert.py`, `mkstate.py`, `asym_find.py`, `asym_proto.py`, `asym_make.py`; OR-tools CP-SAT and GLOP).
How they were found: populations of a block T_3 by breadth-first search (13707 populations); base states by an
integer program over level-by-level merge counts; mix certificates by a linear program for the weights followed by
an exact integer pairing; the matrix R as a weighted pseudo-inverse of C around a strictly positive nominal pairing.

## 10. What is not proved

* **Non-root targets for h >= 7.** Theorem B covers h <= 6. The shaving idea extends to a target r of depth t (objects
  in the subtree hanging off the root-r path at depth d must have weight h + t - 2d, those below r weight h - t), and
  the states of this note (which exist for every weight and sit at level about v/4) are exactly what such a reduction
  needs; but it only reduces (h, t) to (h - 4, t), so it needs base cases for every t and a separate treatment of
  targets within four layers of the leaves. None of this is carried out here.
* The thesis conjecture for all vertices therefore remains open; this note settles only the root.

## 11. Where to look for mistakes

1. Lemma M and its use of levels (Definition 4.3, condition 3). It is cross-checked by explicit replay [C8(ii)], but
   only for four certificates of small weight.
2. The proof of Theorem 7.2, in particular the claims that `checker.py`'s function `check_asym` evaluates exactly
   the quantities named (N1)-(N7), and the bound (7.1). The margins are small in one place: the smallest value of the
   left-hand side of (N5) is 0.000547 (for r = 1) against nominal pairing values of at least 0.0052, and (N6) holds
   with 1.61e-4 <= 2e-4. The largest deviation among the base states of [C6] is 1.89e-4 <= 2e-4.
3. Lemma 6.1 relies on the integrality of bipartite transportation polytopes with integer bounds (Hoffman-Kruskal).
4. The checker was mutation-tested (16 single-field corruptions of mix, state, shave, direct and asym data, and
   removal of one mix certificate: all rejected), which says the checks bite, not that they are complete.
5. The certificates were produced and checked on one machine with one Python version; the checker is short and
   meant to be re-implemented independently.
6. Literature: the root case is not proved in the sources of Section 0, and two web searches on 2026-12-18 found no
   later paper settling it (Gregor et al. still list complete binary trees as open). That is not a systematic
   search; check arXiv and MathSciNet before claiming novelty.
