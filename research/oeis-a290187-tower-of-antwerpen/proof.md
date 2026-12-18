# The three-colour Tower of Hanoi of OEIS A290187: a(n) = 12·2^n − 8n − 10 for n ≥ 2

Status of each part is marked **[hand]** (complete written proof, no computer needed) or
**[computer]** (finite exact computation; how to reproduce it is stated). Nothing here is heuristic.
The result itself is not new: see `lit.md` (Minsker 1991, "Towers of Antwerpen"). The proof below is
independent of that paper, which was not available to us.

## 0. Statement

Three rods 0, 1, 2 (rods 1, 2, 3 of the OEIS entry). Colours 0 = red, 1 = blue, 2 = white. For every
size s = 1..n there is one disc of each colour. Initially rod c holds the n discs of colour c, largest
at the bottom. One move takes the top disc of a rod and puts it on top of another rod; it may not be
placed on a strictly smaller disc (it may be placed on a disc of equal size). The goal position has red
on rod 1, blue on rod 2, white on rod 0 (OEIS: red → rod 2, blue → rod 3, white → rod 1).
a(n) is the minimum number of moves.

**Theorem.** a(1) = 5 and a(n) = 12·2^n − 8n − 10 for every n ≥ 2.

- a(1) = 5: **[computer]**, breadth-first search over 60 positions (also `bfs.c`, and an earlier survey program).
- a(n) ≤ 12·2^n − 8n − 10 for n ≥ 1: **[hand]**, Section 2. Additionally replayed by machine for n ≤ 14.
- a(n) ≥ 12·2^n − 8n − 10 for n ≥ 2: Section 3. Lemma A is **[hand]**; the evaluation of the resulting
  recursion is **[computer]** (`scripts/certify.py`, 4 seconds, exact arithmetic).

## 1. The model

A *level* is the set of three discs of one size. An *arrangement* of a level says on which rod each
of its three discs is and, for discs on the same rod, their vertical order. There are 3!·C(5,2) = 60
arrangements. We write them like `RB|-|W` (rod 0 holds red below blue, rod 1 nothing, rod 2 white).
Six arrangements have all three discs on rod k; call this set C_k, and call the bottom-to-top colour
triple of such an arrangement its *order*.

**Fact 1 (positions).** On every rod the sizes are weakly decreasing from bottom to top, in the initial
position and after every legal move. Hence a position is exactly a tuple (x_1, ..., x_n) of
arrangements, x_s being the arrangement of level s, and all 60^n tuples are positions (all are
reachable, checked by machine for n ≤ 5, but this is not used).

**Fact 2 (moves).** A disc of size s on rod i can move to rod j ≠ i if and only if
(a) it is the uppermost size-s disc on rod i, and
(b) every disc smaller than s is on the third rod k = 3 − i − j.
Proof: a smaller disc on rod i would lie above it (Fact 1), so it would not be the top disc; a smaller
disc on rod j would be the top of rod j or below a still smaller one, so the top disc of j would be
smaller than s; conversely if (a), (b) hold the disc is the top disc of i and the top of j has size ≥ s.

So a move changes exactly one x_s, by one of the "arrangement moves" i → j (top disc of the level on
rod i goes on top of the level's discs on rod j), and it is allowed iff x_t ∈ C_k for all t < s.
In particular: moves of discs of size < s are not affected by where the discs of size ≥ s are.

**Fact 3 (reversibility).** If a move i → j is legal, the reverse move j → i is legal in the resulting
position (conditions (a), (b) hold again). So distances are symmetric and a reversed solution is a solution
of the reversed task.

**Fact 4 (colour-blindness).** Legality of a move does not depend on colours.

## 2. Upper bound [hand]

Moves are written (i, j): top disc of rod i to rod j. Let h_j = 3·2^j − 3 and g_j = 6·2^j − 4j − 6.

**Transfer.** For j ≥ 0 and rods a ≠ b, c = 3 − a − b, define the move sequence

    Mov_0(a→b) = empty,     Mov_j(a→b) = Mov_{j−1}(a→c), (a,b), (a,b), (a,b), Mov_{j−1}(c→b).

**Lemma 1.** Suppose all discs of sizes ≤ j are on rod a. Then Mov_j(a→b) is legal and has h_j moves.
Afterwards all discs of sizes ≤ j are on rod b; the order of level j is reversed; the order of every
level s < j is unchanged; discs larger than j have not moved.

Proof. Induction on j; j = 0 is trivial. By induction Mov_{j−1}(a→c) is legal and brings levels < j to
rod c. Then the three size-j discs can move a → b one after the other (Fact 2), which reverses their
order. Then Mov_{j−1}(c→b) is legal by induction. Level j−1 has been reversed twice, levels below j−1
were never changed. Length 2h_{j−1} + 3 = h_j. ∎

**Gather.** Call a position *j-spread with colouring χ* (χ a bijection rods → colours) if for each rod
r the discs of sizes ≤ j on rod r are exactly the j discs of colour χ(r). For a permutation (k, x, y)
of the rods define

    Gather_0(k,x,y) = empty,
    Gather_j(k,x,y) = Gather_{j−1}(y,k,x), (x,k), Mov_{j−1}(y→x), (y,k), Mov_{j−1}(x→k).

Let ρ(c1,c2,c3) = (c3,c1,c2).

**Lemma 2.** From a j-spread position with colouring χ, Gather_j(k,x,y) is legal and has g_j moves.
Afterwards all discs of sizes ≤ j are on rod k, and for 1 ≤ s ≤ j the order of level s is
ρ^{j−s}(χ(k), χ(x), χ(y)). Discs larger than j have not moved.
In particular the final position of the levels ≤ j depends only on k and on the colour triple
(χ(k), χ(x), χ(y)).

Proof. Induction on j; j = 0 is trivial. The position is also (j−1)-spread, so by induction
Gather_{j−1}(y,k,x) is legal, brings levels < j to rod y, and leaves level s < j in order
ρ^{j−1−s}(χ(y), χ(k), χ(x)) = ρ^{j−s}(χ(k), χ(x), χ(y)). The size-j discs are still one per rod.
Move (x,k) is legal by Fact 2 (smaller discs on y); rod k now holds χ(k), χ(x) at level j.
Mov_{j−1}(y→x) is legal by Lemma 1. Move (y,k) is legal (smaller discs on x); level j is now on rod k
in order (χ(k), χ(x), χ(y)). Mov_{j−1}(x→k) is legal by Lemma 1. The two transfers reverse level j−1
twice and leave the orders of lower levels unchanged, so the orders are as claimed.
Length g_{j−1} + 2 + 2h_{j−1} = (6·2^{j−1} − 4j − 2) + 2 + (6·2^{j−1} − 6) = g_j. ∎

**Solution.** For n ≥ 1 and m = n − 1 let Sol_n be

    Gather_m(0,1,2), (2,1), Mov_m(0→1), (0,2), Mov_m(1→2), (1,0), (1,0), Mov_m(2→0), (2,1), Mov_m(0→1), (0,2),
    reverse of Gather_m(1,2,0)

where the reverse of a sequence is the sequence of reversed moves in reverse order.

**Theorem U.** Sol_n is legal from the initial position, ends in the goal position and has
2g_{n−1} + 4h_{n−1} + 6 = 12·2^n − 8n − 10 moves.

Proof. The initial position is m-spread with χ_0(r) = r. By Lemma 2, after Gather_m(0,1,2) levels < n
are on rod 0, level s in order ρ^{m−s}(0,1,2); level n is still `R|B|W`. The six moves of size-n discs
are legal by Fact 2 and the transfers by Lemma 1; level n goes through

    R|B|W → R|BW|- → -|BW|R → W|B|R → WB|-|R → WB|R|- → W|R|B

(the smaller discs being on rods 0, 1, 2, 2, 0, 1 at these six moves). `W|R|B` is the goal arrangement.
Four transfers reverse level m four times and do not change the orders below, so we are now in the
position Q: level n in its goal arrangement, levels < n on rod 1, level s in order ρ^{m−s}(0,1,2).
The goal position is m-spread with colouring χ_1(0) = 2, χ_1(1) = 0, χ_1(2) = 1. By Lemma 2,
Gather_m(1,2,0) leads from the goal position to: levels < n on rod 1, level s in order
ρ^{m−s}(χ_1(1), χ_1(2), χ_1(0)) = ρ^{m−s}(0,1,2), level n untouched. That is exactly Q. By Fact 3 the reverse
sequence leads from Q to the goal position.
Length: 2(6·2^{n−1} − 4(n−1) − 6) + 4(3·2^{n−1} − 3) + 6 = 12·2^n − 8n − 10. ∎

For n = 1 this gives 6 moves; the optimum is 5 (the level then has no smaller discs to wait for).

Machine check (not needed for the proof): `python3 scripts/construct.py 14` builds Sol_n and replays it
on explicit stacks of (size, colour) discs with a checker that knows only the rule "not onto a strictly
smaller disc"; n = 1..14 all legal, correct end position, lengths 6, 22, 62, 150, 334, 710, 1470, 2998,
6062, 12198, 24478, 49046, 98190, 196486.

Sol_2 in OEIS notation: 21 31 32 12 12 12 13 23 23 23 21 21 31 31 31 32 12 12 12 13 21 23 (22 moves).

## 3. Lower bound

### 3.1 Sets of positions ("types")

For m ≥ 1 define the following sets of positions of the puzzle with m sizes (23 sets):

- I_m = the initial position; G_m = the goal position;
- F_{k,m} = C_k^m = all positions with all 3m discs on rod k (k = 0,1,2);
- T_{k,a,m} for k = 0,1,2 and a ∈ C_k: the positions of F_{k,m} whose largest level has arrangement a.

Each set is a product (top arrangements) × (a set for m−1 sizes):

    I_m = {A0} × I_{m−1},  G_m = {AG} × G_{m−1},  F_{k,m} = C_k × F_{k,m−1},  T_{k,a,m} = {a} × F_{k,m−1}

(A0 = `R|B|W`, AG = `W|R|B`). Write top(s) and low(s) for the two factors of type s. For fixed k the six
sets T_{k,a,m} partition F_{k,m}; call the 18 types T_{k,a} the *tower types*, rod(T_{k,a}) = k.

F_m(s,t) := the minimum number of moves from some position of s_m to some position of t_m
(the set-to-set distance in the puzzle with m sizes). So a(n) = F_n(I,G).

### 3.2 The decomposition lemma [hand]

For a 23×23 table W of numbers define the table Φ(W) as follows. For a type s let Γ_s be the weighted
directed graph with

- nodes (a, τ), a one of the 60 arrangements, τ a tower type, and a source node;
- edges source → (a, τ) of weight W(low(s), τ), for a ∈ top(s) and every τ;
- edges (a, τ) → (b, τ) of weight 1 whenever b arises from a by an arrangement move i → j with
  i, j ≠ rod(τ);
- edges (a, τ) → (a, τ') of weight W(τ, τ') for τ ≠ τ'.

Φ(W)(s,t) := the minimum of
 (i) dist_{Γ_s}(source, (a, τ)) + W(τ, low(t)) over all a ∈ top(t) and all τ, and
 (ii) W(low(s), low(t)), allowed only if top(s) ∩ top(t) ≠ ∅.

Φ is monotone: if W ≤ W' entrywise then Φ(W) ≤ Φ(W') (a minimum over walks of sums of entries).

**Lemma A.** For every m ≥ 2: F_m ≥ Φ(F_{m−1}) entrywise.

Proof. Take a shortest path p from a position in s_m to a position in t_m, of length F_m(s,t). Write each
position as (x', a) with a the arrangement of level m and x' the position of the levels < m. By Fact 2
each move either changes x' by a legal move of the puzzle with m−1 sizes (*lower move*) or changes a
by an arrangement move i → j, which requires x' ∈ F_{k,m−1}, k = 3−i−j (*top move*). Let the top moves
be a_0 → a_1 → ... → a_r in this order, a_0 ∈ top(s), a_r ∈ top(t), and let the lower position start at
x'_0 ∈ low(s)_{m−1} and end at y' ∈ low(t)_{m−1}.

If r = 0 then a_0 ∈ top(s) ∩ top(t) and all moves are lower moves, forming a path from low(s)_{m−1} to
low(t)_{m−1}; so the length is ≥ F_{m−1}(low(s), low(t)), which is option (ii).

If r ≥ 1, let z_i be the lower position at the time of the i-th top move and k_i the rod it is
concentrated on; z_i lies in exactly one tower type τ_i, and rod(τ_i) = k_i. The lower moves before the
first top move form a path from x'_0 to z_1, so there are at least F_{m−1}(low(s), τ_1) of them; between
top moves i and i+1 they form a path from z_i ∈ τ_i to z_{i+1} ∈ τ_{i+1}, so there are at least
F_{m−1}(τ_i, τ_{i+1}) of them if τ_i ≠ τ_{i+1} (and at least 0 otherwise); after the last top move at least
F_{m−1}(τ_r, low(t)). Hence the length of p is at least the weight of the walk

    source → (a_0, τ_1) → (a_1, τ_1) → [(a_1, τ_2)] → (a_2, τ_2) → ... → (a_r, τ_r)

in Γ_s with W = F_{m−1} (bracketed steps only where the type changes; the top move a_{i−1} → a_i uses
rods ≠ k_i = rod(τ_i), so the weight-1 edge exists), plus F_{m−1}(τ_r, low(t)). This is at least option (i). ∎

Remark. Lemma A holds with equality for all 529 entries for m = 2, 3, 4, 5 (compared with exhaustive
search, **[computer]**, `phi.py`); equality is not needed for the theorem.

### 3.3 Evaluating the recursion [computer]

Let L_1 = F_1 and L_m = Φ(L_{m−1}). By Lemma A and monotonicity, F_m ≥ L_m for all m ≥ 1.

`data/forms.txt` lists a table P(m) of 529 closed forms P(m)[s,t] = α·2^m + β·m + γ
(14 distinct forms; `data/classes.txt`), with P(m)[I,G] = 12·2^m − 8m − 10.

**Proposition B.** L_m ≥ P(m) entrywise for all m ≥ 2. (In fact L_m = P(m) for 2 ≤ m ≤ 40.)

Proof (all steps carried out by `scripts/certify.py 3` in exact integer/rational arithmetic).

- (C1) F_1 is computed by breadth-first search on the 60 arrangements (with one size every arrangement
  move is legal).
- (C2) L_2 and L_3 are computed from the definition of Φ (Dijkstra's algorithm on Γ_s; all weights are
  non-negative integers) and found equal to P(2), P(3).
- (C3) Induction step, m ≥ 4: assume L_{m−1} ≥ P(m−1). Then L_m = Φ(L_{m−1}) ≥ Φ(P(m−1)), and it remains
  to show Φ(P(m−1)) ≥ P(m). For each of the 23 source types s the program writes down a *potential*
  π_s(a, τ) = α·2^m + β·m + γ on the 1080 nodes of Γ_s (obtained by fitting numerical shortest-path
  distances; how it was obtained is irrelevant) and verifies, as identities-in-m, with weights W = P(m−1):
  - π_s(a, τ) ≤ W(low(s), τ) for a ∈ top(s);
  - π_s(v') ≤ π_s(v) + weight(v → v') for every edge v → v' of Γ_s;
  - π_s(a, τ) + W(τ, low(t)) ≥ P(m)[s,t] for all t, all a ∈ top(t), all τ;
  - W(low(s), low(t)) ≥ P(m)[s,t] whenever top(s) ∩ top(t) ≠ ∅.

  The first two families give dist(source, v) ≥ π_s(v) for every node (induction along any walk), the last
  two then give Φ(P(m−1))[s,t] ≥ P(m)[s,t].
  Each of the 468,563 inequalities has the form f(m) = A·2^m + B·m + C ≥ 0 and is certified *for all
  integers m ≥ 4* by the exact test: A ≥ 0; if A = 0 then B ≥ 0 and f(4) ≥ 0; if A > 0 then, with M ≥ 4
  minimal such that A·2^M + B ≥ 0, f(m) ≥ 0 for 4 ≤ m ≤ M (and f is non-decreasing from M on because
  f(m+1) − f(m) = A·2^m + B). All pass. (With m ≥ 3 instead of m ≥ 4, twelve of them fail, which is why
  m = 3 is a base case.) ∎

**Theorem L.** a(n) = F_n(I,G) ≥ L_n(I,G) ≥ 12·2^n − 8n − 10 for all n ≥ 2. ∎

Together with Theorem U this proves the Theorem.

### 3.4 What the table says (for orientation, not part of the proof)

With m sizes, for m ≥ 2 (`data/classes.txt`):

| task | lower bound P(m) | remark |
|---|---|---|
| tower on rod k → tower on rod k' ≠ k, largest level free | 3·2^m − 3 | = h_m, attained by Mov_m (reverses the largest level) |
| same, largest level must keep its order | 9/2·2^m − 3 | |
| same, other four permutations of the largest level | 6·2^m − 7, 6·2^m − 8 or 15/2·2^m − 8 | |
| tower on rod k → same rod, largest level permuted | 6·2^m − 6, 6·2^m − 3, 15/2·2^m − 9 or 15/2·2^m − 7 | |
| initial position → tower on rod k, any order | 6·2^m − 4m − 6 | = g_m, attained by Gather_m; largest level then has colour k at the bottom |
| initial → tower on k with a prescribed other order of the largest level | 15/2·2^m − 4m − 7 or 9·2^m − 4m − 9 | |
| initial → goal | 12·2^m − 8m − 10 | = 2g_{m−1} + 4h_{m−1} + 6 |

The optimal top-level decomposition of initial → goal found in Γ_I is exactly the one used in Sol_n:
gather the smaller discs (g_{n−1}), six moves of the largest level separated by four transfers of
the smaller tower (4h_{n−1} + 6), ungather (g_{n−1}). With the smaller discs present the largest level
needs 6 moves rather than the 5 of the one-size puzzle, because the 5-move solutions need the smaller
tower on rods 0,2,0,1,0 (or a symmetric pattern), which costs one more gather/transfer.

## 4. Reproduction

    cd scripts
    python3 model.py ../data/arr.txt > /dev/null        # arrangement table for bfs.c
    gcc -O2 -fopenmp -o bfs bfs.c
    python3 mktypes.py 1 > ../data/types1.txt
    for n in 1 2 3 4; do ./bfs $n ../data/arr.txt ../data/types1.txt 8 > ../data/F1_$n.txt; done   # seconds
    ./bfs 5 ../data/arr.txt ../data/types1.txt 8 > ../data/F1_5.txt    # 51 s wall, ~4.7 GB per thread (8 threads ≈ 37 GB)
    python3 phi.py ../data/types1.txt ../data/F1_%d.txt 1 5    # Lemma A is an equality for m = 2..5
    python3 certify.py 3                                       # Proposition B (the proof), 4 s
    python3 check_forms.py 40                                  # sanity: L_m = P(m), m ≤ 40
    python3 construct.py 14                                    # Theorem U replay
    python3 oeis_check.py                                      # OEIS examples and data vs. true values

## 5. What is and is not machine-dependent

- Theorem U (upper bound): no computer needed.
- Lemma A: no computer needed.
- Proposition B: needs `certify.py` (about 150 lines of Python with `model.py`, plus the 30-line type
  bookkeeping imported from `phi.py`). It has not been formalised in a proof assistant and has not been
  re-implemented by a second party. Internal cross-checks: (1) `phi.py`/`check_forms.py` use a separately
  written shortest-path routine and agree for m ≤ 40; (2) Φ reproduces exhaustive BFS for all 529 type
  pairs for m ≤ 5; (3) the resulting values 22, 62, 150, 334 (and 710, by an earlier survey's independent n = 6
  search) are the BFS optima; (4) the lower bound meets the hand-proved upper bound for every n.
- The value a(6) = 710 no longer depends on the 46.7·10^9-state search: it follows from the Theorem.
