# The tri-colour Tower of Hanoi (OEIS A055622): proof of the order-10 recurrence

Prior work: this puzzle is the three-colour case of the "Towers of Hanoi rainbow problem"
(Neale 1982; Minsker, J. Algorithms 10 (1989) 1-19), and the linear system and characteristic
polynomial below already appear, with a sketched optimality argument, in Lunnon's HanoiVar notes.
See `lit.md`. What follows is a self-contained proof, found independently; its optimality
argument (Proposition 3) is short and uses only two elementary inequalities.

## 1. Statement

Three pegs; disks 1 < 2 < ... < n; disk d has colour d mod 3. A move takes the top disk of one
peg to the top of another peg. A disk may be placed only on an empty peg or on a disk that is
larger **and of a different colour**. Initially all disks are on one peg (largest at the bottom).
a(n) is the least number of moves that puts all disks on one other peg (by symmetry it does not
matter which). This is the rule implemented on Paulsen's page (see `lit.md`).

**Theorem.** For all n >= 11,

    a(n) = a(n-1) + 2a(n-2) + 7a(n-3) - 5a(n-4) - 8a(n-5) - 14a(n-6) + 2a(n-7) + 4a(n-8) + 4a(n-9) + 8a(n-10),

with a(1..10) = 1, 3, 7, 19, 43, 99, 235, 535, 1239, 2879. (With a(0) = 0 it also holds for n = 10.)
Equivalently

    sum_{n>=1} a(n) x^n = x(1+2x+2x^2-x^3-6x^4-8x^5-10x^6-8x^7-4x^8) / ((1-x)(1-3x^3-2x^5)(1-2x^2-6x^3-4x^4)).

## 2. The generalised puzzle

In a recursion the large disks act as coloured bases, so we allow these from the start.

**Definition.** A *floor* is an element of {N, 0, 1, 2}: N means a bare peg, a residue f means
that the peg carries a fixed base of colour f. Fix k >= 0 and floors F = (F_1, F_2, F_3). A
*state* distributes disks 1..k over the pegs, each peg in decreasing order from the bottom. It is
*legal* if any two vertically adjacent disks have different colours and, on each peg p with
F_p != N, the bottom disk (if any) has colour != F_p. A *move* takes the top disk of a peg to the
top of another peg and must lead from a legal state to a legal state. (Bases are larger than all
disks and never move.) Let c_k(F; p -> q) be the least number of moves from "all k disks on p"
to "all k disks on q" (p != q), and +infinity if there is no such sequence, in particular if one
of these two states is illegal. For k = 0 it is 0.

**Types.** Colours are recorded relative to the largest disk: for alpha, beta, gamma in
{N, 0, 1, 2} put

    C_k(alpha, beta, gamma) := c_k((alpha + k, beta + k, gamma + k); 1 -> 2)      (N + k := N, residues mod 3).

So alpha, beta, gamma describe the source, the target and the third peg, and floor value 0 means
"the colour of disk k", 2 means "the colour of disk k-1", 1 means "the colour of disk k-2".
Relabelling pegs shows c_k(F; p -> q) = C_k(F_p - k, F_q - k, F_r - k), where r is the third peg.
We abbreviate C_k(alpha, beta, gamma) as [alpha beta gamma]_k, e.g. [1N2]_k. The original puzzle
is a(n) = [NNN]_n. Write x' for the shift: N' = N and f' = f + 1 mod 3.

**Lemma 1.** For all k >= 0 and all types:

- (S1) symmetry: C_k(alpha, beta, gamma) = C_k(beta, alpha, gamma);
- (S2) monotonicity: replacing any of alpha, beta, gamma by N does not increase C_k;
- (S3) triangle inequality: C_k(alpha, beta, gamma) <= C_k(alpha, gamma, beta) + C_k(gamma, beta, alpha);
- (S4) if k >= 1 and (alpha = 0 or beta = 0) then C_k(alpha, beta, gamma) = +infinity;
- (S5) if alpha != 0 and beta != 0 then C_1(alpha, beta, gamma) = 1; and C_0 = 0.

*Proof.* (S1) Legality is a property of states, so a move sequence read backwards is again a move
sequence. (S2) Removing a base removes a constraint; every legal sequence stays legal. (S3) With
the floors fixed, a sequence from peg 1 to peg 3 followed by one from peg 3 to peg 2 goes from
peg 1 to peg 2; the two pieces have types (alpha, gamma, beta) and (gamma, beta, alpha). (S4) The
start (resp. end) state has disk k directly on a base of its own colour, so it is illegal. (S5)
One move of disk 1 onto the target, legal because beta != 0. []

## 3. Decomposition at the moves of the largest disk

**Lemma 2.** Let k >= 1. If alpha = 0 or beta = 0 then C_k(alpha, beta, gamma) = +infinity.
Otherwise C_k(alpha, beta, gamma) = min(D_k, V_k), where

    D_k = C_{k-1}(1, gamma', beta') + 1 + C_{k-1}(gamma', 1, alpha'),
    V_k = C_{k-1}(1, beta', gamma') + 1 + C_{k-1}(beta', alpha', 1) + 1 + C_{k-1}(alpha', 1, gamma')   if gamma != 0,
    V_k = +infinity                                                                               if gamma = 0.

(D: disk k moves directly source -> target. V: disk k makes the detour source -> third -> target.)

*Proof.* The first sentence is (S4). Let pegs p, q, r be source, target, third, and assume
alpha, beta != 0.

*Sub-puzzles.* While disk k rests on a peg x, the disks 1..k-1 move exactly as in the generalised
puzzle with k-1 disks and floors F^x, where F^x_x = colour of k and F^x_y = F_y for y != x: a
smaller disk may be put on disk k iff its colour differs, which is the floor rule. Relative to
disk k-1 the colour of disk k is 1 and every other floor f becomes f'.

*Structure of a solution.* Disk k can move from x to y only when no smaller disk is on x or on y,
i.e. when disks 1..k-1 form the full tower on the third peg. Take any solution and let disk k
make m moves, along pegs x_0 = p, x_1, ..., x_m = q; m >= 1. Let z_i be the peg other than
x_{i-1}, x_i (where the small tower stands during move i), z_0 := p and z_{m+1} := q. Between
moves i and i+1 of disk k (and before the first, after the last) the small disks go from the
full tower on z_i to the full tower on z_{i+1} with disk k on x_i; this takes at least
c_{k-1}(F^{x_i}; z_i -> z_{i+1}) moves (0 if z_i = z_{i+1}). Conversely, for a walk whose moves
of disk k are legal, concatenating optimal solutions of these sub-puzzles with the moves of disk
k is a solution. Hence the best solution with a given walk costs exactly
m + sum_{i=0..m} c_{k-1}(F^{x_i}; z_i -> z_{i+1}).

*Only two walks matter.* Suppose a solution exists and take an optimal one. It visits no state
twice (otherwise cut out the loop). The state just before move i of disk k is "disk k on x_{i-1},
small tower on z_i".
(a) No backtracking: if x_{i+1} = x_{i-1} then z_{i+1} = z_i, and the state after move i+1 equals
the state before move i. So x_{i+1} is the peg different from x_i and x_{i-1}, i.e. x_{i+1} = z_i,
and therefore z_{i+1} = x_{i-1}: the walk rotates around the three pegs with period 3.
(b) m <= 3: if m >= 4 then x_3 = x_0 and z_4 = z_1, so the state before move 4 equals the state
before move 1.
(c) m != 3, because x_3 = x_0 = p != q.
So m = 1, walk (p, q), or m = 2, walk (p, r, q).

*The two costs.* m = 1: z_1 = r. Disk k may land on q since beta != 0. The small tower goes
p -> r with disk k on p, type (1, gamma', beta'), then r -> q with disk k on q, type
(gamma', 1, alpha'). Total D_k.
m = 2: z_1 = q, z_2 = p. Disk k must land on r (legal iff gamma != 0), then on q (legal since
beta != 0). The small tower goes p -> q with disk k on p, type (1, beta', gamma'); then q -> p
with disk k on r, type (beta', alpha', 1); then p -> q with disk k on q, type (alpha', 1, gamma').
Total V_k.

If a solution exists, an optimal one has one of these two forms, so C_k = min(D_k, V_k). If none
exists, both D_k and V_k are infinite, since a finite value would give a solution. []

For k = 1 the sub-towers are empty, all C_0 are 0, and Lemma 2 gives C_1 = D_1 = 1, as in (S5).

## 4. The choice is always "direct": a linear system

**Proposition 3.** With all terms on the right taken at level k-1:

    (R1)  [NNN]_k = 1 + 2[1NN]                  k >= 1
    (R2)  [1NN]_k = 1 + [1NN] + [1N2]           k >= 1
    (R3)  [11N]_k = 1 + 2[1N2]                  k >= 1
    (R4)  [1N0]_k = 1 + [11N] + [112]           k >= 1
    (R5)  [12N]_k = 1 + [1N0] + [1N2]           k >= 1
    (R6)  [2N1]_k = 1 + [12N] + [120]           k >= 1
    (R7)  [120]_k = 1 + [110] + [112]           k >= 1
    (R8)  [110]_k = 1 + 2[112]                  k >= 1
    (R9)  [221]_k = 1 + 2[120]                  k >= 1
    (R10) [1N2]_k = 2 + [1N0] + [2N1] + [120]   k >= 2
    (R11) [112]_k = 2 + 2[120] + [221]          k >= 2

and [t]_1 = 1 for each of these eleven types t. In particular all these values are finite.

*Proof.* The right-hand sides are D_k of Lemma 2 for (R1)-(R9) and V_k for (R10), (R11), after
using (S1) to write each sub-type with its entries in the listed form. Explicitly, D_k is:
NNN: [1NN]+1+[N1N]; 1NN: [1NN]+1+[N12]; 11N: [1N2]+1+[N12]; 1N0: [11N]+1+[112];
12N: [1N0]+1+[N12]; 2N1: [12N]+1+[210]; 120: [110]+1+[112]; 110: [112]+1+[112];
221: [120]+1+[210]; and V_k is: 1N2: [1N0]+1+[N21]+1+[210]; 112: [120]+1+[221]+1+[210].

*k = 1.* All eleven types have alpha, beta != 0, so [t]_1 = 1 by (S5), and (R1)-(R9) read
1 = 1 + 0 + 0.

*k >= 2, forced types.* Here level k-1 >= 1, so (S4) applies to the sub-types.
- 1N0, 120, 110 have gamma = 0, so V_k = +infinity and C_k = D_k.
- 12N and 221 have beta = 2: the first leg of V_k is C_{k-1}(1, 0, .) = +infinity. So C_k = D_k.
- 2N1 has alpha = 2: the middle leg of V_k is C_{k-1}(., 0, 1) = +infinity. So C_k = D_k.
- 1N2 and 112 have gamma = 2: the first leg of D_k is C_{k-1}(1, 0, .) = +infinity. So C_k = V_k.

This proves (R4)-(R11) for all the stated k, with no assumption on the remaining three types.

*k >= 2, the three types with a real choice.* We show V_k >= D_k.
- NNN: V_k - D_k = 1 + C_{k-1}(N, N, 1) >= 1.
- 1NN: V_k = 2 + [1NN] + C_{k-1}(N,2,1) + C_{k-1}(2,1,N) and D_k = 1 + [1NN] + C_{k-1}(N,1,2).
  By (S3), C_{k-1}(N,1,2) <= C_{k-1}(N,2,1) + C_{k-1}(2,1,N). So V_k - D_k >= 1.
- 11N: V_k = 2 + C_{k-1}(1,2,N) + C_{k-1}(2,2,1) + C_{k-1}(2,1,N) = 2 + 2[12N]_{k-1} + [221]_{k-1}
  and D_k = 1 + 2[1N2]_{k-1}, so

      W_k := V_k - D_k = 1 + 2[12N]_{k-1} + [221]_{k-1} - 2[1N2]_{k-1}.

  For k = 2 this is 1 + 2 + 1 - 2 = 2. For k >= 3 apply (R5), (R9), (R10) at level k-1 >= 2:

      W_k = 1 + 2(1 + [1N0] + [1N2]) + (1 + 2[120]) - 2(2 + [1N0] + [2N1] + [120])     (level k-2)
          = 2 y_{k-2},        where y_i := [1N2]_i - [2N1]_i.

  y_1 = 1 - 1 = 0. For i >= 2, by (R10), (R6) at level i and then (R4), (R6), (R5) at level i-1 >= 1:

      y_i = 1 + [1N0]_{i-1} + [2N1]_{i-1} - [12N]_{i-1}
          = 2 + [11N] + [112] + [12N] + [120] - [1N0] - [1N2]                          (level i-2)
          >= 2 + [11N]_{i-2} + [12N]_{i-2} >= 2,

  because [1N0] <= [120] and [1N2] <= [112] by (S2). Hence W_k >= 0 for all k >= 2.

So C_k = D_k for NNN, 1NN, 11N and all k >= 2, which is (R1)-(R3). Finiteness follows by
induction on k. []

Remarks. (i) W_3 = 2 y_1 = 0: for 11N with three disks the detour ties with the direct route
(11 moves); for k >= 4 it is strictly worse. (ii) The proof needs no information about types
outside the eleven. (iii) (R10), (R11) fail at k = 1, where the value is 1, not 2: with no smaller
disks the direct move is available.

## 5. The recurrence

**Theorem 4.** a(n) = [NNN]_n satisfies the recurrence of Section 1 for all n >= 11.

*Proof.* Let x_k be the column vector of the eleven quantities of Proposition 3 at level k, in
the order NNN, 1NN, 11N, 1N0, 12N, 2N1, 120, 110, 221, 1N2, 112, and x~_k = (x_k, 1). By
Proposition 3 there is a 12x12 non-negative integer matrix M (rows given by (R1)-(R11) with the
constants in the last column, last row (0,...,0,1)) such that

    x~_{k+1} = M x~_k   for all k >= 1,        x~_1 = (1, 1, ..., 1).

(Level k+1 >= 2, so all eleven rules apply.) Let
p(z) = z^10 - z^9 - 2z^8 - 7z^7 + 5z^6 + 8z^5 + 14z^4 - 2z^3 - 4z^2 - 4z - 8 and let e be the unit
row vector of the coordinate NNN. For n >= 1,

    a(n+10) - a(n+9) - 2a(n+8) - ... - 8a(n) = e p(M) x~_n.

**Computation (exact integer arithmetic, `verify_recurrence.py`, step B0):**

    e p(M) = -8 (e_NNN - 2 e_1NN + e_11N).

So the left side equals -8 z_n with z_n := [NNN]_n - 2[1NN]_n + [11N]_n. Now z_1 = 1 - 2 + 1 = 0,
and for n >= 2, by (R1)-(R3),

    z_n = (1 + 2[1NN]) - 2(1 + [1NN] + [1N2]) + (1 + 2[1N2]) = 0        (level n-1).

Hence the recurrence holds for every n >= 11. The initial values a(1..10) follow from
x~_{k+1} = M x~_k (script, step C1; they agree with all 29 OEIS terms). The generating function
follows from the recurrence and the first ten terms (step C2). []

The script also checks the weaker fact e p(M) x~_k = 0 for k = 1..12, which by Cayley-Hamilton
is an alternative proof that does not use the identity z_n = 0.

**Where the factors come from (not needed for the proof).** Write G = [112], H = [120]. From
(R7)-(R9), (R11): G_k = 3 + 2H_{k-1} + 2H_{k-2} and H_k = 2 + G_{k-1} + 2G_{k-2}, hence
G_k = 2G_{k-2} + 6G_{k-3} + 4G_{k-4} + 11, the factor 1 - 2x^2 - 6x^3 - 4x^4. With E = [1N2],
rules (R3)-(R6), (R10) give E_k = 3E_{k-3} + 2E_{k-5} + (terms in G, H and constants), the factor
1 - 3x^3 - 2x^5. Finally (R2) is B_k = B_{k-1} + E_{k-1} + 1, the factor 1 - x, and a = 1 + 2B.
The growth rate is the largest root 2.3117... of z^4 - 2z^2 - 6z - 4.

## 6. What rests on computation

1. The identity e p(M) = -8(e_NNN - 2e_1NN + e_11N) for an explicit 12x12 integer matrix: exact
   integer arithmetic, `verify_recurrence.py` (step B0). It could be checked by hand.
2. The initial values a(1..10) and the numerator of the generating function: iteration of the
   linear system (steps C1, C2).
3. The algebra in the proof of Proposition 3 for 11N is done by hand above and re-checked
   formally by the script (step A).

Nothing else in the proof depends on a computer. Independently of the proof, `verify_bfs.py`
recomputes every C_k(type) for all 64 types by breadth-first search in the state graph (no
decomposition) and confirms Lemma 1, Lemma 2 and Proposition 3 for small k (see README for the
range run), and a(k) = A055622(k) to either target peg.

## 7. Gaps and caveats

- No known gap in the argument. It has not been refereed or formalised.
- The theorem is about the rule in Section 1. That this is the rule of A055622 rests on
  Paulsen's JavaScript and instructions (archived copies in `lit/`) and on the agreement of
  a(1..29) with the OEIS data.
- Novelty: see `lit.md`. The result itself is not new.
