# The diameter of the cyclic Tower of Hanoi digraph

Status: complete proof, no computer assistance, for every number of pegs p >= 3 and every number
of disks n. **Probably not new**: see lit.md (Berend and Sapir, Inform. Process. Lett. 98 (2006)
79-85, not read in full text). The proof below was found independently on 2026-12-18.

## 1. Setting

Pegs are the elements of Z/p, p >= 3. Disks are 0, 1, ..., n-1 from smallest to largest. A *state*
is a map s: {0,...,n-1} -> Z/p. Disk k *may move* in s if no smaller disk lies on peg s(k) or on
peg s(k)+1; the move puts disk k on s(k)+1. A *walk* is a sequence of moves, d(s,t) is the least
length of a walk from s to t (finite: the digraph is strongly connected, Connectivity lemma of the A338024/A338089 cyclic-Hanoi analysis (Left to Solve oeis-a338024)
paper, whose proof works for every p >= 3 with p-1 in place of three). c^n denotes the perfect state with all disks on peg c.

- Rotation s -> s+1 maps walks to walks, so d(c^n, (c+k)^n) does not depend on c.
- Reflection s -> s̄, s̄(k) = 1 - s(k): if a move leads from s to s', a move leads from s̄' to s̄
  (Reflection lemma of the same A338024 analysis; the proof is the same for any p). Hence d(s,t) = d(t̄, s̄). The reflection of
  c^n is (1-c)^n.

Put h_p(n) = d(0^n, (p-1)^n) = d((c+1)^n, c^n), the perfect task "p-1 steps ahead". By definition
h_4(n) = A338089(n).

For integers we write (x mod p) for the representative in {0, ..., p-1}.

## 2. Statements

**Theorem 1 (pruning).** Let W be a walk from a perfect state f^n to a state t, in which disk i
moves x_i times. Let s be a state and put sigma_i = ((s(i) - f) mod p). If sigma_i <= x_i for every
disk i, then deleting from W the first sigma_i moves of each disk i leaves a walk from s to t. In
particular d(s,t) <= |W| - sum_i sigma_i.

**Theorem 2 (distance bound).** Let n >= 1, let s, t be states of n disks, and let c = t(n-1) be
the peg of the largest disk in t. Then

    d(s,t) <= d((c+1)^n, t) - sum_i ((s(i) - c - 1) mod p)                                  (2a)
           <= h_p(n) - sum_i ((s(i) - c - 1) mod p) - sum_i ((c - t(i)) mod p).             (2b)

**Corollary 3.** For every p >= 3 and n >= 1:

1. The diameter of the state digraph is h_p(n) = d(0^n, (p-1)^n).
2. d(s,t) = h_p(n) holds only for the p pairs s = (c+1)^n, t = c^n.
3. For every state t with largest disk on c, max_s d(s,t) = d((c+1)^n, t), attained only at
   s = (c+1)^n. For every state s with largest disk on e, max_t d(s,t) = d(s, (e-1)^n), attained
   only at t = (e-1)^n. In particular every perfect state has in- and out-eccentricity h_p(n).

For p = 4: the diameter of the cyclic four-peg Hanoi digraph with n disks is A338089(n). (With the
proved formula for A338089: 3, 10, 21, 40, 75, 134, 233, 400, ..., and
a(n) = a(n-1) + 2a(n-3) + 16 + (-1)^n for n >= 8. That formula is the Left to Solve result
oeis-a338089, not proved here.)

## 3. Proofs

Throughout, for a walk W starting at f^n and a time tau (0 <= tau <= |W|), X_i(tau) is the number
of moves of disk i among the first tau moves of W. After tau moves disk i is on peg f + X_i(tau).

**Lemma 1 (smaller disks lead).** Let W be a walk from f^n. Suppose move number tau+1 of W is a
move of disk i, and let m = X_i(tau) (so it is the (m+1)-st move of disk i). Then for every j < i

    X_j(tau) >= min(m+2, p).

*Proof.* Induction on m. Before the move disk i is on f+m and it goes to f+m+1; legality says
X_j(tau) mod p is neither m mod p nor (m+1) mod p.

m = 0: X_j(tau) mod p is not 0 or 1, so X_j(tau) >= 2 = min(2, p).

m >= 1: at the earlier time tau' < tau of the m-th move of disk i the induction hypothesis gives
X_j(tau') >= min(m+1, p), and X_j is non-decreasing, so X_j(tau) >= min(m+1, p). If m+1 >= p this
is the claim. Otherwise m+1 <= p-1, so the two forbidden residues are the integers m and m+1.
If X_j(tau) >= p the claim holds. If X_j(tau) <= p-1, then X_j(tau) is its own residue, it is
>= m+1 and different from m+1, so X_j(tau) >= m+2 = min(m+2, p). ∎

**Proof of Theorem 1.** Let W' be W with the first sigma_i moves of each disk i deleted. Start in
s and read W move by move, performing only the moves kept in W'. We claim that after reading tau
moves of W, disk i is on peg

    f + Y_i(tau),   Y_i(tau) = max(sigma_i, X_i(tau)),

and that every performed move is legal. For tau = 0 this is the definition of sigma_i. Let move
tau+1 of W be a move of disk i and m = X_i(tau).

*Case m < sigma_i.* The move is deleted. Y_i(tau+1) = max(sigma_i, m+1) = sigma_i = Y_i(tau). Nothing
changes.

*Case m >= sigma_i.* The move is kept, and disk i is on f + Y_i(tau) = f + m, as in W. We must
show that no smaller disk j is on f+m or f+m+1, i.e. Y_j(tau) is not congruent to m or m+1 mod p.

- If X_j(tau) >= sigma_j then Y_j(tau) = X_j(tau), disk j is where it is in W, and the move is
  legal in W.
- If X_j(tau) < sigma_j then Y_j(tau) = sigma_j <= p-1. By Lemma 1, X_j(tau) >= min(m+2, p). Since
  X_j(tau) < sigma_j <= p-1, the minimum is m+2, so m+2 <= X_j(tau) < sigma_j <= p-1. Thus
  0 <= m < m+1 < sigma_j <= p-1 are integers in {0, ..., p-1}, and sigma_j is congruent to neither
  m nor m+1.

So the move is legal and puts disk i on f+m+1 = f + Y_i(tau+1).

At the end Y_i = max(sigma_i, x_i) = x_i by hypothesis, so disk i is on f + x_i = t(i). The walk
W' has |W| - sum_i sigma_i moves. ∎

**Lemma 2.** Let n >= 1 and let W be a walk from f^n in which the largest disk moves at least p-1
times. Then every other disk moves at least p times in W.

*Proof.* Apply Lemma 1 to the (p-1)-st move of the largest disk (m = p-2): every smaller disk has
already moved at least min(p, p) = p times. ∎

**Proof of Theorem 2.** (2a): let W be a shortest walk from (c+1)^n to t. The largest disk goes
from c+1 to c, so its number of moves is congruent to -1 mod p, hence at least p-1. By Lemma 2
every disk moves at least p-1 times in W. With f = c+1, sigma_i = ((s(i)-c-1) mod p) <= p-1 for
every s, so Theorem 1 applies to every state s and gives (2a).

(2b): by reflection, d((c+1)^n, t) = d(t̄, (-c)^n). The target (-c)^n has its largest disk on -c,
so (2a) applied to the pair (t̄, (-c)^n) gives

    d(t̄, (-c)^n) <= d((1-c)^n, (-c)^n) - sum_i ((t̄(i) + c - 1) mod p)
                  = h_p(n) - sum_i ((c - t(i)) mod p),

because t̄(i) + c - 1 = c - t(i) and d((1-c)^n, (-c)^n) = h_p(n) by rotation. ∎

**Proof of Corollary 3.** (1) and (2): by (2b), d(s,t) <= h_p(n), with equality only if both sums
vanish, i.e. s(i) = c+1 and t(i) = c for all i; and d((c+1)^n, c^n) = h_p(n).

(3): the first statement is (2a) together with the fact that the sum in (2a) vanishes only for
s = (c+1)^n. For the second, max_t d(s,t) = max_t d(t̄, s̄); the largest disk of s̄ is on 1-e, so
by the first statement the maximum is attained exactly at t̄ = (2-e)^n, i.e. t = (e-1)^n. For a
perfect state the two maxima are d((c+1)^n, c^n) = h_p(n). ∎

## 4. Remarks

- Why it works. A walk from a perfect tower in which the largest disk goes almost all the way round
  drags every smaller disk at least once round. A disk of s is "ahead" of the corresponding disk of
  the tower by sigma_i steps; it waits until the tower's disk reaches it and then follows. Lemma 1
  says a waiting disk can never be in the way: a larger disk can only move past positions the
  smaller disks have left for good (in the first round).
- The proof of Theorem 1 uses the perfect start (otherwise the smaller disks need not lead), and the
  hypothesis sigma_i <= x_i cannot be dropped. Example, p = 4, n = 2: from 00 to 01 there is a walk of length
  1, but d(03, 01) = 2 > 1 - 3; here disk 0 would have to be "picked up" at peg 3 and never is.
- The induction-on-gates route suggested in the task (compare gate by gate with the perfect
  transfer) is not needed, and its natural lemma is false as stated: for a gate u in {2,3}^m,
  d(s',u) <= d(0^m,u) fails, e.g. s' = 3^m, u = 2^m (three steps against two). The correct
  comparison state depends on the target: it is (c+1)^m with c the peg of the largest disk of u.
- Nothing here uses the values of h_p(n). For p = 3, h_3(n) = 2, 7, 21, 59, 163, 447, 1223, 3343
  (n = 1..8, computed here), Atkinson's long cyclic transfer. For p = 5: 4, 13, 27, 46, 70, 109;
  p = 6: 5, 16, 33, 56, 85.

## 5. Computation (sanity checks only; no step of the proof depends on them)

- `check_bound.c`: exhaustive all-pairs BFS; verifies (2a), (2b), diameter = h_p(n) and uniqueness
  of the diametral pairs for p = 4, n <= 8; p = 3, n <= 8; p = 5, n <= 6; p = 6, n <= 5. Zero
  violations. For p = 4 the diameters are 3, 10, 21, 40, 75, 134, 233, 400.
- `check_pickup.py`: replays the pruned walk of Theorem 1 move by move and asserts legality and the
  end state, together with Lemma 1 and Lemma 2: exhaustively for small (p,n) and on samples up to
  p = 7 and n = 8, both for shortest walks from (c+1)^n and for random walks from perfect states.
- `ecc.py n`: for every target t (p = 4), the farthest source is (c+1)^n and no other perfect state.
- `run_checks.sh` runs all of them.
