# Lemma X for the double-pouring conjecture h(N,3) = 5·2^(N−1): status and new results

Target: Conjecture 17 of G. Jäger and T. Lehtilä, *The generalized double pouring problem: analysis,
bounds and algorithms*, arXiv:2504.03039 (Discrete Appl. Math. 388 (2026)); same statement as the
15 Dec 2025 comment on OEIS A256001.

This document continues `../proof.md` (the earlier document in this workspace; cited below as [P]).

## Status in one paragraph

**The conjecture is NOT proved here. Lemma X of [P] remains open.** What is new and proved by hand
(no computer step in any proof): a second explicit witness family (Theorem A, the "7-cycle witness")
which is M-safe for every sum n ≥ 5.6·2^M with no exceptional set, and is M-safe for no smaller n. Together with
[P] this improves the unconditional upper bound from h(N,3) < 6.25·2^(N−1) to

    5·2^(N−1) ≤ h(N,3) < 5.6·2^(N−1)      for all N ≥ 1,

and shrinks the open part of Lemma X to the residual sums in the interval (5·2^M, 5.6·2^M). Also proved:
a necessary condition for witnesses containing a vessel 1 (Proposition N), which shows that no family
of the form (1, ≈αn, ·) can go below 5.6 except the family of [P], and a small invariant (Lemma Z)
that explains the odd-vessel witnesses seen in the data. Computer search (not a proof) confirms
Lemma X for M ≤ 14, i.e. the conjecture for N ≤ 15.

Nothing in this document is kernel-checked (no Lean). Everything under "proved" is a paper proof written
out in full below; each has in addition been checked numerically (Section 6), but no proof depends on a
computation.

Contents: 1 re-verification of [P]; 2 Theorem A; 3 consequences; 4 Proposition N and Lemma Z;
5 what remains open, with computer evidence and failed attempts; 6 computer checks and reproduction.

---

## 0. Definitions and what is used from [P]

A *state* is a triple of non-negative integers; a *pouring step* picks vessels x ≤ y and replaces them
by 2x, y − x. A state is *p-pourable* if a vessel can be emptied in at most p steps; h(N,3) is the largest
n such that all states of sum n are N-pourable (Jäger–Lehtilä, Definitions 1, 2, 4 with k = 3).

M ≥ 0 is an integer, U = 2^M. A state is *M-safe* if its entries are positive and no state with two
equal entries is reachable from it in at most M steps (0 steps included).

Used from [P] (all re-verified, Section 1):

* [P] Lemma 0 / 0′: for a state with positive entries, M-safe ⇔ not (M+1)-pourable.
* [P] Theorem 1: every state of sum 5·2^(N−1) is N-pourable.
* [P] Theorem 4: for n > 5U, w(n) = (1, ⌊2n/5⌋, n − 1 − ⌊2n/5⌋) is M-safe iff n ∉ R_M, where R_M is the
  set of even n > 5U for which there is k ≡ 2 (mod 4), 2 ≤ k ≤ M − 1, with 2^(k+1) | n − 2^(M−k) and
  n − 2^(M−k) < 6U.
* [P] Lemma X (open): every n ∈ R_M has an M-safe state. [P] Corollary 5: Conjecture 17 ⇔ Lemma X.

---

## 1. Re-verification of the earlier results

I re-read every proof of [P] (Theorem 1, Lemma 3, Lemma 4, Proposition 6, Lemma 5, Theorem 2, the
type I / type II analysis of Section 4, Theorems 3 and 4, Corollary 5, Lemma 8) line by line and re-ran the
independent checks. **I found no error.**

* `verify_w 6 12000` (exhaustive search from w(n) versus the criterion n ∈ R_M): 0 disagreements; 536
  residual n, all unsafe (`data/verify_w_6_12000.txt`).
* `check_lemmas.py 6 300`: Theorem 1 for sums 5, 10, 20, 40, 80 and all word-level assertions pass.
* My own exhaustive searcher (`scripts/wit.c`, written independently of [P]'s `resid.c`) reproduces the six
  witnesses of n = 656 listed in [P] §7.4.

Literature: the Jäger–Lehtilä paper and Frei–Rossmanith–Wehner (FUN 2021) were already in `../src/`.
Beyond the pair criterion (Jäger–Lehtilä Theorems 9/10: two vessels y, z become equal by pouring among
themselves iff (y+z)/gcd(y,z) is a power of two) and Frei et al. Theorem 2 (the lower-bound states
(t−1, t, t+1)-type near n/3, which give one step less than needed here), I found no tool in either
paper that bears on Lemma X.

---

## 2. Theorem A: the 7-cycle witness

For an integer n ≥ 6 put

    v(n) = (1, ⌊5n/14⌋, n − 1 − ⌊5n/14⌋).

**Theorem A.** Let M ≥ 0, U = 2^M and let n ≥ 6 be an integer. Then v(n) is M-safe **if and only if**
n ≥ 5.6·U (that is, 5n ≥ 28U).

There is no residual set: all n ≥ 5.6U, even or odd, any 2-adic valuation.

The "if" part is proved in this section, the "only if" part after Proposition N (Section 4).

### 2.1 Tracked form with general slope

For an integer j ≥ 0 and reals α, θ let T(j, α, θ) denote the triple (x, P, Q) with

    x = 2^j,   P = αn − θx,   Q = (1−α)n − (1−θ)x.        (x + P + Q = n)

**Lemma A1 (step lemma).** Suppose a state equals T(j, α, θ) and x < P < Q. Its successors under the
three possible pouring steps are

* A (pour x into P): (2x, P − x, Q) = T(j+1, α, (θ+1)/2);
* B (pour x into Q): (2x, P, Q − x) = T(j+1, α, θ/2);
* C (pour P into Q): (x, 2P, Q − P), which equals T(j, 2α, 2θ) with the vessel 2P in the role of "P",
  and also equals T(j, 1−2α, 1−2θ) with the vessel Q − P in the role of "P".

*Proof.* The entries are distinct, so every pair admits exactly one pour (smaller into larger).
A: P − x = αn − (θ+1)x = αn − ((θ+1)/2)·2x and Q = (1−α)n − (1 − (θ+1)/2)·2x.
B: P = αn − (θ/2)·2x and Q − x = (1−α)n − (1 − θ/2)·2x.
C: 2P = 2αn − 2θx and Q − P = (1−2α)n − (1−2θ)x; the first labelling needs Q − P =
(1 − 2α)n − (1 − 2θ)x, which is the same identity, and the second needs 2P = (1 − (1−2α))n − (1 − (1−2θ))x,
again the same. ∎

([P] Lemma 3 is the case α ∈ {1/5, 2/5}.)

### 2.2 The slope sequence and the windows

Define α_k for k ≥ 0 by

    α_0 = 5/14,    α_k = 2/7 (k ≡ 1 mod 3),   α_k = 3/7 (k ≡ 2 mod 3),   α_k = 1/7 (k ≡ 0 mod 3, k ≥ 3).

Then α_(k+1) = 1 − 2α_k whenever α_k ∈ {5/14, 2/7, 3/7} (1 − 5/7 = 2/7, 1 − 4/7 = 3/7, 1 − 6/7 = 1/7),
and α_(k+1) = 2α_k when α_k = 1/7. Accordingly, in Lemma A1 the letter C applied in phase k is read as

    θ ↦ 1 − 2θ  if α_k ∈ {5/14, 2/7, 3/7},        θ ↦ 2θ  if α_k = 1/7,

and it leads from slope α_k to slope α_(k+1).

Define closed intervals W_k (windows for D = θ − α_k):

    W_0 = [−5/14, 9/14];
    W_k = 2^k·[−9/14, 5/14]   for k ≥ 1, k ≢ 2 (mod 3);
    W_k = 2^k·[−5/14, 9/14]   for k ≡ 2 (mod 3).

**Lemma A2 (windows).** Let k ≥ 0 and θ − α_k ∈ W_k.
(a) (θ+1)/2 − α_k ∈ W_k and θ/2 − α_k ∈ W_k.
(b) If θ′ is the image of θ under the letter C in phase k, then θ′ − α_(k+1) ∈ W_(k+1).

*Proof.* (b) If θ′ = 1 − 2θ and α_(k+1) = 1 − 2α_k, then θ′ − α_(k+1) = −2(θ − α_k). If θ′ = 2θ and
α_(k+1) = 2α_k, then θ′ − α_(k+1) = 2(θ − α_k). So it suffices to check W_(k+1) ⊇ −2W_k in the first
case and W_(k+1) ⊇ 2W_k in the second.
k = 0: −2W_0 = [−9/7, 5/7] = W_1. k ≡ 1 (mod 3): −2W_k = 2^(k+1)[−5/14, 9/14] = W_(k+1) (k+1 ≡ 2).
k ≡ 2: −2W_k = 2^(k+1)[−9/14, 5/14] = W_(k+1). k ≡ 0, k ≥ 3 (slope 1/7, doubling): 2W_k =
2^(k+1)[−9/14, 5/14] = W_(k+1) (k+1 ≡ 1).

(a) Write W_k = [−ℓ, r] and θ ∈ [α_k − ℓ, α_k + r]. The maps θ ↦ (θ+1)/2 and θ ↦ θ/2 are the
contractions by 1/2 towards 1 and towards 0. An interval [u, v] is mapped into itself by both as soon
as u ≤ 0 and v ≥ 1. Here u = α_k − ℓ ≤ 0 because ℓ ≥ 5/14 ≥ α_k for k = 0, ℓ ≥ 2·(9/14) for k = 1,
ℓ ≥ 4·(5/14) > 3/7 for k ≥ 2. And v = α_k + r ≥ 1: k = 0: 5/14 + 9/14 = 1; k = 1: 2/7 + 5/7 = 1;
k ≥ 2: r ≥ 4·(5/14) > 1. ∎

For the initial state: v(n) = T(0, 5/14, θ_0) with θ_0 = 5n/14 − ⌊5n/14⌋ ∈ [0, 13/14], so
θ_0 − α_0 ∈ [−5/14, 8/14] ⊂ W_0.

### 2.3 Proof of the "if" part of Theorem A

Let n ≥ 5.6U. A *word* is a finite sequence of letters A, B, C; for a word with j letters A/B and k
letters C its length is s = j + k.

**Claim.** For every word of length s ≤ M, with j letters A/B and k letters C: applying the letters
successively to v(n) in the sense of Lemma A1 is legitimate, the resulting state is T(j, α_k, θ) with
θ − α_k ∈ W_k, and it satisfies 0 < x < P < Q.

The claim implies the theorem: by Lemma A1 the states reachable from v(n) in exactly s ≤ M steps are
exactly the states produced by the 3^s words of length s, and each has positive, pairwise distinct entries.

*Proof of the claim.* Induction on s. For s = 0 the state is T(0, α_0, θ_0), θ_0 − α_0 ∈ W_0. If the claim
holds for a word of length s − 1, the state it produces satisfies x < P < Q, so Lemma A1 applies and the
next letter produces T(j, α_k, θ) with the window property by Lemma A2. So what must be proved is:

> if j + k ≤ M and θ − α_k ∈ W_k, then T(j, α_k, θ) has 0 < x < P < Q.

Write α = α_k, W_k = [−ℓ, r], so α − ℓ ≤ θ ≤ α + r, and note x = 2^j ≤ 2^(M−k) = U/2^k. Also x ≥ 1 > 0.

**(i) x < P.** P − x = αn − (1+θ)x. If 1 + θ ≤ 0 this is positive. Otherwise:

* k = 0: no letter C has been used, so θ is obtained from θ_0 ∈ [0, 1) by the maps θ ↦ (θ+1)/2 and
  θ ↦ θ/2, which map [0, 1) into itself. So 1 + θ < 2 and (1+θ)x < 2U ≤ 5n/14 = αn.
  (This is the only place where the hypothesis n ≥ 5.6U is used at full strength.)
* k ≥ 1: (1+θ)x ≤ (1 + α)·U/2^k + (r/2^k)·U.
  k ≡ 1 (mod 3): α = 2/7, r/2^k = 5/14: (1+θ)x ≤ (9/7)(U/2) + (5/14)U = U < 1.6U ≤ 2n/7.
  k ≡ 2 (mod 3): α = 3/7, r/2^k = 9/14: (1+θ)x ≤ (10/7)(U/4) + (9/14)U = U < 2.4U ≤ 3n/7.
  k ≡ 0 (mod 3), k ≥ 3: α = 1/7, r/2^k = 5/14: (1+θ)x ≤ (8/7)(U/8) + (5/14)U = U/2 < 0.8U ≤ n/7.

**(ii) P < Q.** Q − P = (1−2α)n − (1−2θ)x. If 1 − 2θ ≤ 0 this is positive (1 − 2α > 0). Otherwise:

* k = 0: θ ≥ 0, so (1−2θ)x ≤ x ≤ U < 1.6U ≤ 2n/7 = (1−2α)n.
* k ≥ 1: 1 − 2θ ≤ 1 − 2α + 2ℓ, so (1−2θ)x ≤ (1−2α)·U/2^k + 2(ℓ/2^k)·U.
  k ≡ 1 (mod 3): α = 2/7, ℓ/2^k = 9/14: ≤ (3/7)(U/2) + (9/7)U = 1.5U < 2.4U ≤ 3n/7 = (1−2α)n.
  k ≡ 2 (mod 3): α = 3/7, ℓ/2^k = 5/14: ≤ (1/7)(U/4) + (5/7)U = 0.75U < 0.8U ≤ n/7 = (1−2α)n.
  k ≡ 0 (mod 3), k ≥ 3: α = 1/7, ℓ/2^k = 9/14: ≤ (5/7)(U/8) + (9/7)U < 1.4U < 4U ≤ 5n/7 = (1−2α)n.

(i) and (ii) give 0 < x < P < Q. ∎

Remarks.

* Unlike [P] Proposition 6, inequality (ii) holds here also for words of full length M, so no 2-adic
  case analysis is needed: the margin 0.75U < 0.8U in phase k ≡ 2 is what the asymmetric windows buy.
  (With symmetric windows |D| ≤ (9/14)·2^k the estimate fails.)
* Why 7: on the pair (P, Q) the letter C is the doubling map on P/(P+Q). [P] uses the period-4 orbit
  1/5 → 2/5 → 4/5 → 3/5; here the period-3 orbit 1/7 → 2/7 → 4/7 is entered from the pre-periodic point
  5/14 (5/14 → 5/7 ≡ 2/7 → 3/7 → 1/7 → 2/7 …, written with the smaller vessel). The orbit never comes
  within 1/7 of 0 or 1/2 in the phases where the small vessel is still large, and its denominators are
  odd multiples of 7, so the dyadic coincidences that produce R_M cannot occur. The price is the start:
  the vessel P must survive the M doublings of the small vessel, which forces ⌊5n/14⌋ ≥ 2U
  (Proposition N), i.e. n ≥ 5.6U; the 5-cycle start 2/5 only needs n > 5U.

---

## 3. Consequences

**Corollary A.** For every N ≥ 1, with M = N − 1 and U = 2^M:

1. 5·2^(N−1) ≤ h(N,3) < 5.6·2^(N−1).
2. h(N,3) ∈ {5U} ∪ (R_M ∩ (5U, 5.6U)).
3. Every state-sum n ≥ 5.6·2^(N−1) has a state that is not N-pourable (D(n) ≥ N + 1 in the notation of [P]).
4. Conjecture 17 for N is equivalent to: every n ∈ R_M with n < 5.6U has an M-safe state.

*Proof.* Lower bound: [P] Theorem 1. Let n > 5U. If n ≥ 5.6U then v(n) is M-safe (Theorem A), hence not
N-pourable ([P] Lemma 0). If n ∉ R_M then w(n) is M-safe ([P] Theorem 4). So a sum n > 5U all of whose
states are N-pourable lies in R_M ∩ (5U, 5.6U). Items 1–4 follow as in [P] Corollary 5. ∎

**Shape of the remaining set** (elementary from the definition of R_M; cross-checked by enumeration for
M ≤ 18): for M ≥ 5, R_M ∩ (5U, 5.6U) consists of

* all multiples of 8 in (5U, 5.6U), and
* at most three further sums: 5U + 2 if M ≡ 3 (mod 4); 5U + 4 and 5.5U + 4 if M ≡ 0 (mod 4).

(For M = 3: {42}; for M = 4: {84}.)

Previously known upper bounds: 5·2^N − 1 (Jäger–Lehtilä Corollary 16, from Frei–Rossmanith–Wehner
Theorem 2); 6.25·2^(N−1) ([P] Corollary 5).

---

## 4. Two general facts about witnesses

**Proposition N (necessary conditions for a vessel 1).** Let (1, P, Q) with 1 ≤ P ≤ Q be M-safe, and
n = 1 + P + Q. Then

(a) P ≥ 2^(M+1);
(b) if n is even, then Q − P ≥ 2^M + 1.

*Proof.* (a) Suppose P < 2^(M+1). If P = 1 the state has two equal entries. Otherwise let j ≥ 1 with
2^j ≤ P < 2^(j+1); j ≤ M. Put t = P − 2^j ∈ [0, 2^j − 1] and let S ⊂ {0, …, j−1} be the set of binary
digits of t. For i = 0, …, j − 1 in turn pour the small vessel (content 2^i) into the second vessel if
i ∈ S and into the third otherwise. Before step i the second vessel holds at least P − (2^i − 1) ≥
2^j − 2^i + 1 > 2^i and the third at least Q − (2^i − 1) ≥ P − 2^i + 1 > 2^i, so each step is a legal pour of
the small vessel into a larger one. After j ≤ M steps the state is (2^j, P − t, ·) = (2^j, 2^j, ·): two
equal entries (if an equal pair occurred earlier, the state is not M-safe either).

(b) Suppose n is even and d = Q − P ≤ 2^M − 1; by (a) we may assume P ≥ 2^(M+1). d = n − 1 − 2P is odd, so
d ≥ 1. Let j ≥ 1 be minimal with 2^j − 1 ≥ d; then j ≤ M, and t = (2^j − 1 − d)/2 is an integer in
[0, 2^(j−1) − 1]. Pour the small vessel j times, into the second vessel at the steps i that are binary digits
of t and into the third otherwise. Legality: before step i the second vessel holds at least
P − 2^i + 1 > 2^i and the third at least Q − 2^i + 1 > 2^i. Afterwards the second vessel holds P − t and
the third Q − (2^j − 1 − t), and their difference is d − (2^j − 1) + 2t = 0. ∎

**Proof of the "only if" part of Theorem A.** Let n ≥ 6 and 5n < 28U. Then P = ⌊5n/14⌋ satisfies
1 ≤ P < 2U = 2^(M+1), and Q = n − 1 − P ≥ 9n/14 − 1 ≥ 5n/14 ≥ P. By Proposition N(a) the state
v(n) = (1, P, Q) is not M-safe. ∎

**Corollary N.** If n is even, 5U < n and (1, P, Q) is an M-safe state of sum n with P < Q, then

    2U ≤ P ≤ (n − 2 − U)/2,      i.e.   2/ν ≤ P/n < (1 − 1/ν)/2   with ν = n/U.

For ν → 5 both bounds tend to 2/5: the only candidates are P = 2U, …, 2U + (n − 5U − 2)/2, a set of
(n − 5U)/2 integers ending at about 2n/5. In particular for n = 5U + 2 the only candidate is w(n) itself,
which is unsafe when n ∈ R_M; so 5U + 2 with M ≡ 3 (mod 4) **has no M-safe state containing a vessel 1**.
This is the precise sense in which the "power-of-two small vessel" method cannot reach ν = 5 on the
residual set, and why a slope α_0 for a family (1, ⌊α_0 n⌋, ·) must satisfy α_0 ≥ 2/ν: the 7-cycle
start 5/14 gives exactly ν ≥ 5.6, and every α_0 < 2/5 gives a threshold above 5.

**Lemma Z (odd-divisor invariant).** Let a ≥ 3 be odd, a | n, and let (x, P, Q) be a state of sum n with
a | x and a ∤ P. Then x, P, Q are pairwise distinct. If a pouring step is applied that does **not** pour
into the vessel x (i.e. x → P, x → Q, P → Q or Q → P), the new state again has the form (x′, P′, Q′)
with a | x′, a ∤ P′.

*Proof.* Modulo a the state is (0, r, −r) with r ≢ 0; since a is odd, r ≢ −r, and r, −r ≢ 0.
x → P gives (0, r, −r); x → Q gives (0, r, −r); P → Q gives (0, 2r, −2r); Q → P gives (0, −2r, 2r); and
2r ≢ 0 since a is odd. ∎

So for such a state an equal pair can only arise after some vessel has been poured *into* the vessel
divisible by a, which requires that vessel to have become the smaller one of a pair. The state after
such a step is ≡ (−r, 2r, −r) (P poured into x) or (r, r, −2r) (Q poured into x) mod a and has lost the
protection. This explains why
almost all witnesses found for the hard sums have an odd smallest vessel a that either divides n or
has P in a specific residue class mod a, but it does not by itself prove safety, because for n close to
5U the vessel a·2^j overtakes the other vessels before M steps are over.

---

## 5. What remains open

> **Lemma X′ (open; equivalent to Conjecture 17 by Corollary A).** For every M ≥ 3 and every
> n ∈ R_M with n < 5.6·2^M there is an M-safe state of sum n.

Not proved for any infinite family of residual n < 5.6U. What I tried, and what the data say
(all of this is computer evidence or heuristics, **not proof**):

**5.1 Exhaustive existence (computer).** Every residual n has an M-safe state for M = 10, 12, 13, 14
(all multiples of 8 in (5U, 6.25U); `scripts/mina.cpp`, which searches states (a, P, n−a−P) in order of
increasing a and stops at the first M-safe one). [P] has all M ≤ 12 by a different program. Combined:
Lemma X holds for all M ≤ 14, so **h(N,3) = 5·2^(N−1) for N ≤ 15, computer-assisted**. (The OEIS comment
reports a check of all sums up to 880 000, which is not re-verified here.) The witnesses found for
M = 10, 12, 13, 14 were all re-checked by an independent pure-Python breadth-first search
(`scripts/recheck.py`).

**5.2 Smallest vessel needed.** For M = 13, 14 and residual n < 5.6U (1842 sums) the minimal smallest
vessel a of a witness is: a = 1 for 596 sums, 2 for 582, 3 for 222, 4 for 201, 5 for 109, 8 for 39, 7 for 30,
13 for 19, 11 for 12, 17 for 11, 16 for 9, 9 for 7, 10 for 2, 31 for 2, 14 for 1. For residual n ≥ 5.6U it is
always 1, in agreement with Theorem A. The worst cases are of the form n = q·2^e with q a prime-like
odd number just above 5·2^i (41·2^e needs a = 31; [P] §7.3 found the same chain to be the thinnest).

**5.3 n ≡ 8 (mod 16): states (2, P, n−2−P), P odd near 3n/10.** These are lifts ([P] Lemma 8) of
(1, ≈3m/5, ≈2m/5), m = n/2; after one C-step they follow the 5-cycle. [P] §7.4 reports a witness of this
shape with |P − 3n/10| ≤ 12 for all residual n ≡ 8 (mod 16), n ≤ 51200, except 168, 184, 2568, 40968
(the last two are 5U + 8); I did not redo that census, but my searches agree where they overlap (for
instance 81928 = 5·2^14 + 8 has the witness (2, 24579, 57347)). I could not find a closed rule for P:
the rule "largest odd P with 10P ≤ 3n + 10" fails for 25 of the 1278 such n with M ≤ 13
(`data/ruleB.txt`), and the set of good P has gaps governed by 2-adic conditions I did not resolve.
No theorem.

**5.4 16 | n.** Towers (2^i, P, Q) with P, Q odd (tested for M = 10 only, `scripts/tower.cpp`) work for
most n with v_2(n) = 4 (i = 2, P ≈ 3n/20), sometimes for v_2(n) = 5, and never for v_2(n) ≥ 6. No theorem.

**5.5 Odd a dividing n (Lemma Z families).** Tested: states (a, P, n − a − P) with a | n odd and
P ∈ (2n/5 − a, 2n/5], a ∤ P.

* a = 5: for **every** n ≡ 0 (mod 5) in (5U, 10U], M ≤ 12, all four such states are M-safe (0 failures
  in 32 760 states, `data/c35.txt`). Conjecture C5: this holds for all M.
* a = 3: for every n ≡ 0 (mod 3) in (5U, 10U], M ≤ 12, the candidate P ≢ 0 (mod 3) in (2n/5 − 3, 2n/5] is
  M-safe unless n < 6U and P ≡ n/3 − 2^(M−1) (mod 3); in that excluded class it is always unsafe
  (25 480 safe as predicted, 1820 unsafe as predicted, 0 exceptions). Conjecture C3: this holds for all M.
  Two of the three sporadic residual sums are divisible by 3: 5U + 2 (M ≡ 3 mod 4) and 5U + 4
  (M ≡ 0 mod 4), and for them (3, U, n − 3 − U) is M-safe for M = 3, 4, 7, 8, 11, 12 (computer; no proof
  for general M). The third, 5.5U + 4, has witnesses with a vessel 1 for M = 8, 12.
* a = 17, 19, 37, 257: all candidates safe for all n ∈ (5U, 6.25U) with a | n (M = 11; also M = 10 for
  17, 19). a = 11, 23, 41, 43, 47: every such n has a safe candidate except exactly n = a·2^e. a = 7, 9, 13, 15, 21, …: some but not all residues work.
  (`data/cdiv.txt`.)

These would settle the residual sums divisible by 3 or 5 (and with more work other small odd primes),
but **not** Lemma X′: sums n = 2^e·q with q having no small odd prime factor (41·2^e, 43·2^e, 83·2^e, …)
need a vessel a not dividing n. I did not prove C3 or C5 either: the size estimates of Section 2 break
down in the last ≈ log_2(a) + 1 steps, where the vessel a·2^j overtakes P, a pour into it becomes
possible and Lemma Z stops applying; the excluded residue class for a = 3 shows that the endgame is a
genuine 2-adic/3-adic condition.

**5.6 Why I do not see a short proof.** By Corollary N no witness with a vessel 1 exists near 5U on the
residual set, so the witness must have a "small" vessel a ≥ 2, and the data (5.2) show that the
admissible a depends on the arithmetic of n (its 2-adic valuation and its residues modulo small odd
numbers) with no uniform choice. A proof would need either (i) a finite covering system of witness
families indexed by residue classes of n, each with an endgame analysis like [P] §4, plus a separate
argument for the thin chains q·2^e; or (ii) a non-constructive counting argument showing that the
number of M-safe states is positive (the counts in [P] §7.3 grow like 1.7^e to 2^e along chains, but
I have no handle on a lower bound).

---

## 6. Computer checks and reproduction

None of these is used in a proof. All programs are in `scripts/` (C/C++/Python, exact integer
arithmetic; the C++ tools share one memoised exact depth-first search `safe(a,b,c,D)`), outputs in `data/`.
M always denotes the largest M with 5·2^M < n unless stated.

| program | what it checks | range | result |
|---|---|---|---|
| `thmA MMIN MMAX` | Theorem A, both directions: v(n) M-safe for all n ∈ [⌈5.6U⌉, 12U]; v(n) not M-safe for all n ∈ (5U, 5.6U) | every n, M = 1,…,14 | 0 unsafe above, 0 safe below (`data/thmA_1_12.txt`, `data/thmA_13_14.txt`) |
| `check_thmA.py 8` | Lemma A1, Lemma A2 and the inequalities 0 < x < P < Q along **all** words of length ≤ M, exact rationals | M ≤ 8; all n ∈ [⌈5.6U⌉, 7U] for M ≤ 5, samples for M = 6, 7, 8 | 617 819 words, all assertions pass (`data/check_thmA.log`) |
| `propN 10` | Proposition N | all states (1, P, Q) of sum ≤ 8U, M ≤ 10 | 17 988 779 states satisfying a hypothesis, none M-safe (`data/propN.txt`) |
| `verify_w 6 12000` ([P]'s program) | [P] Theorem 4 | all n ≤ 12000 | 0 disagreements (`data/verify_w_6_12000.txt`) |
| `mina LO HI 8` | existence of an M-safe state for residual n | all residual n for M = 10, 12, 13, 14 | a witness for every n (`data/mina_M*.txt`) |
| `recheck.py FILE` | independent re-check of the `mina` witnesses (pure Python BFS) | all witnesses, M = 10, 12, 13, 14 | all confirmed (`data/recheck_M13_M14.txt`) |
| `c35 1 12` | conjectures C3, C5 of §5.5 | all n ∈ (5U, 10U], M ≤ 12 | 0 exceptions (`data/c35.txt`) |
| `cdiv a 10 11` | §5.5, other odd a | M = 10, 11 | `data/cdiv.txt` |
| `ruleB 4 13` | the P-rule of §5.3 | M ≤ 13 | rule fails for 25 sums (`data/ruleB.txt`) |

Exploration tools (no claims rest on them): `wit` (all M-safe states of a sum), `fam`, `fam2`, `win`,
`three`, `seven`, `tower`, `wa`, `kill.py`.

Reproduction (from this directory; each finishes in seconds to a few minutes on one core, except
`thmA 13 14` and the `mina` runs for M = 14, which take longer):

    cd scripts
    g++ -O2 -o thmA thmA.cpp && ./thmA 1 12
    python3 check_thmA.py 8
    g++ -O2 -o propN propN.cpp && ./propN 10
    gcc -O2 -o verify_w verify_w.c && ./verify_w 6 12000
    g++ -O2 -o mina mina.cpp && ./mina 40968 51192 8 > m13.txt && python3 recheck.py m13.txt
    g++ -O2 -o c35 c35.cpp && ./c35 1 12
    g++ -O2 -o ruleB ruleB.cpp && ./ruleB 4 13

## 7. Summary of status

| statement | status |
|---|---|
| [P] Theorems 1–4, Corollary 5 | paper proofs in [P]; re-read, no error found; numerically re-checked |
| Theorem A (v(n) M-safe ⇔ n ≥ 5.6·2^M) | **proved for all M, n** (paper proof, Sections 2 and 4); numerically checked for all n ≤ 12U, M ≤ 14 |
| Corollary A: 5·2^(N−1) ≤ h(N,3) < 5.6·2^(N−1); h(N,3) ∈ {5U} ∪ (R_M ∩ (5U, 5.6U)) | **proved for all N** |
| Proposition N, Corollary N, Lemma Z | **proved** |
| Lemma X′ / Conjecture 17 for N ≤ 15 | computer-checked (exhaustive witness search; not kernel-checked) |
| Conjectures C3, C5 (§5.5) | computer-checked for M ≤ 12 only; no proof |
| Lemma X′ for all M, i.e. Conjecture 17 | **open** |
