# Double pouring with three vessels: towards h(N,3) = 5·2^(N−1)

Target: Conjecture 17 of G. Jäger and T. Lehtilä, *The generalized double pouring problem: analysis,
bounds and algorithms*, arXiv:2504.03039 (Discrete Appl. Math. 388 (2026)); the same statement is the
comment of 15 Dec 2025 on OEIS A256001.

**Status of this document: the conjecture is NOT fully proved here.** What is proved (by hand, no
computer assistance needed) is:

* Theorem 1: h(N,3) ≥ 5·2^(N−1) for all N ≥ 1.
* Theorems 2–4: for every n > 5·2^M an explicit state w(n) of sum n, and an exact criterion for when
  w(n) is not (M+1)-pourable (it is not iff n ∉ R_M). It is not (M+1)-pourable for every odd n, for every even n ≥ 6·2^M + 2^(M−2),
  and for every even n outside an explicit thin residual set R_M (essentially the multiples of 8 in
  (5·2^M, 6.25·2^M)).
* Corollary 5: 5·2^(N−1) ≤ h(N,3) < 6.25·2^(N−1), h(N,3) is even for N ≥ 2, h(N,3) ∈ {5·2^(N−1)} ∪ R_(N−1), and
  h(N,3) = 5·2^(N−1) exactly for N ≤ 3. (Previously known: 5·2^(N−1) ≤ h(N,3) ≤ 5·2^N − 1 in general,
  exact values only by computation.)

**The gap** is Section 7: sums n in the residual set R_M. For those the witness w(n) provably fails, and
only computer evidence is available.

Every statement below marked "Lemma/Proposition/Theorem" has a complete proof in the text. Section 8
lists what the computer was used for (independent numerical checks of every lemma, and evidence for the
gap). No proof step depends on a computation.

---

## 0. Definitions (from the source)

Jäger–Lehtilä, Definitions 1, 2, 4 (k = 3):

* A *state* is a triple of non-negative integers. A *pouring step* picks two vessels with contents
  x ≤ y and replaces them by 2x and y − x.
* A state is *p-pourable* if some vessel can be emptied (made 0) in at most p pouring steps.
* h(N,3) is the largest positive integer n such that all states of sum n are N-pourable.

Write D(n) for the least p such that all states of sum n are p-pourable. D is not monotone in n, so
h(N,3) = 5·2^(N−1) is equivalent to the conjunction of

* (U) every state of sum 5·2^(N−1) is N-pourable, and
* (L) for **every** n > 5·2^(N−1) there is a state of sum n that is not N-pourable.

(U) is Theorem 1. (L) is what Theorems 2–4 address; with M = N − 1 it reads: for every n > 5·2^M there
is a state of sum n that is not (M+1)-pourable.

Notation: M ≥ 0 is an integer, U = 2^M. A state is *M-safe* if all its entries are positive and no state
having two equal entries is reachable from it in at most M pouring steps (the state itself counts as
reachable in 0 steps).

**Lemma 0.** An M-safe state is not (M+1)-pourable.

*Proof.* Let s_0, s_1, …, s_p be a sequence of states, each obtained from the previous one by a pouring
step, with s_0 the given state, s_p containing a 0 and p minimal. All entries of s_0 are positive, so
p ≥ 1 and s_(p−1) has positive entries. The step s_(p−1) → s_p replaces positive x ≤ y by 2x > 0 and
y − x, so y − x = 0, i.e. s_(p−1) has two equal entries. Since the state is M-safe, p − 1 > M. ∎

**Lemma 0′ (converse).** A state with positive entries that is not M-safe is (M+1)-pourable. So for states
with positive entries: M-safe ⇔ not (M+1)-pourable.

*Proof.* Some state with two equal entries is reached in at most M steps; pouring one of the equal
vessels into the other empties it. ∎

---

## 1. The bound h(N,3) ≥ 5·2^(N−1)

**Theorem 1.** For N ≥ 1 every state of sum 5·2^(N−1) is N-pourable.

*Proof.* Induction on N. A state containing a 0 is 0-pourable, so consider positive entries.

N = 1: the positive triples of sum 5 are, up to order, (1,1,3) and (1,2,2). Each has two equal entries;
pouring one into the other gives a 0. So every state of sum 5 is 1-pourable.

N → N+1: let (a,b,c) have sum 2m, m = 5·2^(N−1). The number of odd entries is even, so it is 0 or 2.
If it is 2, pour between the two odd entries x ≤ y: they become 2x and y − x, both even, and the third
entry was even. So after at most one step all entries are even, say (2a′,2b′,2c′) with a′+b′+c′ = m.
Pouring commutes with multiplication by 2 (x ≤ y ⇔ 2x ≤ 2y, and (2·2x, 2y − 2x) = 2·(2x, y − x)), so
a sequence of at most N steps emptying a vessel of (a′,b′,c′) (induction hypothesis) also empties a
vessel of (2a′,2b′,2c′). Total: at most N + 1 steps. ∎

(The same argument gives D(2m) ≤ D(m) + 1 for every m.)

---

## 2. The witness and the tracked form

Fix n and M with n > 5U, U = 2^M. Put

    b = ⌊2n/5⌋,  c = n − 1 − b,  w(n) = (1, b, c),  θ_0 = 2n/5 − b ∈ {0, 1/5, 2/5, 3/5, 4/5}.

For an integer j ≥ 0, τ ∈ {1,2} and a real θ let T(j,τ,θ) denote the triple (x, P, Q) with

    x = 2^j,   P = τn/5 − θx,   Q = (5−τ)n/5 − (1−θ)x.

(x + P + Q = n.) So w(n) = T(0, 2, θ_0).

**Lemma 3 (step lemma).** Suppose a state equals T(j,τ,θ) and x < P < Q. Then its successors under the
three possible pouring steps are

* A (pour x into P): T(j+1, τ, (θ+1)/2);
* B (pour x into Q): T(j+1, τ, θ/2);
* C (pour P into Q): T(j, 2, 2θ) if τ = 1, and T(j, 1, 1 − 2θ) if τ = 2.

*Proof.* The entries are distinct, so each pair admits exactly one pouring step (smaller into larger).
A: (2x, P − x, Q), and P − x = τn/5 − (θ+1)x = τn/5 − ((θ+1)/2)·2x, Q = (5−τ)n/5 − (1 − (θ+1)/2)·2x.
B: (2x, P, Q − x), and P = τn/5 − (θ/2)·2x, Q − x = (5−τ)n/5 − (1 − θ/2)·2x.
C: (x, 2P, Q − P) with 2P = 2τn/5 − 2θx and Q − P = (5−2τ)n/5 − (1−2θ)x. If τ = 1 the vessel 2P is
the new "τ = 2" vessel with parameter 2θ, and Q − P = 3n/5 − (1 − 2θ)x. If τ = 2 the vessel Q − P =
n/5 − (1−2θ)x is the new "τ = 1" vessel with parameter 1 − 2θ, and 2P = 4n/5 − (1 − (1−2θ))x. ∎

A *word* is a finite sequence of letters A, B, C. For a word with j letters from {A,B} and k letters C,
its length is s = j + k.

Define integers L_k, R_k by (L_0, R_0) = (0, 1) and

    k even:  L_(k+1) = 2R_k − 1,  R_(k+1) = 2L_k + 1;      k odd:  L_(k+1) = 2L_k,  R_(k+1) = 2R_k.

(So (L_k,R_k) = (0,1), (1,1), (2,2), (3,5), (6,10), (19,13), (38,26), …) By induction L_k + R_k = 2^k,
L_k ≥ 0, R_k ≥ 1, and L_k ≥ 1 for k ≥ 1. Hence

    (2.1)   L_k ≤ 2^k − 1 for all k ≥ 0;   R_k ≤ 2^k − 1 for all k ≥ 1;   R_0 = 1.

Put I_k = [−L_k, R_k] and τ_k = 2 for even k, τ_k = 1 for odd k.

**Lemma 4 (windows).** The affine maps θ ↦ (θ+1)/2 and θ ↦ θ/2 map I_k into I_k. The map θ ↦ 1 − 2θ
maps I_k onto I_(k+1) for even k, and θ ↦ 2θ maps I_k onto I_(k+1) for odd k.

*Proof.* (θ+1)/2 ≤ (R_k+1)/2 ≤ R_k since R_k ≥ 1, and (θ+1)/2 ≥ (1 − L_k)/2 ≥ −L_k since L_k ≥ 0.
θ/2 lies between −L_k/2 ≥ −L_k and R_k/2 ≤ R_k. The last two claims are the definition of L, R. ∎

**Proposition 6 (tracking).** Let n > 5U. Let a word of length s ≤ M with j letters A/B and k letters C
be applied to w(n) in the sense of Lemma 3 (A, B, C denote the three pours of Lemma 3). Then the
resulting state is T(j, τ_k, θ) for some θ ∈ I_k, it is the state reached by the corresponding pouring
steps, and

* (i) x < P and x < Q;
* (ii) if s ≤ M − 1, then P < Q.

Consequently the states reachable from w(n) in exactly s ≤ M pouring steps are exactly the states
produced by the 3^s words of length s.

*Proof.* Induction on s. For s = 0 the state is T(0,2,θ_0), θ_0 ∈ [0,1) ⊂ I_0. If the claim holds for
a word of length s − 1 ≤ M − 1, then by (i), (ii) Lemma 3 applies to its state, so the three successors
are the tracked states named there, and by Lemma 4 their parameters lie in I_k (letters A, B) resp.
I_(k+1) with τ switching (letter C). It remains to prove (i), (ii) for a state T(j,τ_k,θ), θ ∈ I_k,
j + k = s. Note x = 2^j = 2^(s−k) and 2^M = U < n/5.

(i) P − x = τn/5 − (1+θ)x. If 1 + θ ≤ 0 this is positive. Otherwise, using θ ≤ R_k and x = 2^(s−k) ≤ 2^(M−k), (1+θ)x ≤ (1 + R_k)·2^(M−k), and
1 + R_k ≤ τ_k·2^k: for k = 0 this is 2 ≤ 2, for k = 1 it is 2 ≤ 2, and for k ≥ 2 it is (2.1). Hence
(1+θ)x ≤ τU < τn/5. Next Q − x = (5−τ)n/5 − (2−θ)x, which is positive if 2 − θ ≤ 0; otherwise 2 − θ ≤ 2 + L_k ≤ 2^k + 1 ≤ 3·2^k ≤ (5−τ)2^k,
so (2−θ)x ≤ (5−τ)U < (5−τ)n/5.

(ii) Q − P = (5−2τ)n/5 − (1−2θ)x. Now s ≤ M − 1 gives x ≤ 2^(M−1−k), and 1 − 2θ ≤ 1 + 2L_k ≤
2^(k+1) − 1 by (2.1). So (1−2θ)x < 2^(k+1)·2^(M−1−k) = U < n/5 ≤ (5−2τ)n/5. ∎

**Corollary 7.** Let n > 5U. All states reachable from w(n) in at most M steps have positive, pairwise
distinct entries, except possibly that P = Q for a state produced by a word of length exactly M.
In particular w(n) is M-safe if and only if no word of length exactly M produces a state with P = Q.

*Proof.* Proposition 6 (i), (ii); x ≥ 1. ∎

**Lemma 5 (words without A, B).** Let n > 5U and 0 ≤ k ≤ M. The state produced by the word C^k has
P ≠ Q.

*Proof.* For the word C^i with i ≤ k − 1 we have x = 1 and P < Q (Proposition 6 (ii)), P + Q = n − 1.
The step C replaces (P,Q) by (2P, Q − P), and Q − P = (n−1) − 2P ≡ 2Q (mod n−1). So after C^k the two
large vessels are congruent to 2^k·b and 2^k·c modulo n − 1. If they were equal, both would equal
(n−1)/2, hence (n−1) | 2^(k+1)·b. Write b = (2n − ρ)/5 with ρ ∈ {0,…,4}. Then
5·2^(k+1)·b = 2^(k+1)(2(n−1) + 2 − ρ) ≡ 2^(k+1)(2 − ρ) (mod n−1), so (n−1) | 2^(k+1)(2−ρ).
If ρ ≠ 2, then 0 < |2^(k+1)(2−ρ)| ≤ 2·2^(M+1) = 4U < 5U ≤ n − 1, impossible. If ρ = 2, then
b = 2(n−1)/5 and (n−1) | 2^(k+2)(n−1)/5 would force 5 | 2^(k+2), impossible. ∎

---

## 3. Odd sums

**Theorem 2.** Let n be odd and n > 5·2^M (M ≥ 0). Then w(n) = (1, ⌊2n/5⌋, n − 1 − ⌊2n/5⌋) is M-safe,
hence not (M+1)-pourable.

*Proof.* By Corollary 7 it suffices to show P ≠ Q for every word of length M. If the word has j ≥ 1
letters A/B, then P + Q = n − 2^j is odd, so P ≠ Q. If j = 0 the word is C^M and Lemma 5 applies.
Lemma 0 finishes the proof. ∎

---

## 4. Even sums

Let n be even, n > 5U. By Corollary 7, w(n) fails to be M-safe exactly when some word of length M
with j letters A/B and k = M − j letters C produces P = Q. We go through the cases.

* j = 0: P + Q = n − 1 is odd. No equality.
* k odd (τ = 1): Q − P = 3n/5 − (1−2θ)x with 1 − 2θ ≤ 2^(k+1) − 1 < 3·2^k and x = 2^(M−k), so
  (1−2θ)x < 3U < 3n/5. No equality.
* k = 0 (τ = 2): θ ∈ [0,1], so (1 − 2θ)x ≤ U < n/5 and Q − P > 0. No equality.
* k even, k ≥ 2, j ≥ 1: two types of words.

**Type II: the word is not of the form (A|B)^j C^k.** Then its last letter from {A,B} has
k_1 ≥ 1 letters C somewhere before it and is followed by exactly k_2 = k − k_1 ≥ 0 letters C (and nothing else).

Put p_i = 2/5 for even i and p_i = 1/5 for odd i. The C-maps of Lemma 3 satisfy
(1 − 2θ) − 1/5 = −2(θ − 2/5) and 2θ − 2/5 = 2(θ − 1/5); i.e. if a state has i letters C so far and
parameter θ, then one more C changes θ − p_i into ∓2(θ − p_i) = θ′ − p_(i+1).

Just before that last A/B letter the parameter is some θ⁻ ∈ I_(k_1); just after it, θ_1 ∈
{(θ⁻+1)/2, θ⁻/2} ⊂ [−L_(k_1)/2, (R_(k_1)+1)/2]. Using (2.1) with k_1 ≥ 1 and 1/5 ≤ p ≤ 2/5:

    θ_1 − p ≤ (R_(k_1)+1)/2 − 1/5 ≤ 2^(k_1 − 1) − 1/5,
    p − θ_1 ≤ L_(k_1)/2 + 2/5 ≤ 2^(k_1 − 1) − 1/2 + 2/5 = 2^(k_1 − 1) − 1/10.

So |θ_1 − p_(k_1)| ≤ 2^(k_1 − 1) − 1/10, and after the remaining k_2 letters C the final parameter θ
(k even, p_k = 2/5) satisfies |θ − 2/5| ≤ 2^(k−1) − 2^(k_2)/10. Therefore

    1 − 2θ ≤ 1 − 4/5 + 2^k − 2^(k_2)/5 = 2^k + (1 − 2^(k_2))/5 ≤ 2^k,

and (1 − 2θ)x ≤ 2^k·2^(M−k) = U < n/5, i.e. Q − P > 0. **No equality for type II words.**

**Type I: the word is (A|B)^j C^k,** j = M − k ≥ 1, k even ≥ 2. Let x = 2^j and m = n − x. After the
block (A|B)^j the state is T(j, 2, θ) with θ ∈ [0,1): indeed θ_0 ∈ [0,1) and both θ ↦ (θ+1)/2,
θ ↦ θ/2 preserve [0,1). Call its second entry P_0 = 2n/5 − θx (an integer). The following k letters C
leave the small vessel x unchanged. The states produced by (A|B)^j C^i with 0 ≤ i ≤ k − 1 have length
≤ M − 1, so they satisfy P < Q (Proposition 6 (ii)); hence each of the k letters C replaces a pair (P,Q)
with P < Q, P + Q = m, by (2P, Q − P) ≡ (2P, 2Q) (mod m). So after C^k the two large vessels are
≡ 2^k·P_0 and 2^k·(m − P_0) (mod m), both lie in (0,m), and (m = n − 2^j is even) they are equal iff both equal m/2, which
implies

    2^(k+1)·P_0 = t·m  for an odd integer t.

Substituting P_0 = 2n/5 − θx and n = m + x:

    m·(5t − 2^(k+2)) = 2^(k+1)·x·(2 − 5θ) = 2U·(2 − 5θ) ∈ (−6U, 4U].

Since k ≥ 2, m = n − U/2^k > 5U − U/4 = 4.75U, so the integer 5t − 2^(k+2) lies in (−6/4.75, 4/4.75],
i.e. it is −1 or 0. It is not 0 because 5 ∤ 2^(k+2). Hence 5t = 2^(k+2) − 1, which forces
2^(k+2) ≡ 1 (mod 5), i.e. **k ≡ 2 (mod 4)**, t = t_k := (2^(k+2) − 1)/5 (which is odd), and then:

* 2^(k+1)·P_0 = t_k·m with t_k odd gives **2^(k+1) | m = n − 2^(M−k)**;
* m·(−1) = 2U(2 − 5θ) gives θ = 2/5 + m/(10U), and θ < 1 gives **m < 6U**.

Conversely, suppose k ≡ 2 (mod 4), 2 ≤ k ≤ M − 1, 2^(k+1) | m := n − 2^(M−k) and m < 6U. Put
P* = t_k·m/2^(k+1) (an integer) and θ* = 2/5 + m/(10U); one checks 2n/5 − θ*·x = P* from
5t_k = 2^(k+2) − 1. Since n > 5U, m > 4.75U gives θ* ∈ (0.875, 1) ⊂ [0,1), so u := θ*x − θ_0 = b − P* is
an integer with −θ_0 ≤ u < x − θ_0, i.e. 0 ≤ u ≤ x − 1. The words (A|B)^j produce exactly the states
(x, b − u, c − (x − 1 − u)) for all integers 0 ≤ u ≤ x − 1 (binary expansion of u: the letter at
position i is A iff bit i of u is 1; each A subtracts the current x = 2^i from P). So some word
(A|B)^j produces P_0 = P*, and then C^k gives vessels ≡ 2^k·P* = t_k·m/2 ≡ m/2 (mod m), both in (0,m),
hence equal to m/2: P = Q. So w(n) is not M-safe.

Collecting:

**Definition (residual set).** For M ≥ 0 let R_M be the set of even n > 5·2^M for which there is an
integer k ≡ 2 (mod 4), 2 ≤ k ≤ M − 1, with 2^(k+1) | n − 2^(M−k) and n − 2^(M−k) < 6·2^M.

**Theorem 4 (exact criterion).** Let n > 5·2^M. The state w(n) is M-safe if and only if n ∉ R_M.
Equivalently (Lemmas 0, 0′): w(n) is (M+1)-pourable if and only if n ∈ R_M.

*Proof.* Odd n: Theorem 2 (and R_M contains only even numbers). Even n: the case analysis above. ∎

**Theorem 3 (large sums).** If n ≥ 6·2^M + 2^(M−2), then n ∉ R_M; so w(n) is M-safe for every
integer n ≥ 6.25·2^M.

*Proof.* R_M = ∅ for M ≤ 2. For M ≥ 3 and 2 ≤ k ≤ M − 1, n − 2^(M−k) ≥ n − 2^(M−2) ≥ 6·2^M. ∎

Remarks on R_M.

* R_M ⊂ (5·2^M, 6.25·2^M), and R_M = ∅ for M ≤ 2.
* The condition for k = 2 is: 8 | n − 2^(M−2) and n < 6.25·2^M. For M ≥ 5 this says 8 | n. For k ≥ 6
  with M − k ≥ 3 the condition implies 8 | n. So for M ≥ 5: R_M consists of all multiples of 8 in
  (5·2^M, 6.25·2^M), together with at most two sporadic classes that are not multiples of 8:
  n ≡ 2 (mod 2^M) when M ≡ 3 (mod 4) (k = M − 1), and n ≡ 4 (mod 2^(M−1)) when M ≡ 0 (mod 4) (k = M − 2),
  subject to the size condition. Examples: R_3 = {42}, R_4 = {84, 92},
  R_5 = {168, 176, 184, 192}, R_7 ∋ 642.

---

## 5. Consequences for h(N,3)

**Corollary 5.** For every N ≥ 1, with M = N − 1:

1. 5·2^(N−1) ≤ h(N,3) < 6.25·2^(N−1). (Jäger–Lehtilä Corollary 16, from Frei–Rossmanith–Wehner, had the
   upper bound 5·2^N − 1.)
2. h(N,3) ∈ {5·2^(N−1)} ∪ R_(N−1). In particular h(N,3) is even for N ≥ 2 (h(1,3) = 5), and for N ≥ 6 it is 5·2^(N−1), a
   multiple of 8, or one of the sporadic values described above.
3. h(N,3) = 5·2^(N−1) for N = 1, 2, 3 (i.e. h = 5, 10, 20), with a computer-free proof.
4. Conjecture 17 for a given N is equivalent to: every n ∈ R_(N−1) admits a state that is not N-pourable.
5. D(5·2^(N−1)) = N exactly (this settles the second half of the OEIS comment, "the diameter of
   S = 5·2^(n−1) is n", for all n), and D(n) ≥ N + 1 for every n > 5·2^(N−1) outside R_(N−1), in particular
   for every n ≥ 6.25·2^(N−1).

*Proof.* The set of n all of whose states are N-pourable contains 5·2^M (Theorem 1) and, by what follows,
is contained in [1, 6.25·2^M), so its maximum h(N,3) exists. Let n > 5·2^(N−1) = 5·2^M. Theorem 4 holds for every M with n > 5·2^M
(not only the largest one), so if n ∉ R_M then w(n) is M-safe, hence not N-pourable (Lemma 0), and n is not
a sum all of whose states are N-pourable. So every such sum lies in {5·2^M} ∪ R_M or is smaller than 5·2^M;
together with Theorem 1 this gives 2 and 4. Item 1 follows from R_M ⊂ (5·2^M, 6.25·2^M), and item 3 from
R_0 = R_1 = R_2 = ∅. Item 5: D(5·2^(N−1)) ≤ N is Theorem 1. For N = 1 the state (1,1,3) is not 0-pourable.
For N ≥ 2 put M′ = N − 2; then n = 5·2^(N−1) = 10·2^(M′) > 5·2^(M′) and n ≥ 6.25·2^(M′), so n ∉ R_(M′) and
w(n) is not (M′+1)-pourable, i.e. not (N−1)-pourable. The second statement was shown above. ∎

---

## 6. Why the witness is natural (not needed for the proofs)

On the pair (P,Q) the step C is the doubling map modulo P + Q, and 2/5 → 4/5 → 3/5 → 1/5 → 2/5 is the
periodic orbit of the doubling map that stays farthest from 0 subject to P, Q ≥ 2U at the start, which
is forced: a vessel of content v ∈ [2^i, 2^(i+1)) is matched by the small vessel after i pours of the
small vessel alone. The small vessel 2^j stays below n/5 for M steps exactly when n > 5·2^M. The only
remaining coincidence is the 2-adic one isolated in Section 4.

---

## 7. THE GAP: the residual sums

**Not proved (this is the whole gap):**

> **Lemma X (open).** For every M ≥ 3 and every n ∈ R_M there is an M-safe state of sum n
> (equivalently, by Lemmas 0 and 0′, a state that is not (M+1)-pourable).

By Corollary 5, Conjecture 17 is equivalent to Lemma X. What is known about it:

**7.1 (proved) The explicit witness fails there.** For n ∈ R_M the state w(n) is not M-safe (Theorem 4);
the only equal pairs within M steps come from the words (A|B)^(M−k) C^k of Section 4.

**7.2 (proved) Exact recursion for witness sets along n → 2n.**

**Lemma 8.** Let D ≥ 1 (part (a) also holds for D = 0) and let s be a state of sum 2m with positive entries.
(a) If all entries of s are even, s = 2w, then s is D-safe iff w is D-safe.
(b) Otherwise s has exactly two odd entries p, p′ and one even entry. If s is D-safe, then p ≠ p′, say
p < p′, and pouring p into p′ gives a state 2w where w is a (D−1)-safe state of sum m having p as an
entry; s is obtained from 2w by halving the entry 2p and adding p to another entry ("lift of w").
(c) A state with pairwise distinct positive entries is D-safe iff its three successors are (D−1)-safe.

*Proof.* (c) is the definition (the three pours of a state with distinct entries are its only successors).
(a) Pouring commutes with doubling. (b) The sum is even, so the number of odd entries is 0 or 2. Distinct
entries and (c): the successor (2p, p′ − p, even) has all entries even and is (D−1)-safe, so (a) applies. ∎

Hence the set of D-safe states of sum 2m equals 2·{D-safe states of sum m} ∪ {lifts s of (D−1)-safe
states w of sum m such that the other two successors of s are (D−1)-safe}. `scripts/chain.cpp` uses
this to compute the complete witness sets along chains n = q·2^e exactly.

**7.3 (computer, exhaustive; evidence only)**

* Every n ∈ R_M with M ≤ 12 (that is, every residual sum n ≤ 25600; there are 1276 of them, and the next
  one exceeds 40960) has an M-safe state (`scripts/resid.c`, exhaustive backward search over all states;
  the minimum number of witnesses is 6, at n = 176, 328 and 656). With Corollary 5 this gives
  h(N,3) = 5·2^(N−1) for all N ≤ 13, computer-assisted (consistent with the OEIS data, which goes further).
* Along the chains n = q·2^e the number of witnesses (states that are not (M+1)-pourable, up to order) is

  | q | number of witnesses of n = q·2^e for e = 0, 1, 2, … (first residual e marked *) | last n |
  |---|---|---|
  | 11 | 1, 1, 1, 4, 6*, 11, 16, 23, 46, 103, 203, 370, 777 | 45056 |
  | 21 | 6, 13*, 35, 88, 237, 593, 1390, 3102, 6768, 14530 | 10752 |
  | 23 | 8, 12, 16*, 28, 55, 106, 178, 301, 521, 985, 1888 | 23552 |
  | 41 | 14, 10, 11, 6*, 6, 12, 13, 20, 30, 66, 124, 211, 421, 717, 1181 | 671744 |
  | 43 | 21, 21, 25, 23*, 31, 63, 125, 193, 302, 535, 1052 | 44032 |
  | 45 | 50, 117, 290, 713*, 1758, 4370, 10374, 23916 | 5760 |
  | 47 | 35, 33, 45, 63*, 104, 210, 359, 680, 1252, 2346 | 24064 |
  | 49 | 45, 79, 165, 324*, 681, 1440, 2996, 6139 | 6272 |
  | 81 | 100, 168, 323, 666*, 1460, 3284, 7504, 16312 | 10368 |
  | 83 | 71, 67, 75, 60*, 69, 110, 183, 244, 375, 697 | 42496 |

  (`scripts/chain.cpp`, exact, stopped by a node limit; cross-checked against the exhaustive `resid.c` counts
  for q = 41, e ≤ 7; q = 41 is the thinnest family found; every residual n = 2^e·q has
  q ∈ (5·2^i, 6.25·2^i) for some i). After an initial dip the counts grow by a factor of about 1.7–2 per
  doubling.

**7.4 (computer, observations; no proof)**

* For n ∈ R_M the witnesses are not of one shape. For n ≡ 8 (mod 16), n ≤ 51200, a witness (2, P, n−2−P)
  with P odd and |P − 3n/10| ≤ 12 exists for 1274 of the 1278 residual sums (exceptions 168, 184, 2568,
  40968, which have other witnesses); it is a lift of the half-sum state (1, ≈3m/5, ≈2m/5), m = n/2. No
  fixed rule for P works (the least odd P ≥ 3n/10 fails for 78 of the 1278).
* For 16 | n such witnesses are rare (107 of 639 for v_2(n) = 4), and for some n no witness contains a
  power of 2 at all: the six witnesses of n = 656 are (11,141,504), (31,117,508), (43,105,508),
  (59,206,391), (59,265,332), (103,221,332).
* For large e the witnesses of n = 41·2^e come in arithmetic progressions (a, P_0 + a·i, n − a − P_0 − a·i),
  i in an interval, with a odd (a = 31, 163, 265, … and their doubles; for a = 31 one has P ≡ 2n/3 (mod 31),
  P/n ∈ [0.193, 0.212] at e = 10). In the notation of Section 2 these are states T with x_0 = a instead of 1;
  the proof of Proposition 6 covers only the first ≈ log_2(U/a) steps of their trees, after which the small
  vessel overtakes the others and safety depends on congruences modulo a. Which pairs (a, residue) survive
  depends on n in a way I could not describe.

A proof of Lemma X needs a witness family whose structure depends on the 2-adic valuation of n and that
is not of the "power-of-two small vessel" type.

---

## 8. Computer checks (none is used in a proof)

All in `scripts/`, outputs in `data/`.

| script | what it checks | range | result |
|---|---|---|---|
| `check_lemmas.py` | Theorem 1 (sums 5,10,20,40,80 by brute force); Lemma 3, Lemma 4, Lemma 5, Proposition 6, Theorem 2 and both word types of Section 4, along **all** words of length ≤ M, exact rationals | all n ≤ 700; every 7th n ≤ 2600; samples up to 20480 | all assertions pass (`data/check_lemmas.log`) |
| `verify_w.c` | Theorem 4 as an "if and only if": exhaustive search from w(n) for an equal pair within M steps versus the criterion n ∈ R_M | all 6 ≤ n ≤ 50000; plus 45 windows (200 to 1500 consecutive n each, near 5U, 5.5U, 6U, 6.25U, 8U) for M = 14,…,22, up to n = 33554532 | 0 disagreements; 2406 residual n ≤ 50000 and 2940 in the windows, all unsafe (`data/verify_w_3001_50000.txt`, `data/verify_w_large_samples.txt`) |
| `dist.c` | exact d for all states, D(n) ≥ N+1 for 5·2^(N−1) < n | all 6 ≤ n ≤ 4005 | no violation (`data/summary.txt`) |
| `resid.c` | for n ∈ R_M: number of states that are not (M+1)-pourable, exhaustive | all 1276 residual n ≤ 25600 (M ≤ 12) | every one has a witness; minimum 6 (`data/resid_*.txt`, `data/resid_big/`) |
| `chain.cpp` | exact witness sets along n = q·2^e (Lemma 8) | q = 11, 21, 23, 41, 43, 45, 47, 49, 81, 83; up to n = 671744 for q = 41 | witnesses exist at every level reached (`data/chain/`) |
| `x2.c` | witnesses (2, P, ·), P odd near 3n/10 or n/5, for residual multiples of 8 | n ≤ 51200 | Section 7.4 (`data/x2_all.txt`) |

External, not re-verified here: the OEIS A256001 comment states the conjecture was checked for all sums
up to 880 000.
