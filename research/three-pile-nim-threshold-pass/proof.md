# Three-pile Nim with a pass allowed while the total is at least m = 4k

Proof of Conjecture 1 of R. Miyadera, H. Manabe, "Restricted Nim with a Pass", Integers 23 (2023) #G3
(Section 4, Definition 4.1 and Conjecture 1; the conjecture is in the journal version, not in arXiv:2205.11851v1).

Status: the theorem below is kernel-checked in Lean 4 (`PassNim.lean`, theorem `PassNim.conjecture1`).
The remarks in Section 4 are argued on paper and checked by computer search outside Lean only.

## 1. The game and the statement

Positions are (x, y, z, p) with x, y, z ≥ 0 the pile sizes and p ∈ {0, 1}; p = 1 means the pass is still
available. Fix m. A move is one of:

- Nim move: replace one pile by a strictly smaller non-negative number; p is unchanged.
- Pass: allowed only if p = 1 and x + y + z ≥ m; the result is (x, y, z, 0).

Normal play: the player who cannot move loses ("the player who removes the last stone is the winner").
For m ≥ 1 no pass is possible from (0, 0, 0, 1), so both (0, 0, 0, p) are terminal.
Every move lowers x + y + z + p, so the game terminates, and the P-positions are the unique set S with
(A) no move from S to S, and (B) every position outside S has a move into S.

Write ⊕ for the nim-sum, n(x, y, z) = x ⊕ y ⊕ z, and T = x + y + z.

**Theorem (Conjecture 1).** Let m = 4k. The set of P-positions is

    S = {(x,y,z,0) : n = 0} ∪ {(x,y,z,1) : T < m, n = 0} ∪ {(x,y,z,1) : T ≥ m, n = 1}.

(The paper takes k ≥ 1. The statement and proof also hold for k = 0, where the pass is always allowed.)

Equivalently: (x, y, z, p) ∈ S iff n = τ, where the *target* τ is 1 if p = 1 and T ≥ m, and 0 otherwise.
Call a position *live* if p = 1 and T ≥ m. A Nim move never turns a non-live position into a live one.

## 2. Three facts about nim-sums

- (F1) Parity: n ≡ T (mod 2).
- (F2) Halving: ⌊n/2⌋ = ⌊x/2⌋ ⊕ ⌊y/2⌋ ⊕ ⌊z/2⌋. With (F1): if n = 0 then T is even and ⌊x/2⌋ + ⌊y/2⌋ + ⌊z/2⌋ is even.
- (F3) Bouton: if a ⊕ b ⊕ c ≠ 0 then b ⊕ c < a or c ⊕ a < b or a ⊕ b < c.

Also w ⊕ 1 = w + 1 for even w and w − 1 for odd w, so ⌊(w ⊕ 1)/2⌋ = ⌊w/2⌋.
Changing one pile changes the nim-sum (cancellation).

## 3. Proof

**(A) No move from S to S.**

*Pass.* From a live position with n = 1 the pass gives (x, y, z, 0) with n = 1 ≠ 0. Not in S.

*Nim move*, say x → x' < x, from a position in S. The nim-sum changes. If the old and new positions have
the same target, the new one is not in S. A non-live position cannot become live. The remaining case: the
old position is live with n = 1 and the new one has T' < m and, if it were in S, n' = 0. Then
⌊x/2⌋ ⊕ ⌊y/2⌋ ⊕ ⌊z/2⌋ = 0 = ⌊x'/2⌋ ⊕ ⌊y/2⌋ ⊕ ⌊z/2⌋ by (F2), so ⌊x/2⌋ = ⌊x'/2⌋ and x' = x − 1,
T' = T − 1. From T' < m ≤ T we get T = m. But n = 1 makes T odd by (F1), and m is even. Contradiction.
(Only "m even" is used here.)

**(B) From outside S there is a move into S.**

*Non-live position, n ≠ 0.* By (F3) some pile, say x, has y ⊕ z < x. Move x → y ⊕ z. The new nim-sum is 0
and the new position is still non-live. It is in S.

*Live position, n = 0.* Pass. The result (x, y, z, 0) has n = 0 and is in S.

*Live position, n ≥ 2.* Then ⌊n/2⌋ ≠ 0, so by (F2) and (F3) applied to the halves, some pile, say x, has
⌊y/2⌋ ⊕ ⌊z/2⌋ < ⌊x/2⌋. Put w = y ⊕ z. Then ⌊w/2⌋ = ⌊(w ⊕ 1)/2⌋ < ⌊x/2⌋, so both w and w ⊕ 1 are < x.

- If (w ⊕ 1) + y + z ≥ m: move x → w ⊕ 1. The result is live with nim-sum 1. In S.
- Otherwise (w ⊕ 1) + y + z ≤ m − 1. Move x → w. The result has nim-sum 0 and total T₀ = w + y + z ≤ m,
  because w and w ⊕ 1 differ by one. If T₀ < m the result is non-live with nim-sum 0, in S. We show T₀ = m
  is impossible. If T₀ = m then w = (w ⊕ 1) + 1, so w is odd. The position (w, y, z) has nim-sum 0, so by
  (F2) the sum h = ⌊w/2⌋ + ⌊y/2⌋ + ⌊z/2⌋ is even, and by (F1) the number of odd piles is even. Since w is
  odd, exactly two piles are odd, and T₀ = 2h + 2 ≡ 2 (mod 4). But T₀ = m = 4k. Contradiction.
  (This is the only place where "three piles" and "4 | m" are used.)

So S satisfies (A) and (B), and S is the set of P-positions. ∎

## 4. Remarks on other pile counts and other m (not in Lean)

The proof works for n piles and threshold m, with S defined by the same rule, whenever

- (i) m is not the total of a nim-sum-1 position that has a move to a nim-sum-0 position. Equivalently:
  no nim-sum-0 position with total m − 1 has an even pile; and
- (ii) no nim-sum-0 position with total m has an odd pile.

Condition (i) is also necessary for the formula: if q has nim-sum 0, total m − 1, and an even pile, the
formula calls both q (pass available) and the position with that pile raised by one P-positions, and one
moves to the other.

- **One or two piles** (a zero pile in the theorem): the theorem covers m = 4k. For two piles the nim-sum-0
  positions are (a, a). Condition (i) fails iff m ≡ 1 (mod 4), (ii) fails iff m ≡ 2 (mod 4). So for two
  piles the same formula holds for m ≡ 0 and m ≡ 3 (mod 4). Argued here; computer check: all positions
  with piles ≤ 60, m ≤ 41, zero mismatches exactly for m ≡ 0, 3 (mod 4) (`check_n2.out`).
- **Three piles.** For odd m the position ((m−1)/2, (m−1)/2, 0) violates (i), so the formula is false for
  every odd m. For m ≡ 2 (mod 4) condition (ii) fails and the computer search finds mismatches
  (`check_n3.out`, piles ≤ 30, m ≤ 41: zero mismatches exactly for 4 | m; an earlier survey run with piles ≤ 40,
  m ≤ 40 agrees). For m ≡ 3 (mod 4) there are only 1 to 5 mismatches in that range; we did not settle that case. The README names a later study that does.
- **Four or more piles.** For odd m, ((m−1)/2, (m−1)/2, 0, 0, …) violates (i), so the formula is false.
  For even m ≥ 2, (1, 1, a, a, 0, …) with 2a + 2 = m violates (ii), so the proof does not apply, and the
  computer search finds mismatches for every 1 ≤ m ≤ 25 with four piles ≤ 14 and every 1 ≤ m ≤ 17 with
  five piles ≤ 8 (`check_n4.out`, `check_n5.out`). Example: four piles, m = 4, (1, 1, 1, 2) with the pass
  available is a P-position with nim-sum 3. So the result is specific to at most three piles.

## 5. Sources

- Statement: Miyadera, Manabe, Integers 23 (2023) #G3, Definition 4.1 and Conjecture 1 (p. 15).
- (F3) is Bouton's argument for Nim; in Mathlib it is `Nat.xor_trichotomy`.
- The proof follows a half-page sketch in earlier survey notes (not published), which was checked line by
  line and found correct. Changes: the choice of the pile in the n ≥ 2 case is made through the halves
  (this gives both a ⊕ s < a and a ⊕ s ⊕ 1 < a at once), and the case split on targets in (A) is explicit.
