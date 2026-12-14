import Mathlib

lemma exp1 (n Z : ℕ) (hl : n < (770*(Z+1)^800)^4) : 8*n+1 < 9 * (770*(Z+1)^800)^4 := by omega

lemma exp2 (p Z : ℕ) (h2 : 9 ≤ p^2) (h7 : 770 ≤ p^7) (hz : Z < p) :
    9 * (770*(Z+1)^800)^4 ≤ p^2 * (p^7*p^800)^4 := by
  exact Nat.mul_le_mul h2 (Nat.pow_le_pow_left (Nat.mul_le_mul h7 (Nat.pow_le_pow_left hz 800)) 4)

lemma exp3 (p : ℕ) : p^2 * (p^7*p^800)^4 = p^3230 := by
  rw [← pow_add,← pow_mul,← pow_add]
