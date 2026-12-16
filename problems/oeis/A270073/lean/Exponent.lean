import PowerAll
namespace FourSquareRefinement.Sieve

theorem exponent {n m : ℕ} (hn : 1<n) (h₈ : n.Prime → n%8=7) (hm : m ≤ n.minFac)
    (hleast : ∀ k, 0 < k → Good (n*k) → m ≤ k) : m^300 < 8^300*n^299 := by
  let s := Nat.log 2 n / 300
  have h₁ : 2^(300*s) ≤ n :=
    ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mpr
      (show 300*s ≤ Nat.log 2 n by unfold s; omega)).trans (Nat.pow_log_le_self _ (by omega))
  have h₂ : n < (2^s * 2)^300 := by
    rw [← pow_succ,← pow_mul]
    exact (Nat.lt_pow_succ_log_self (by decide : 1<2) n).trans_le
      ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mpr (by unfold s; omega))
  have h₃ : m*(2^s*2) ≤ 8*n := by linarith [uniform hn h₈ hm hleast h₁]
  have h₄ := Nat.pow_le_pow_left h₃ 300
  have h₅ := (mul_pow m (2^s*2) 300).symm.le.trans (h₄.trans (mul_pow 8 n 300).le)
  by_cases h : m=0
  · rw [h,zero_pow (by decide : 300≠0)]
    positivity
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le n)
  calc
    _ < _ := Nat.mul_lt_mul_of_pos_left h₂ (by positivity : 0 < m^300)
    _ ≤ 8^300*n^300 := h₅
    _ = _ := by rw [mul_assoc,← pow_succ]

end FourSquareRefinement.Sieve
#print axioms FourSquareRefinement.Sieve.exponent
