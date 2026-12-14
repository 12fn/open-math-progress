import StrongPower
namespace FourSquareRefinement.Sieve

theorem strongExponent {n m : ℕ} (hn : 1<n) (h₈ : n.Prime → n%8=7) (hm : m ≤ n.minFac)
    (hleast : ∀ k, 0 < k → Good (n*k) → m ≤ k) : m^21 < (2^17)^21*n^20 := by
  let s := Nat.log 2 n / 21
  have h₁ : 2^(21*s) ≤ n :=
    ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mpr
      (show 21*s ≤ Nat.log 2 n by unfold s; omega)).trans (Nat.pow_log_le_self _ (by omega))
  have h₂ : n < (2^s * 2)^21 := by
    rw [← pow_succ,← pow_mul]
    exact (Nat.lt_pow_succ_log_self (by decide : 1<2) n).trans_le
      ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mpr (by unfold s; omega))
  have h₃ : m*(2^s*2) ≤ 2^17*n := by
    rcases le_or_gt 14 s with h|h
    · have ht := strongUniform (s:=s-14) hn h₈ hm hleast
        (by rwa [Nat.sub_add_cancel h])
      rw [show (2:ℕ)^s=2^(s-14)*2^14 by rw [← pow_add,Nat.sub_add_cancel h]]
      linarith
    have ht : 2^s ≤ 2^14 := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) h.le
    have hh := Nat.mul_le_mul (hm.trans (Nat.minFac_le (by omega))) ht
    linarith
  have h₄ := Nat.pow_le_pow_left h₃ 21
  have h₅ := (mul_pow m (2^s*2) 21).symm.le.trans (h₄.trans (mul_pow (2^17) n 21).le)
  by_cases h : m=0
  · rw [h,zero_pow (by decide : 21≠0)]
    positivity
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le n)
  calc
    _ < _ := Nat.mul_lt_mul_of_pos_left h₂ (by positivity : 0 < m^21)
    _ ≤ (2^17)^21*n^21 := h₅
    _ = _ := by rw [mul_assoc,← pow_succ]

end FourSquareRefinement.Sieve
#print axioms FourSquareRefinement.Sieve.strongExponent
