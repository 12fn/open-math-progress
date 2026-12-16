import Power
namespace FourSquareRefinement.Sieve

lemma uniform {n m : ℕ} (hn : 1<n) (h₈ : n.Prime → n%8=7) (hm : m ≤ n.minFac)
    (hleast : ∀ k, 0 < k → Good (n*k) → m ≤ k) {s : ℕ} (hp : 2^(300*s) ≤ n) :
    m*2^s ≤ 4*n := by
  by_cases hs : 2 ≤ s
  · by_cases h : n.Prime
    · have : Fact n.Prime := ⟨h⟩
      obtain ⟨k,hk,hk',he⟩ := powerSaving (h₈ h) hs hp
      exact (Nat.mul_le_mul_right _ (hleast k hk (ofZeroCross he))).trans hk'
    have hm' := Nat.minFac_sq_le_self (by omega) h
    have hp' : (2^s)^2 ≤ n := by
      rw [← pow_mul]
      exact ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mpr (by omega)).trans hp
    rcases le_total m (2^s) with h|h <;> nlinarith
  · have hmn := hm.trans (Nat.minFac_le (by omega))
    have ht : 2^s ≤ 2^2 := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mpr (by omega)
    exact le_trans (Nat.mul_le_mul hmn ht) (by rw [mul_comm]; omega)

end FourSquareRefinement.Sieve
