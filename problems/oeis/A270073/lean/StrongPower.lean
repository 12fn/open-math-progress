import SiftWeight
namespace FourSquareRefinement.Sieve
variable {p : ℕ} [Fact p.Prime]

theorem strongPower (h₈ : p%8=7) {s : ℕ} (hs : 2 ≤ s) (hp : 2^(21*(s+14)) ≤ p) :
    ∃ m : ℕ, 0 < m ∧ m*2^s ≤ 4*p ∧ ZeroCross (p*m) := by
  have h₄ : p%4=3 := by omega
  obtain ⟨q,hq,hl⟩ := tightPrime h₄ hp
  have h₂ := (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).mpr (.inr h₈)
  obtain ⟨a,b,he,hb⟩ := leastEdge h₂ hq
  have hpow : 4 ≤ 2^s := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) hs
  have hpos := hq.1.pos
  have hq' : q<p := by nlinarith
  obtain ⟨m,hm,hm',hz⟩ := edgeBound h₄ he (hb.trans_lt hq')
  exact ⟨m,hm,by nlinarith [Nat.mul_le_mul_right (2^s) (show m ≤ 2*q by omega)],hz⟩

end FourSquareRefinement.Sieve

namespace FourSquareRefinement.Sieve

lemma strongUniform {n m : ℕ} (hn : 1<n) (h₈ : n.Prime → n%8=7) (hm : m ≤ n.minFac)
    (hleast : ∀ k, 0 < k → Good (n*k) → m ≤ k) {s : ℕ} (hp : 2^(21*(s+14)) ≤ n) :
    m*2^s ≤ 4*n := by
  by_cases hs : 2 ≤ s
  · by_cases h : n.Prime
    · have : Fact n.Prime := ⟨h⟩
      obtain ⟨k,hk,hk',he⟩ := strongPower (h₈ h) hs hp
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
