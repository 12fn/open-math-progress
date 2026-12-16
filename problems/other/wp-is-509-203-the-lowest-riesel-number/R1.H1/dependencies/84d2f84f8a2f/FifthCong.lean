import FifthBounds
namespace RieselBatch

def SignedCong (U a b : ℕ) : Prop := a+b ≡ 0 [MOD U] ∨ a ≡ b [MOD U]

theorem tiny_cong {U a b : ℕ} (h : SignedCong U a b) (ha : 0 < a)
    (hs : a+b < U) : a = b := by
  rcases h with h|h
  · have := Nat.le_of_dvd (show 0<a+b by omega) (Nat.modEq_zero_iff_dvd.mp h)
    omega
  · exact h.eq_of_lt_of_lt (by omega) (by omega)

theorem fifth_cong (T U K a b d : ℕ)
    (hc : K*U = a*b+d) (h : T*U*d = a^2+b ∨ a^2 = T*U*d+b)
    (hd : b^3 < d^2) :
    ∃ E, 0 < E ∧ U*E ≤ 2*d^2 ∧ SignedCong U (E^2) ((2*K+T*b^2)^2*b^3) := by
  let G := 2*K+T*b^2
  have he : U*(G*d) = U*(K^2*U)+d^2+b^3 ∨ U*(G*d)+b^3 = U*(K^2*U)+d^2 := by
    have h1 : U*(G*d) = 2*(K*U)*d+(T*U*d)*b^2 := by unfold G; ring
    rw [h1,show U*(K^2*U)=(K*U)^2 by ring,hc]
    rcases h with h|h
    · left; rw [h]; ring
    · right
      rw [add_assoc, show T*U*d*b^2+b^3=(T*U*d+b)*b^2 by ring, ← h]
      ring
  have hlt : K^2*U < G*d := Nat.lt_of_mul_lt_mul_left (a:=U) (by omega)
  obtain ⟨E,hE⟩ := Nat.exists_eq_add_of_le hlt.le
  rw [hE, mul_add U (K^2*U)] at he
  refine ⟨E, by omega, by omega, ?_⟩
  have hz : K^2*U ≡ 0 [MOD U] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  have hG : E^2 ≡ G^2*d^2 [MOD U] := by
    rw [← mul_pow, hE]
    simpa using (hz.symm.add_right E).pow 2
  have h0 : U*E ≡ 0 [MOD U] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  rcases he with he|he
  · rw [show U*E = d^2+b^3 by omega] at h0
    left
    have hp := h0.mul_left (G^2)
    rw [mul_add, mul_zero] at hp
    exact (hG.add_right _).trans hp
  · right
    have eq : d^2 ≡ b^3 [MOD U] := by
      rw [show d^2=U*E+b^3 by omega]
      simpa using h0.add_right (b^3)
    exact hG.trans (eq.mul_left _)

end RieselBatch
#print axioms RieselBatch.fifth_cong
