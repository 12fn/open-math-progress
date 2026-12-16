import FourthBase
namespace RieselBatch

theorem cube_square (a b d j : ℕ) (ha : 0 < a) (hb : 0 < b)
    (he : a^2 = 2^(j+2)*d+b) (he' : d^2 = b^3)
    (hs : 4*a < 2^(j+2)) : False := by
  have hd : b^2 ∣ d^2 := he' ▸ pow_dvd_pow b (by decide : 2 ≤ 3)
  obtain ⟨t, rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hd
  rw [mul_pow, pow_succ b 2] at he'
  have ht := Nat.mul_left_cancel (by positivity) he'
  have htp : 0 < t := Nat.pos_of_ne_zero (by intro hz; rw [hz] at ht; simp at ht; omega)
  rw [← ht] at he
  have hau : a^2 = t^2*(2^(j+2)*t+1) := by rw [he]; ring
  obtain ⟨u, rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (show t^2 ∣ a^2 from ⟨_, hau⟩)
  rw [mul_pow] at hau
  have := Nat.mul_le_mul_right u htp
  exact root_one j t u htp (Nat.mul_left_cancel (by positivity) hau) (by omega)

theorem small_mod (F U k a b d : ℕ) (hU : U ∣ F)
    (hC : k*U = a*b+d) (hb : 0 < b)
    (he : F*d = a^2+b ∨ a^2 = F*d+b)
    (hd2 : 2*d^2 < U) (hb3 : 2*b^3 < U) :
    a^2 = F*d+b ∧ d^2 = b^3 := by
  have e : (a*b)^2 ≡ d^2 [MOD U] := by
    have hz : k*U ≡ 0 [MOD U] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
    have hh := (hz.pow 2).add (Nat.ModEq.refl (n := U) (d^2))
    rw [show (k*U)^2+d^2 = (a*b)^2+k*U*(2*d) by rw [hC]; ring,
        show (0:ℕ)^2+d^2 = d^2+0*(2*d) by ring] at hh
    exact Nat.ModEq.add_right_cancel (hz.mul_right _) hh
  rw [mul_pow] at e
  have hz : F*d*b^2 ≡ 0 [MOD U] := Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hU _) _)
  rcases he with hp|hn
  · rw [hp, add_mul, ← pow_succ' b 2] at hz
    have hdv := Nat.modEq_zero_iff_dvd.mp ((e.symm.add_right _).trans hz)
    have hp3 : 0 < b^3 := by positivity
    have := Nat.le_of_dvd (by omega : 0 < d^2+b^3) hdv
    omega
  · refine ⟨hn, ?_⟩
    rw [hn, add_mul, ← pow_succ' b 2] at e
    have hh := (hz.symm.add_right (b^3)).trans e
    rw [zero_add] at hh
    exact hh.symm.eq_of_lt_of_lt (by omega) (by omega)

end RieselBatch
#print axioms RieselBatch.cube_square
#print axioms RieselBatch.small_mod
