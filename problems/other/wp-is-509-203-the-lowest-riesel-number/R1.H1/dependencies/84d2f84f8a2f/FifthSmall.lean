import FifthCong
namespace RieselBatch

theorem fifth_small (X K b E : ℕ) (hx : 1024 ≤ X) (hk : K ≤ X^2)
    (hb : 0 < b) (he : 0 < E)
    (hp : E*b^4 ≤ 8*X^77)
    (hc : SignedCong (X^237) (E^2) ((2*K+X^84*b^2)^2*b^3))
    (hs : b ≤ X^9) : False := by
  have hx0 : 0 < X := by omega
  have h2 := Nat.pow_le_pow_right hx0 (by decide : 2 ≤ 84)
  have hb2 : 0 < b^2 := by positivity
  have ht := Nat.mul_le_mul_left (X^84) hb2
  have hG : 2*K+X^84*b^2 ≤ 3*X^84*b^2 := by rw [mul_assoc]; omega
  have hE : E < X^84 := by
    have := Nat.mul_le_mul_left E (show 0 < b^4 by positivity)
    have := spare X 8 77 84 (by omega) (by decide)
    omega
  have hlt : E^2 < (2*K+X^84*b^2)^2*b^3 := by
    apply Nat.lt_of_lt_of_le (Nat.pow_lt_pow_left (show E<2*K+X^84*b^2 by omega)
      (by decide : 2 ≠ 0))
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hsum : 2*((2*K+X^84*b^2)^2*b^3) < X^237 := calc
    _ ≤ 2*((3*X^84*b^2)^2*b^3) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hG _))
    _ = 18*X^168*b^7 := by ring
    _ ≤ 18*X^168*(X^9)^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
    _ = 18*X^231 := by ring
    _ < _ := spare _ _ _ _ (by omega) (by decide)
  exact hlt.ne (tiny_cong hc (by positivity) (by omega))

theorem reduce_cong (T U K b E : ℕ) (ht : T ∣ U)
    (hc : SignedCong U (E^2) ((2*K+T*b^2)^2*b^3))
    (he : 0 < E) (h : E^2+(2*K)^2*b^3 < T)
    (hd : U ∣ T^3) : U ∣ 16*K^2*T*b^5 := by
  have hz : T*b^2 ≡ 0 [MOD T] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have hm : (2*K+T*b^2)^2*b^3 ≡ (2*K)^2*b^3 [MOD T] := by
    simpa using ((hz.add_left (2*K)).pow 2).mul_right (b^3)
  have h0 : 0 < E^2 := by positivity
  have h1 : E^2 ≡ (2*K+T*b^2)^2*b^3 [MOD U] := by
    rcases hc with hc|hc
    · have aux := (hm.symm.add_left (E^2)).trans (hc.of_dvd ht)
      have := Nat.le_of_dvd (show 0 < E^2+(2*K)^2*b^3 by omega)
        (Nat.modEq_zero_iff_dvd.mp aux)
      omega
    · exact hc
  have heq := ((h1.of_dvd ht).trans hm).eq_of_lt_of_lt (by omega) (by omega)
  rw [heq,show (2*K+T*b^2)^2*b^3 =
      (2*K)^2*b^3+T*(4*K+T*b^2)*b^5 by ring] at h1
  have ha : U ∣ T*(4*K+T*b^2)*b^5 := by
    simpa only [Nat.add_sub_cancel_left] using h1.dvd'
  have hb := dvd_mul_of_dvd_right ha (4*K)
  have hc' := dvd_mul_of_dvd_right ha (T*b^2)
  rw [show 4*K*(T*(4*K+T*b^2)*b^5) = 16*K^2*T*b^5 + 4*K*T^2*b^7 by ring] at hb
  rw [show T*b^2*(T*(4*K+T*b^2)*b^5) = 4*K*T^2*b^7+T^3*b^9 by ring] at hc'
  exact (Nat.dvd_add_iff_left ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hd _)).mpr hc')).mpr hb

end RieselBatch
#print axioms RieselBatch.fifth_small
#print axioms RieselBatch.reduce_cong
