import FourthRoot
namespace RieselBatch

theorem digit_bounds (F U C k a b d : ℕ)
    (hU : 0 < U) (hC : C = k*U) (hα : 4*k*C < F) (hβ : 64*k*C^3 < F^2)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hab : C = a*b+d)
    (he : F*d = a^2+b ∨ a^2 = F*d+b) :
    2*d^2 < U ∧ 2*b^3 < U := by
  have hak := Nat.mul_le_mul_right b ha
  have hbk := Nat.mul_le_mul_left a hb
  have hc : 0 < C := by omega
  have hk : 0 < k := Nat.pos_of_ne_zero (by intro hz; rw [hz,zero_mul] at hC; omega)
  have h4 := Nat.mul_le_mul_right C hk
  have h : 4*C < F := by nlinarith only [h4,hα]
  have hb' : b ≤ C^2 := by nlinarith only [show b ≤ C by omega,hc]
  have ha' : a^2 ≤ C^2 := Nat.pow_le_pow_left (by omega) _
  have hd' : F*d ≤ 2*C^2 := by omega
  have hf : 0 < F := by omega
  have hh : F ≤ 2*a^2 := by
    have := Nat.mul_le_mul_left F hd
    omega
  have hb2 : F*b^2 ≤ 2*C^2 := calc
    _ ≤ (2*a^2)*b^2 := Nat.mul_le_mul_right _ hh
    _ = 2*(a*b)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a := F^2)
    calc
      _ = 2*(F*d)^2 := by ring
      _ ≤ 2*(2*C^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd' _)
      _ = 8*k*C^3*U := by rw [hC]; ring
      _ < _ := Nat.mul_lt_mul_of_pos_right (by nlinarith only [hβ]) hU
  · apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    apply Nat.lt_of_mul_lt_mul_left (a := F^3)
    calc
      _ = 4*(F*b^2)^3 := by ring
      _ ≤ 4*(2*C^2)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb2 _)
      _ = (8*k*C^3)*(4*k*C)*U^2 := by rw [hC]; ring
      _ < _ := by
        apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
        rw [pow_succ F 2]
        exact Nat.mul_lt_mul_of_lt_of_le (by nlinarith only [hβ]) hα.le (by positivity)

end RieselBatch
#print axioms RieselBatch.digit_bounds
