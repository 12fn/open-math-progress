import FourthChain
namespace RieselBatch

theorem spare (X c i j : ℕ) (hc : c < X) (hij : i < j) : c*X^i < X^j := by
  have h : 0 < X := by omega
  calc
    _ < X*X^i := Nat.mul_lt_mul_of_pos_right hc (by positivity)
    _ = X^(i+1) := (pow_succ' _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right h hij

theorem fifth_bounds (X K a b d : ℕ) (hx : 1024 ≤ X) (hk : K ≤ X^2)
    (ha : 0 < a) (hd : 0 < d)
    (hc : K*X^237 = a*b+d)
    (hs : X^321*d = a^2+b ∨ a^2 = X^321*d+b) :
    d*b^2 ≤ 2*X^157 ∧ 2*b^3 < X^237 := by
  have hx0 : 0 < X := by omega
  have h : a*b+d ≤ X^239 := by
    rw [← hc, show X^239=X^2*X^237 by ring]
    exact Nat.mul_le_mul_right _ hk
  have : b ≤ X^239 := by have := Nat.mul_le_mul_right b ha; omega
  have hh : X^321*d ≤ 2*a^2 := by
    have := spare X 2 239 321 (by omega) (by decide)
    have := Nat.mul_le_mul_left (X^321) hd
    omega
  have hdb : d*b^2 ≤ 2*X^157 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < X^321)
    calc
      _ = X^321*d*b^2 := by ring
      _ ≤ 2*a^2*b^2 := Nat.mul_le_mul_right _ hh
      _ = 2*(a*b)^2 := by ring
      _ ≤ 2*(X^239)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by ring
  refine ⟨hdb, (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp ?_⟩
  have hb : b^2 ≤ 2*X^157 := by
    have := Nat.mul_le_mul_right (b^2) hd
    omega
  calc
    _ = 4*(b^2)^3 := by ring
    _ ≤ 4*(2*X^157)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
    _ = 32*X^471 := by ring
    _ < X^474 := spare _ _ _ _ (by omega) (by decide)
    _ = _ := by ring

theorem fifth_product (X b d E : ℕ) (hx : 1024 ≤ X) (hd : X^237 ≤ 2*d^2)
    (h : d*b^2 ≤ 2*X^157) (he : X^237*E ≤ 2*d^2) :
    b ≤ X^20 ∧ E*b^4 ≤ 8*X^77 := by
  have hxp : 0 < X := by omega
  have aux (z : ℕ) (hz : X^237*z ≤ 2*d^2) : z*b^4 ≤ 8*X^77 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < X^237)
    calc
      _ = X^237*z*b^4 := by ring
      _ ≤ 2*d^2*b^4 := Nat.mul_le_mul_right _ hz
      _ = 2*(d*b^2)^2 := by ring
      _ ≤ 2*(2*X^157)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
      _ = _ := by ring
  refine ⟨(Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp ?_, aux E he⟩
  rw [← pow_mul]
  simpa only [one_mul] using (aux 1 (by simpa)).trans
    (spare X 8 77 (20*4) (by omega) (by decide)).le

end RieselBatch
#print axioms RieselBatch.fifth_bounds
#print axioms RieselBatch.fifth_product
