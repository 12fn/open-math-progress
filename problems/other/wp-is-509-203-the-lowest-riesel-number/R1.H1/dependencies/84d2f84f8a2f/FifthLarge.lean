import FifthSmall
namespace RieselBatch

theorem fifth_large (X K b E : ℕ) (hx : 1024 ≤ X) (hk0 : 0 < K) (hk : K ≤ X^2)
    (hb : 0 < b) (he : 0 < E) (hb' : b ≤ X^20)
    (hp : E*b^4 ≤ 8*X^77)
    (hc : SignedCong (X^237) (E^2) ((2*K+X^84*b^2)^2*b^3))
    (hs : X^9 < b) : False := by
  have hx0 : 0 < X := by omega
  have hE : E ≤ 8*X^41 := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (X^9)^4)
    rw [show 8*X^41*(X^9)^4 = 8*X^77 by ring]
    exact (Nat.mul_le_mul_left E (Nat.pow_le_pow_left hs.le _)).trans hp
  have hl : E^2+(2*K)^2*b^3 < X^84 := calc
    _ ≤ (8*X^41)^2+(2*X^2)^2*(X^20)^3 :=
      Nat.add_le_add (Nat.pow_le_pow_left hE _) (Nat.mul_le_mul
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hk) _) (Nat.pow_le_pow_left hb' _))
    _ = 64*X^82+4*X^64 := by ring
    _ ≤ 68*X^82 := by have := Nat.pow_le_pow_right hx0 (by decide : 64 ≤ 82); omega
    _ < _ := spare _ _ _ _ (by omega) (by decide)
  have hh := reduce_cong (X^84) (X^237) K b E (pow_dvd_pow _ (by decide)) hc he hl
    (by rw [← pow_mul]; exact pow_dvd_pow _ (by decide))
  apply (Nat.le_of_dvd (by positivity) hh).not_gt
  calc
    _ ≤ 16*(X^2)^2*X^84*(X^20)^5 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left hk _))) (Nat.pow_le_pow_left hb' _)
    _ = 16*X^188 := by ring
    _ < _ := spare _ _ _ _ (by omega) (by decide)

end RieselBatch
#print axioms RieselBatch.fifth_large
