import PrefixInner
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

set_option maxHeartbeats 800000 in
theorem top_flexible {M k l r d t : ℕ} (hd : 42 ≤ d) (hk : t*(t+42) ≤ 966*k)
    (hl : M ≤ (23+(d+t))^2+5*l*23*(d+t))
    (hs : k*(M+(d+t)^2) ≤ 5*r*(d+t)^2) :
    M ≤ (23+d)^2 + 115*d*(l+r) := by
  let z := d+t
  have hp : 0 < z := by unfold z;omega
  have ht : t*z ≤ 23*d*k := by
    unfold z
    linarith only [Nat.mul_le_mul_left d hk, Nat.mul_le_mul_left (t*t) hd]
  have h1 := Nat.mul_le_mul_right (d*z) hl
  have h2 := Nat.mul_le_mul_left (23*d) hs
  have h3 := Nat.mul_le_mul_right (M+z^2) ht
  have h4 := Nat.zero_le (z*t*(529+z*t))
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp 2)
  unfold z at *
  linarith only [h1,h2,h3,h4]

end ZeroSpacing
