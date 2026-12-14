import Slots
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem enough_middle {x y k t : ℕ} (hx : 2 ≤ x) (hy : 3 ≤ y) (hk : t*(t+3) ≤ 4*k) :
    t*(x+y+t) ≤ k*x*y := by
  by_cases ht : t = 0
  · simp [ht]
  have hn : 4*(x+y+t) ≤ (t+3)*x*y := by
    have h1 : 4*(2+3+t) ≤ (t+3)*2*3 := by omega
    have h2 : 4*(2+y+t) ≤ (t+3)*2*y := by
      nlinarith only [h1, Nat.mul_le_mul_left t hy]
    nlinarith only [h2, Nat.mul_le_mul hy (show 4 ≤ t+3 by omega),
      Nat.mul_le_mul_right ((t+3)*y) hx,
      Nat.mul_le_mul (show 2 ≤ x by omega) (show 4 ≤ (t+3)*y by nlinarith)]
  nlinarith only [Nat.mul_le_mul_left t hn, Nat.mul_le_mul_right (x*y) hk]

set_option maxHeartbeats 800000 in
theorem area_split {M x y k l r s t : ℕ} (hx : 2 ≤ x) (hy : 3 ≤ y)
    (hk : t*(t+3) ≤ 4*k)
    (hl : M ≤ (x+(x+y+t))^2+5*l*x*(x+y+t))
    (hr : M ≤ ((x+y+t)+y)^2+5*r*(x+y+t)*y)
    (hs : k*(M+(x+y+t)^2) ≤ 5*s*(x+y+t)^2) :
    M ≤ (x+y)^2 + 5*(l+r+s+1)*x*y := by
  let z := x+y+t
  have hp : 0 < z := by unfold z; omega
  have h1 := Nat.mul_le_mul_right (y*z) hl
  have h2 := Nat.mul_le_mul_right (x*z) hr
  have h3 := Nat.mul_le_mul_right (x*y) hs
  have h4 := Nat.mul_le_mul_right (M+z^2) (enough_middle hx hy hk)
  have h5 := Nat.zero_le (t*z*(x*y+z*t))
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp 2)
  unfold z at *
  linarith only [h1,h2,h3,h4,h5]

theorem area_top {M k l s t : ℕ} (hk : t*(t+3) ≤ 4*k)
    (hl : M ≤ (2+(4+t))^2+5*l*2*(4+t))
    (hs : k*(M+(4+t)^2) ≤ 5*s*(4+t)^2) : M ≤ 40*(l+s+1) := by
  let z := 4+t
  have he : z*z ≤ 4*z+8*k := by unfold z; nlinarith
  have hf : (2+z)^2 ≤ 2*z*(5+k) := by
    have hn : k*8 ≤ k*2*z := Nat.mul_le_mul_left k (show 8 ≤ 2*z by unfold z; omega) |>.trans_eq (by ring)
    unfold z at *
    nlinarith
  have hg := Nat.mul_le_mul_left M he
  have hh := Nat.mul_le_mul_left z hl
  have hi := Nat.mul_le_mul_left z hf
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (show 0 < z by unfold z; omega) 2)
  unfold z at *
  linarith only [hg,hh,hi,hs]

end ZeroSpacing


