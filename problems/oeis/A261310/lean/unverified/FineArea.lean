import FineClip
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Fine

theorem enough_middle {x y k t : ℕ} (hx : 23 ≤ x) (hy : 42 ≤ y) (hk : t*(t+65) ≤ 966*k) :
    t*(x+y+t) ≤ k*x*y := by
  have hn : 966*(x+y+t) ≤ (t+65)*x*y := by
    have h2 : 966*(23+y+t) ≤ (t+65)*23*y := by
      nlinarith only [hy, Nat.mul_le_mul_left t hy]
    have ha : 966 ≤ (t+65)*y := by nlinarith
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hx
    linarith only [h2, Nat.mul_le_mul_left u ha]
  nlinarith only [Nat.mul_le_mul_left t hn, Nat.mul_le_mul_right (x*y) hk]

set_option maxHeartbeats 800000 in
theorem area_split {M x y k l r s t : ℕ} (hx : 23 ≤ x) (hy : 42 ≤ y)
    (hk : t*(t+65) ≤ 966*k)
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

theorem area_top {M k l s t : ℕ} (hk : t*(t+42) ≤ 966*k)
    (hl : M ≤ (23+(42+t))^2+5*l*23*(42+t))
    (hs : k*(M+(42+t)^2) ≤ 5*s*(42+t)^2) : M ≤ 4830*(l+s+1) := by
  let z := 42+t
  have he : z*z ≤ 42*z+966*k := by unfold z; nlinarith
  have hf : (23+z)^2 ≤ 23*z*(5+k) := by
    have hn : k*966 ≤ k*23*z := Nat.mul_le_mul_left k (show 966 ≤ 23*z by unfold z; omega) |>.trans_eq (by ring)
    unfold z at *
    nlinarith
  have hg := Nat.mul_le_mul_left M he
  have hh := Nat.mul_le_mul_left z hl
  have hi := Nat.mul_le_mul_left z hf
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (show 0 < z by unfold z; omega) 2)
  unfold z at *
  linarith only [hg,hh,hi,hs]

end ZeroSpacing.Fine

