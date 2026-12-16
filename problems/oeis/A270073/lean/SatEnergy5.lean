import ShortTwo5
namespace FourSquareRefinement.Shortest
open Point Collision
variable {p m k : ℕ} {u v w a b : Point} {M d i j r s : ℤ}

variable {H c : ℤ}

lemma low_energy (hm : 0<M) (hh : H<4*M)
    (hi : 0≤ i) (hj : 0≤j) (hi' : i<c) (hj' : j<c) (hs : i+j≤c) :
    energy M H i j<c^2*M := by
  have h₁ : energy M H i j=(i+j)^2*M-(4*M-H)*(i*j) := by unfold energy;ring
  rw [h₁]
  rcases hs.eq_or_lt with he|he
  · rw [he]
    exact sub_lt_self _ (mul_pos (by omega) (mul_pos (by omega) (by omega)))
  have ht := pow_lt_pow_left₀ he (by omega) (by decide : 2≠0)
  exact lt_of_le_of_lt (sub_le_self _ (mul_nonneg (by omega) (mul_nonneg hi hj)))
    (mul_lt_mul_of_pos_right ht hm)

lemma unscale_cone (hu : u.Q=0) (hv : v.Q=0) (hh : u.polar v=0)
    (hc : 0<c) (he : u.comb v i j=b.comb b c 0) : b.Q=0 := by
  have hq := cone_comb hu hv hh i j
  rw [he,cone_expand] at hq
  simp [hc.ne'] at hq
  exact hq

end FourSquareRefinement.Shortest
