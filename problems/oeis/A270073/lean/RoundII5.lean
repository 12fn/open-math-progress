import RoundI5
namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}

lemma close_pos {x y m B : ℤ} (a c : ℤ) (hx : 0<x) (hy : 0<y) (hm : 0 < m)
    (hb : 0≤B) :
    ∃ t u : ℤ, m ∣ t-c ∧ m ∣ u-a ∧ B*|y*t^2-x*u^2|<t^2 := by
  obtain ⟨t,ht,hd⟩ := large c m (x*m+B*(x*m*(2*y+1))) hm
  have hm' : m≤x*m := by nlinarith
  have htm : x*m≤t := by linarith [show 0≤B*(x*m*(2*y+1)) by positivity]
  have hp : 0<t := by omega
  obtain ⟨u,he,hu,h₁,h₂⟩ := round_sqrt a hx hy hm htm
  have hu' : u≤y*t := by
    have hu₂ : u^2≤y*t^2 := by nlinarith [mul_nonneg (show 0≤x-1 by omega) (sq_nonneg u)]
    have : u^2≤(y*t)^2 := by
      nlinarith [mul_nonneg (show 0≤y^2-y by nlinarith) (sq_nonneg t)]
    nlinarith [show 0<y*t by positivity]
  refine ⟨t,u,hd,he,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
  calc B*(y*t^2-x*u^2)
    _ ≤ B*(x*m*(2*u+m)) := mul_le_mul_of_nonneg_left (by linarith) hb
    _ ≤ B*(x*m*((2*y+1)*t)) := by gcongr;linarith
    _ = B*(x*m*(2*y+1))*t := by ring
    _ < t^2 := by rw [sq];gcongr;linarith [show 0<x*m by positivity]

lemma close {x y M B : ℤ} (a c : ℤ) (h : 0<x*y) (hm : M≠0)
    (hb : 0≤B) :
    ∃ t u : ℤ, M ∣ t-c ∧ M ∣ u-a ∧ B*|y*t^2-x*u^2|<t^2 := by
  rcases mul_pos_iff.mp h with ⟨hx,hy⟩|⟨hx,hy⟩
  · simpa only [abs_dvd] using close_pos a c hx hy (abs_pos.mpr hm) hb
  obtain ⟨t,u,ht,hu,he⟩ := close_pos a c (neg_pos.mpr hx) (neg_pos.mpr hy) (abs_pos.mpr hm) hb
  rw [show -y*t^2- -x*u^2= -(y*t^2-x*u^2) by ring,abs_neg] at he
  rw [abs_dvd] at ht hu
  exact ⟨t,u,ht,hu,he⟩

end FourSquareRefinement.Avoid
