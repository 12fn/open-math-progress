import StrictPos5
namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}

lemma strict_close {x y M B : ℤ} (a c : ℤ) (hx : 0<x) (hy : 0≤y)
    (hm : M≠0) (hb : 0≤B) :
    ∃ t u : ℤ, M ∣ t-c ∧ M ∣ u-a ∧ y*t^2<x*u^2 ∧ B*|y*t^2-x*u^2|<t^2 := by
  have h := abs_pos.mpr hm
  rcases hy.eq_or_lt with rfl|hy
  · obtain ⟨u,hu,ha⟩ := large a _ 0 h
    obtain ⟨t,ht,hc⟩ := large c _ (B*(x*u^2)) h
    rw [abs_dvd] at ha hc
    refine ⟨t,u,hc,ha,?_,?_⟩
    · rw [zero_mul]; positivity
    rw [zero_mul,zero_sub,abs_neg,abs_of_pos (by positivity : 0<x*u^2)]
    have h₁ : 0<t := lt_of_le_of_lt (by positivity) ht
    nlinarith
  simpa only [abs_dvd] using strict_pos a c hx hy h hb

lemma res_strict (hq : v.Q=0) (hx : 0≤v.x*v.y) (hz : v.z≠0) : 0<res v := by
  unfold res
  unfold Q at hq
  apply mul_pos
  · nlinarith [sq_nonneg (v.z-v.w),sq_nonneg (v.z+v.w-2*v.t),
      sq_pos_of_ne_zero hz,sq_nonneg (v.z-2*v.t)]
  nlinarith [sq_nonneg (v.z-v.w),sq_nonneg (v.z+v.w+2*v.t),
    sq_pos_of_ne_zero hz,sq_nonneg (v.z+2*v.t)]

end FourSquareRefinement.Avoid
