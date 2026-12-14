import PureIII5
namespace FourSquareRefinement.Sector
open Spin Point
variable {n : ℕ} {v u : Point} {f g : Spin} {x y z w t m : ℤ}


lemma cost_scale (f : Spin) (d x y : ℤ) :
    cost f (d*x) (d*y)=d^2*cost f x y := by
  rw [form,form]
  ring

lemma cancel_cost {d M : ℤ} (hM : pivot f=d*M) (hm : pivot f≠0) :
    cost f (d*x) (d*y)=4*pivot f^2*n ↔ cost f x y=4*M^2*n := by
  have hd : d≠0 := left_ne_zero_of_mul (hM ▸ hm : d*M≠0)
  rw [cost_scale,hM,show 4*(d*M)^2*(n:ℤ)=d^2*(4*M^2*n) by ring,
    mul_right_inj' (pow_ne_zero 2 hd)]

lemma get_left {M : ℤ} (hf : M≠0) (ha : M ∣ A f*left f x y)
    (hb : M ∣ C f*left f x y)
    (hd : (2*M)^2 ∣ (2*left f x y)^2+right f x y^2)
    (h : allowed (A f) (C f) M.natAbs) : M ∣ left f x y := by
  have h' : allowed (A f) (C f) (2*M).natAbs := by
    intro q hq hd ha hb
    rw [Int.natAbs_mul] at hd
    rcases hq.dvd_mul.mp hd with hh|hh
    · have : q≤2 := Nat.le_of_dvd (by decide : (0:ℕ)<2) hh
      have := hq.two_le
      omega
    exact h q hq hh ha hb
  have h₂ : (2:ℤ)*M≠0 := by positivity
  have hc := component (Int.natAbs_pos.mpr h₂) h' (x:=2*left f x y) (y:=right f x y)
  simp only [Int.natCast_natAbs,abs_dvd,sq_abs] at hc
  rw [← mul_dvd_mul_iff_left (show (2:ℤ)≠0 by decide)]
  apply hc
  · rw [mul_left_comm]; exact mul_dvd_mul_left _ ha
  · rw [mul_left_comm]; exact mul_dvd_mul_left _ hb
  exact hd

lemma fits_smaller {d M : ℤ} (hM : pivot f=d*M) (hm : pivot f≠0)
    (hw : n*|pivot f|<f.c^2) (h : allowed (A f) (C f) M.natAbs)
    (he : cost f x y=4*M^2*n) : Fits n f (d*x) (d*y) := by
  have he' := (cancel_cost hM hm).mpr he
  refine fits_left hm (Avoid.sign_of_wide hw he') ?_ he'
  have hd : d≠0 := left_ne_zero_of_mul (hM ▸ hm : d*M≠0)
  have hf : M≠0 := right_ne_zero_of_mul (hM ▸ hm : d*M≠0)
  have hl : left f (d*x) (d*y)=d*left f x y := by unfold left;ring
  obtain ⟨ha,hb⟩ := divisibility he'
  rw [hM,hl,mul_left_comm,mul_dvd_mul_iff_left hd] at ha hb
  rw [hM,hl,mul_dvd_mul_iff_left hd]
  apply get_left hf ha hb _ h
  unfold cost at he
  rw [hM] at he
  exact ⟨(n:ℤ)-d^2*(x^2+y^2),by linear_combination he⟩

end FourSquareRefinement.Sector
