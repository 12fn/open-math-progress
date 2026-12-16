import FarTest

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

theorem quadratic_deriv (u : ℝ) : HasDerivAt (fun t : ℝ => t^2/4) (u/2) u := by
  have hh := ((hasDerivAt_id' u).pow 2).div_const 4
  norm_num at hh
  rw [show 2*u/4=u/2 by ring] at hh
  exact hh

theorem curve_deriv (u : ℝ) : HasDerivAt curve (max u 0 / 2) u := by
  rcases lt_trichotomy u 0 with h|h|h
  · rw [max_eq_right h.le,zero_div]
    apply (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with t ht
    simp [curve,max_eq_right ht.le]
  · subst u
    rw [max_self,zero_div,← hasDerivWithinAt_univ,← (show Set.Iic (0:ℝ) ∪ Set.Ici 0 = Set.univ from Set.Iic_union_Ici)]
    apply HasDerivWithinAt.union
    · apply (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr_of_mem _ Set.self_mem_Iic
      exact fun x hx => by simp [curve,max_eq_right (show x≤0 from hx)]
    · have hh := quadratic_deriv 0
      rw [zero_div] at hh
      apply hh.hasDerivWithinAt.congr_of_mem _ Set.self_mem_Ici
      exact fun x hx => by simp [curve,max_eq_left (show 0≤x from hx)]
  rw [max_eq_left h.le]
  apply (quadratic_deriv u).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds h] with t ht
  simp [curve,max_eq_left ht.le]

theorem shifted_deriv (u v : ℝ) :
    HasDerivAt (fun t => curve (u-t)) (-(max (u-v) 0 / 2)) v := by
  have hh := (curve_deriv (u-v)).comp v ((hasDerivAt_id' v).const_sub u)
  rw [mul_neg,mul_one] at hh
  exact hh

end
end A262954.LogMean

