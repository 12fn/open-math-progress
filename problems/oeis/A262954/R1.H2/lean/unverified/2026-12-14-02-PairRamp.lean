import LadderConv

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}

def curve (u : ℝ) := (max u 0)^2/4

theorem curve_opposite (u : ℝ) : curve u+curve (-u)=u^2/4 := by
  unfold curve
  rcases le_total u 0 with h|h
  · rw [max_eq_right h,max_eq_left (by linarith)];ring
  rw [max_eq_left h,max_eq_right (by linarith)];ring

theorem curve_dist (ht : 0≤t) (hu : u≤t) (hv : v≤t) :
    |curve u-curve v| ≤ t*|u-v|/2 := by
  have hh : |max u 0-max v 0|≤|u-v| := by
    have he := abs_le.mp (le_refl |u-v|)
    rw [abs_le]
    rcases le_total u 0 with h|h <;> rcases le_total v 0 with h'|h' <;>
      simp only [max_eq_left,max_eq_right,h,h'] <;>
      constructor <;> linarith [abs_nonneg (u-v)]
  have hs : |max u 0+max v 0| ≤ 2*t := by
    rw [abs_of_nonneg (add_nonneg (le_max_right ..) (le_max_right ..)),two_mul]
    exact add_le_add (max_le hu ht) (max_le hv ht)
  rw [curve,curve,← sub_div,sq_sub_sq,mul_comm (max u 0 + max v 0),abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  linarith only [mul_le_mul hh hs (abs_nonneg _) (abs_nonneg _)]

def loss (Z R : ℕ) := (log Z + log R)*|log R - log Z|

theorem ramp_pair (hx : 0<X) (hy : 0<Y) (hd : 0<d) (hq : 0<q)
    (hz : X*Y=Z) (hr : d*q=R) :
    |ramp X d+ramp Y q-(log X-log d)^2/4| ≤ loss Z R/2 := by
  subst Z R
  have h₁ : 0≤log X := log_nonneg (by exact_mod_cast hx)
  have h₂ : 0≤log Y := log_nonneg (by exact_mod_cast hy)
  have h₃ : 0≤log d := log_nonneg (by exact_mod_cast hd)
  have h₄ : 0≤log q := log_nonneg (by exact_mod_cast hq)
  rw [loss,Nat.cast_mul,Nat.cast_mul,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),← curve_opposite]
  change |curve _+curve (log Y - log q)-(curve _+curve _)|≤_
  rw [add_sub_add_left_eq_sub,abs_sub_comm,show log d + log q - (log X+log Y) =
    -(log X - log d)-(log Y-log q) by ring]
  apply curve_dist <;> linarith

end
end A262954.LogMean

