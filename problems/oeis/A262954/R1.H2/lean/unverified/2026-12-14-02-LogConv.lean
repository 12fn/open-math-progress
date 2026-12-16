import LinearAvg

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

theorem log_convolve (hx : 0<X) (he : 0<e) (f g : AF) :
    logAvg (f*g) ((X:ℝ)/e) =
    ∑ d∈Icc 1 (X/e),f d/d * logAvg g (X/((e:ℝ)*d)) := by
  have ha := conv_sum f g (fun k => (log ((X:ℝ)/e)-log k)/k) (X/e)
  unfold logAvg
  rw [Nat.floor_div_eq_div]
  refine Eq.trans ?_ (ha.trans ?_)
  · exact sum_congr rfl fun _ _ => by ring
  apply sum_congr rfl
  intro d hd
  have hd₀ := (mem_Icc.mp hd).1
  rw [← Nat.cast_mul,Nat.floor_div_eq_div,← Nat.div_div_eq_div_mul,Nat.cast_mul,
    decompose_log hx he hd₀,mul_sum]
  apply sum_congr rfl
  intro k hk
  have hk₀ := (mem_Icc.mp hk).1
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
  ring

def rise (X e : ℕ) : ℝ := max (log X-log e) 0
def ramp (X e : ℕ) := (rise X e)^2/4
def curved (X e : ℕ) := ∑ d∈Icc 1 (X/e),base d/d*ramp X (e*d)

theorem rise_eq (he : 0<e) (hl : e≤X) : rise X e=log ((X:ℝ)/e) := by
  have hx := he.trans_le hl
  rw [rise,max_eq_left (sub_nonneg.mpr (log_le_log (by positivity) (Nat.cast_le.mpr hl))),
    log_div (by positivity) (by positivity)]

theorem rise_zero (hx : 0<X) (hl : X≤e) : rise X e=0 := by
  exact max_eq_right (sub_nonpos.mpr (log_le_log (by positivity) (Nat.cast_le.mpr hl)))

theorem curvature (he : 0<e) (hl : e≤X) :
    logAvg signOdd ((X:ℝ)/e) =
    curved X e + cOdd * logAvg base ((X:ℝ)/e) + remainder X e (X/e) := by
  have hx := he.trans_le hl
  rw [← base_odd,log_convolve hx he,curved,remainder,
    show logAvg base ((X:ℝ)/e) = ∑ d∈Icc 1 (X/e), base d/d*(log ((X:ℝ)/e)-log d) by
      rw [logAvg,Nat.floor_div_eq_div],mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  obtain ⟨hd₀,hd₁⟩ := mem_Icc.mp hd
  have h : e*d≤X := by rw [mul_comm];exact (Nat.le_div_iff_mul_le he).mp hd₁
  rw [defect,ramp,rise_eq (Nat.mul_pos he hd₀) h,Nat.cast_mul,decompose_log hx he hd₀]
  ring

end
end A262954.LogMean

