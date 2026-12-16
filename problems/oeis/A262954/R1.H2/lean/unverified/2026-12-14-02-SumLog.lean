import OddHarm

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

def logAvg (f : AF) (u : ℝ) :=
  ∑ k∈Icc 1 ⌊u⌋₊, f k/k * (log u - log k)

def defect (u : ℝ) := logAvg oddId u - (log u)^2/4 - cOdd*log u

theorem floor_cover (hu : 0≤u) : cover ⌊u⌋₊ u :=
  ⟨Nat.floor_le hu,(Nat.lt_floor_add_one u).le⟩

theorem logAvg_cover (h : cover n u) (f : AF) :
    logAvg f u = ∑ k∈Icc 1 n, f k/k * (log u - log k) := by
  unfold logAvg
  rcases lt_or_eq_of_le h.2 with he|he
  · rw [Nat.floor_eq_iff (by linarith [h.1] : 0≤u) |>.mpr ⟨h.1,he⟩]
  have hu : u=↑(n+1:ℕ) := by push_cast; exact he
  rw [hu,Nat.floor_natCast,sum_Icc_succ_top (by omega),sub_self,mul_zero,add_zero]

theorem logAvg_diff (h : cover n u) (h' : cover n v) (f : AF) :
    logAvg f v-logAvg f u = avg f n*(log v-log u) := by
  rw [logAvg_cover h,logAvg_cover h',avg,sum_mul,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem logAvg_one (f : AF) : logAvg f 1=0 := by simp [logAvg]
theorem defect_one : defect 1=0 := by simp [defect,logAvg_one]

theorem log_ratio (hu : 0<u) (hv : u≤v) (hw : v≤2*u) :
    (1/u)*(log v-log u) ≤ 2*(1/u-1/v) := by
  have hv' := hu.trans_le hv
  have he := log_le_sub_one_of_pos (show 0<v/u by positivity)
  rw [log_div hv'.ne' hu.ne'] at he
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0≤1/u)).trans
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hw)]

end
end A262954.LogMean

