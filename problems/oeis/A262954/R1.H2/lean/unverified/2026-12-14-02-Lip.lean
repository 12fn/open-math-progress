import Criterion
namespace A262954.Taper
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k : ℕ} {u v ε : ℝ}

def clip (u : ℝ) := min 1 (max (-1) u)
def wt (M U d : ℕ) := 1 + clip ((M/(d:ℝ)-d)/U)

theorem clip_neg (u : ℝ) : clip (-u) = -clip u := by
  unfold clip
  simp only [min_def,max_def] <;> split_ifs <;> linarith

theorem clip_le (u : ℝ) : -1 ≤ clip u ∧ clip u ≤ 1 :=
  ⟨le_min (by norm_num) (le_max_left ..),min_le_left ..⟩

theorem clip_lip (u v : ℝ) : |clip u - clip v| ≤ |u-v| := by
  simp only [clip,min_def,max_def,abs_le]
  have := le_abs_self (u-v)
  have := neg_le_abs (u-v)
  split_ifs <;> constructor <;> linarith

theorem wt_bounds (M U d : ℕ) : 0 ≤ wt M U d ∧ wt M U d ≤ 2 := by
  unfold wt
  have := clip_le (((M:ℝ)/d-d)/U)
  constructor <;> linarith

theorem wt_zero (ht : M < (T+1)^2) (hu : 0<U) (hd : T+U < d) :
    wt M U d = 0 := by
  have hp : 0<d := by omega
  have hv : M+U*d ≤ d*d := by
    have hh := Nat.mul_le_mul_left d (show T+1+U ≤ d by omega)
    have hj := Nat.mul_le_mul_right (T+1) (show T+1 ≤ d by omega)
    nlinarith only [hh,hj,ht]
  have he : ((M:ℝ)/d-d)/U ≤ -1 := by
    rw [div_le_iff₀ (by positivity),sub_le_iff_le_add,div_le_iff₀ (by positivity)]
    linarith only [show (M:ℝ)+U*d ≤ d*d by exact_mod_cast hv]
  rw [wt,clip,max_eq_left he,min_eq_right (by norm_num)]
  norm_num

theorem wt_two (ht : T^2 ≤ 2*R) (hu : 0<U) (hv : U≤T) (hd : 0<d) (hl : 4*d<T) :
    wt R U d = 2 := by
  have hh : (U+d)*d ≤ R := by
    nlinarith [Nat.mul_le_mul_right d hv]
  have he : 1 ≤ ((R:ℝ)/d-d)/U := by
    rw [le_div_iff₀ (by positivity),one_mul,le_sub_iff_add_le,le_div_iff₀ (by positivity)]
    exact_mod_cast hh
  rw [wt,clip,min_eq_left (he.trans (le_max_right ..))]
  norm_num

theorem wt_diff (ht : T^2 ≤ 2*R) (hm : R≤M)
    (hu : 0<U) (hv : U≤T) (hd : 0<d) :
    |wt M U d-wt R U d| ≤ 4*(↑(M-R:ℕ):ℝ)/(U*T) := by
  by_cases hl : 4*d<T
  · rw [wt_two ht hu hv hd hl,wt_two (by omega) hu hv hd hl,sub_self,abs_zero]
    positivity
  unfold wt
  rw [add_sub_add_left_eq_sub]
  apply (clip_lip ..).trans
  rw [← sub_div,sub_sub_sub_cancel_right,← sub_div,← Nat.cast_sub hm,abs_of_nonneg (by positivity),
    div_div,div_le_div_iff₀ (by positivity) (by have : 0<T := (hu.trans_le hv); positivity)]
  have h : (T:ℝ) ≤ 4*d := by exact_mod_cast (le_of_not_gt hl)
  nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (↑(M-R:ℕ):ℝ)*U by positivity)]

end
end A262954.Taper
