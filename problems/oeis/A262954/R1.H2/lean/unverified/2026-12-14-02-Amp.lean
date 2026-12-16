import Haul
namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y : ℕ} {u v t z ε : ℝ}

open Wide (sites tone grid height)
def amp (c n X i W : ℕ) :=
    ∑ d ∈ roughSet 2 X, ‖tone (fun p => band p W) c n d i‖

theorem amp_le (hx : 28*X<L) (c n i W : ℕ) :
    amp c n X i W ≤ haul c n X i W L := by
  apply sum_le_sum
  intro d hd
  obtain ⟨hp,hl,_⟩ := Wide.odd_mem.mp hd
  have he : nearSet c n d i L=sites c n d := by
    refine filter_true_of_mem (fun a _ => ?_)
    have := dist_half (by positivity : 0<56*d) i a
    omega
  have hh : ‖(chi c d:ℂ)‖=1 := by unfold chi;split <;> norm_num
  rw [he,Wide.tone,_root_.norm_mul,norm_div,Complex.norm_natCast,hh,one_div,inv_mul_eq_div]
  simp only [amount,← sum_div]
  exact div_le_div_of_nonneg_right (norm_sum_le ..) (by positivity)

theorem amp_bound (hy : 8*n+1≤Y^4) (hi : i≤Y) (hw : 0<W) (hx : 28*X<2^k*W) (c : ℕ) :
    amp c n X i W ≤ rate n X * (8*Y/W + 4*((k:ℝ)+1)) := by
  apply (amp_le hx ..).trans
  exact (haul_bound hy hi hw X c k).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (rate_nn ..))

theorem front_le (n X i : ℕ) :
    |Wide.front n i X| ≤ amp 1 n X i (grid n) + amp 2 n X i (grid n) := by
  rw [Wide.front,BoxSum.block,amp,amp,← sum_add_distrib]
  unfold Wide.rowTerm
  rw [← sum_filter,show Ioc 0 X = Icc 1 X by ext; simp;omega]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun d hd => ?_
  exact (Complex.abs_re_le_norm _).trans (norm_add_le ..)

end
end A262954.Window
