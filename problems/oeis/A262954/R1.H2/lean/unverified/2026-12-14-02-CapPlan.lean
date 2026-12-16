import CutPlan
namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}

theorem LargeAt.cap (g : LargeAt n w) :
    capRev (bits n+1) ≤ (2:ℝ)^(260*w) := by
  have hw := g.wide
  have hh : 8*(bits n+1)+54 ≤ 2^(w+4) := by
    have := g.high
    have h : 8 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤w by omega)
    rw [pow_add];omega
  have he : 8*↑(bits n+1:ℕ)+54 ≤ (2:ℝ)^(w+4) := by exact_mod_cast hh
  exact (pow_le_pow_left₀ (by positivity) he 240).trans (by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega))

theorem LargeAt.bracket (g : LargeAt n w) :
    (4/(2:ℝ)^(400*w) + (slack w*(↑(bits n+1:ℕ)+1) + (bits n+3:ℝ)*(48/Window.zone w)))
      ≤ 2^(10*w)/2^(400*w) := by
  have hh : (2:ℝ)^(400*w) ≤ Window.zone w := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 400*w≤65536*w))
  have h : 4+((bits n+1+1)+(bits n+3)*48) ≤ 2^(10*w) := by
    have hw := g.wide
    have := g.high
    have hp : 4 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤w by omega)
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0<2) (by omega : w+7≤10*w))
    rw [pow_add];omega
  apply le_trans (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) hh) (by positivity))))
  rw [slack,div_mul_eq_mul_div,← mul_div_assoc,← add_div,← add_div,one_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast h

theorem LargeAt.budget (g : LargeAt n w) :
    budgetOK n (Window.zone w) (bits n+1) (400*w) (slack w) (scaleUp w) := by
  have h := mul_le_mul g.cap g.bracket (by unfold slack;positivity) (by positivity)
  conv at h => rhs; rw [← mul_div_assoc,← pow_add]
  have he : (2:ℝ)^(260*w+10*w)/2^(400*w) ≤ scaleUp w := by
    apply le_trans _ (seed_floor g.wide)
    rw [div_le_div_iff₀ (by positivity) (by positivity),← pow_add,one_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  unfold budgetOK
  have hp : 0 ≤ scaleUp w := (by positivity : (0:ℝ)≤1/2^(20*w)).trans (seed_floor g.wide)
  have := h.trans he
  unfold scaleUp at *
  linarith

end
end A262954.Window
