import Difference
namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}

theorem primorial_log (Y : ℕ) : Real.log (∏ p ∈ allP Y,(p:ℝ)) ≤ ((Y^2:ℕ):ℝ) := by
  have hp (p : ℕ) (h : p ∈ allP Y) : (0:ℝ)<p := by exact_mod_cast (mem_allP.mp h).1.pos
  have hs : (allP Y).card ≤ Y := by
    apply (card_le_card (show allP Y ⊆ Icc 1 Y from filter_subset _ _)).trans
    rw [Nat.card_Icc];omega
  rw [Real.log_prod (fun p h => (hp p h).ne')]
  apply le_trans (b:=∑ _p ∈ allP Y,(Y:ℝ)) (sum_le_sum fun p h =>
    (Real.log_le_self (hp p h).le).trans (by exact_mod_cast (mem_allP.mp h).2))
  rw [sum_const,nsmul_eq_mul,Nat.cast_pow,sq]
  gcongr

def capRev (k : ℕ) := (8*(k:ℝ)+54)^240

theorem reserve_le (hy : 0<Y) (hk : Y≤2^k) : reserve Y ≤ capRev k := by
  have hm : 0<∏ p ∈ allP Y,p := prod_pos fun p h => (mem_allP.mp h).1.pos
  have hl : Real.log (↑(∏ p ∈ allP Y,p):ℝ) ≤ ((Y^2:ℕ):ℝ) := by
    rw [Nat.cast_prod]
    exact primorial_log Y
  have hh := Real.log_le_log (by positivity : (0:ℝ)<Y) (show (Y:ℝ)≤2^k by exact_mod_cast hk)
  have he : 2*(Real.log (↑(Y^2:ℕ):ℝ)+8) ≤ Real.log (2^(4*k+26)) := by
    rw [Real.log_pow] at hh
    rw [Nat.cast_pow,Real.log_pow,Real.log_pow]
    push_cast
    linarith only [hh,Real.log_two_gt_d9]
  apply pow_le_pow_left₀ (rev_nn _) ((rev_core hm (by positivity) hl he).trans _)
  push_cast
  linarith

def seed (Z : ℕ) := Real.exp (-558 - 1.5*Real.log (Real.log Z))
theorem seed_le (hz : 2≤Z) (n : ℕ) : seed Z ≤ anchor n Z := by
  have h := Real.exp_le_exp.mpr (Typical.small_prod hz (fun _ => 4) n)
  unfold anchor at *
  exact h.trans_eq (Real.exp_log (anchor_pos _ _))

end
end A262954.Window
