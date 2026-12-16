import Reserves
namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}

open ArithmeticFunction (cardFactors)
theorem stock_weight (n Y : ℕ) :
    ∑ t ∈ (stock Y).divisors, |stepB n t| ≤ reserve Y :=
  (sum_le_sum fun _ _ => liftMass_le ..).trans (liftMass_sum ..)

theorem series_tail (hz : 0<Z) (hd : 2^s*Z^s≤D) (ht : d∈(stock Z).divisors) :
    |series (D/d)-series D| ≤ 4/(2:ℝ)^s * 2^cardFactors d := by
  have hp := Nat.pos_of_mem_divisors ht
  by_cases h : cardFactors d ≤ s
  · have hh : d≤Z^s := (Local.pack_bound (fun _ h => mem_allP.mp h) ht).trans
      (Nat.pow_le_pow_right hz h)
    have hu : (2:ℝ)^s ≤ ↑(D/d:ℕ)+1 := by
      apply le_add_of_le_of_nonneg _ (by norm_num)
      exact_mod_cast (Nat.le_div_iff_mul_le hp).mpr ((Nat.mul_le_mul_left _ hh).trans hd)
    rw [abs_sub_comm]
    apply (series_diff (Nat.div_le_self D d)).trans
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
    exact div_le_div₀ (by norm_num) (by norm_num) (by positivity) hu
  have hh : (2:ℝ)^s ≤ 2^cardFactors d := pow_le_pow_right₀ (by norm_num) (le_of_not_ge h)
  apply (abs_sub ..).trans
  apply (add_le_add (series_abs _) (series_abs _)).trans
  exact le_trans (by rw [div_mul_cancel₀ _ (by positivity)];norm_num)
    (mul_le_mul_of_nonneg_left hh (show (0:ℝ)≤4/2^s by positivity))

def anchor (n Z : ℕ) := (Local.mass (primitiveWeight n) (allP Z) (fun _ => 4):ℝ)

theorem anchor_eq (n Z : ℕ) : anchor n Z = ∑ d ∈ (stock Z).divisors,stepB n d := by
  have h := congrArg (fun x : ℚ => (x:ℝ)) (sum_b (fun p (h : p ∈ allP Z) =>
    (mem_allP.mp h).1) (fun _ => 4) (primitiveWeight n))
  rw [Rat.cast_sum] at h
  exact h.symm

theorem anchor_pos (n Z : ℕ) : 0 < anchor n Z :=
  Rat.cast_pos.mpr (Local.mass_pos (fun _ h => (mem_allP.mp h).1) _ _)

theorem stage_close (hz : 0<Z) (hd : 2^s*Z^s≤D) (n : ℕ) :
    |stage n D Z-anchor n Z*series D| ≤ 4/(2:ℝ)^s * reserve Z := by
  rw [stage,anchor_eq,sum_mul,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (liftMass_sum n Z) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun d ht => ?_
  rw [← mul_sub,abs_mul,liftMass]
  exact (mul_le_mul_of_nonneg_left (series_tail hz hd ht) (abs_nonneg _)).trans_eq (by ring)

end
end A262954.Window
