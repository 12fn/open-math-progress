import SharpError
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
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}

open ArithmeticFunction (cardFactors)

theorem sharp_diff (hz : 0<Z) (hh : Z^s≤D) (n : ℕ) :
    |sharpSum n D Z-anchor n Z| ≤ 1/(2:ℝ)^s * reserve Z := by
  rw [sharpSum,anchor_eq,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (liftMass_sum n Z) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  by_cases ht : d≤D
  · simp only [if_pos ht,mul_one,sub_self,abs_zero,liftMass]
    positivity
  have he : s≤cardFactors d := by
    by_contra! he
    exact ht ((Local.pack_bound (fun _ h => mem_allP.mp h) hd).trans
      ((Nat.pow_le_pow_right hz he.le).trans hh))
  rw [if_neg ht,mul_zero,zero_sub,abs_neg,liftMass,← mul_assoc]
  exact le_mul_of_one_le_left (abs_nonneg _) (by
    rw [div_mul_eq_mul_div,one_mul,one_le_div (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) he)

theorem calm.sharp (hc : calm n Z X δ) (hz : 0<Z) (hl : Z≤D) (hu : D≤X) :
    |sharpSum n D D - sharpSum n D Z| ≤ reserve D * (δ + (bits n+3:ℝ)*(48/Z)) := by
  have h : 0≤δ := hc.nn
  rw [sharpSum_range hl le_rfl n]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (stock_weight n D) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun d hd => ?_
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hh := sharp_error hz n D d
  simp only [mul_ite,mul_one,mul_zero,← sum_filter] at hh
  have ht := hc.interval hu 1 d
  simp only [one_mul] at ht
  rw [abs_le] at hh ht ⊢
  constructor <;> linarith only [hh,ht]

theorem calm.sharp_floor (hc : calm n Z X δ) (hs : shallow n D)
    (hz : 2≤Z) (hl : Z≤D) (hu : D≤X) (hk : D≤2^k) (hd : Z^s≤D)
    (hb : budgetOK n Z k s δ u) :
    4*u ≤ ∑ q ∈ Icc 1 D,stepB n q := by
  have he := (abs_le.mp (hc.sharp (by omega) hl hu)).1
  rw [sharp_eq hs] at he
  have hh := (abs_le.mp (sharp_diff (by omega) hd n)).1
  have hr := reserve_le (by omega : 0<Z) (hl.trans hk)
  have hr' := reserve_le (by omega : 0<D) hk
  have h := hc.nn
  have ha : δ ≤ δ*(k+1) := le_mul_of_one_le_right h (by simp)
  have hv := mul_le_mul hr' (add_le_add_left ha ((bits n+3:ℝ)*(48/Z))) (by positivity)
    ((reserve_nn _).trans hr')
  have hw := mul_le_mul (div_le_div_of_nonneg_right (by norm_num : (1:ℝ)≤4)
    (by positivity : (0:ℝ)≤2^s)) hr (reserve_nn _) (by positivity)
  have h₀ := (reserve_nn _).trans hr
  have h₁ : 0 ≤ (4/(2:ℝ)^s)*capRev k := mul_nonneg (by positivity) h₀
  have h₂ : 0 ≤ capRev k*(δ*((k:ℝ)+1)+(bits n+3:ℝ)*(48/Z)) := mul_nonneg h₀ (by positivity)
  unfold budgetOK at hb
  linarith only [he,hh,hv,hw,hb,seed_le hz n,h₁,h₂]

end
end A262954.Window
