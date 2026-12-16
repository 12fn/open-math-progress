import UnitCost
namespace A270706.Refine
open Finset Real Filter A270706.Interval A270706.Selective
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

lemma log_w {l : ℝ} (hl : 0 < l) {s : Finset ℕ} (hs : ∀ p ∈ s, Inert p) :
    2*∑ p ∈ s, w l p ≤ log (U l s / Interval.V l s) := by
  have hw (p) (hp : p ∈ s) : w l p < 1 := by
    have h1 := (hs p hp).1
    exact (w_le hl h1.pos).trans_lt
      ((div_lt_one (by exact_mod_cast h1.pos)).mpr (by exact_mod_cast h1.one_lt))
  rw [U,Interval.V,←Finset.prod_div_distrib,Real.log_prod (fun p hp =>
    div_ne_zero (by have := w_nn l p;linarith) (by linarith [hw p hp])),mul_sum]
  apply sum_le_sum
  intro p hp
  have h1 := Real.sum_range_le_log_div (w_nn l p) (hw p hp) 1
  norm_num at h1
  linarith

def roomR (l : ℝ) := if l < 14 then (8.1:ℝ) else if l < 20 then 12 else 19.8
def roomLog (l : ℝ) := if l < 14 then (2.1:ℝ) else if l < 20 then 2.5 else 2.986

lemma exp_room (l : ℝ) : roomR l ≤ exp (roomLog l) := by
  have he : (271828/100000:ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
  unfold roomR roomLog
  split_ifs
  · rw [show (2.1:ℝ) = ↑(2:ℕ)*1+(1/10) by norm_num,exp_add,exp_nat_mul]
    exact le_trans (by norm_num)
      (mul_le_mul (pow_le_pow_left₀ (by norm_num) he 2)
        (Real.add_one_le_exp (1/10)) (by norm_num) (by positivity))
  · apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (exp_pos _).le
    rw [←exp_nat_mul,show (↑(2:ℕ):ℝ)*2.5 = ↑(5:ℕ)*1 by norm_num,exp_nat_mul]
    exact (by norm_num : (12:ℝ)^2 ≤ (271828/100000)^5).trans
      (pow_le_pow_left₀ (by norm_num) he _)
  · rw [show (2.986:ℝ) = ↑(3:ℕ)*1+(-(14/1000)) by norm_num,exp_add,exp_nat_mul]
    apply le_trans _ (mul_le_mul (pow_le_pow_left₀ (by norm_num) he 3)
        (Real.add_one_le_exp (-(14/1000))) (by norm_num) (by positivity))
    norm_num

lemma room_total {H b : ℕ} (ht : 10000 ≤ H) (h : Good H b) :
    2*∑ p ∈ Selective.band H b, w (L H) p ≤ roomLog (L H) := by
  have hL := L8 ht
  have hl : 0 < L H := by linarith
  have hs (p : ℕ) (hp : p ∈ Selective.band H b) : Inert p ∧ max b 5 < p :=
    ⟨(band_spec.mp hp).1,max_lt (band_spec.mp hp).2.1 (band_spec.mp hp).2.2.1⟩
  have hu := ratio_total hl hs
  have hv : 0 < U (L H) (Selective.band H b) / Interval.V (L H) (Selective.band H b) :=
    div_pos (U_pos ..) (V_pos hl (fun _ hp => (hs _ hp).1))
  apply (log_w hl (fun _ hp => (hs _ hp).1)).trans
  rw [Real.log_le_iff_le_exp hv]
  apply le_trans _ (exp_room (L H))
  have h1 : 1 ≤ level (L H) (max b 5) := by
    have h0 : headSet 0 = ∅ := by ext;simp [head_iff,Inert];omega
    simpa only [level,h0,U,Interval.V,prod_empty,div_one] using
      level_mono hl (Nat.zero_le (max b 5))
  unfold roomR
  split
  · nlinarith
  split
  · nlinarith
  rename_i he
  rcases h with ⟨h0,_⟩|⟨h0,_,hb,_⟩
  · have h2 := (five (le_of_not_gt he)).trans (level_mono hl (le_max_right b 5))
    nlinarith
  · have h2 := hb.trans (level_mono hl (le_max_left b 5))
    by_contra! hc
    nlinarith [mul_le_mul_of_nonneg_right h2 hv.le]

end
end A270706.Refine
