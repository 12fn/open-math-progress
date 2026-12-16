import Precision
namespace A270706.Selective
open Finset Real Filter A270706.Interval
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

def band (H b : ℕ) := small ⌊exp (L H)⌋₊ \ small b

lemma band_spec {H b p : ℕ} :
    p ∈ band H b ↔ Inert p ∧ b < p ∧ 5 < p ∧ (p:ℝ) ≤ exp (L H) := by
  rw [band,Finset.mem_sdiff,small_spec,small_spec,Nat.le_floor_iff (Real.exp_pos _).le]
  grind

lemma price_pos {H b p : ℕ} (hp : p ∈ band H b) : 0 ≤ price (L H) p := by
  obtain ⟨_,_,h5,h⟩ := band_spec.mp hp
  have h0 : 0 < p := by omega
  have h1 := (Real.log_le_iff_le_exp (by positivity : (0:ℝ) < p)).mpr h
  rw [price,sub_nonneg,div_le_one]
  · exact h1
  · exact (Real.log_pos (by exact_mod_cast (show 1 < p by omega) : (1:ℝ)<p)).trans_le h1

lemma ratio_total {l : ℝ} (hl : 0 < l) {b : ℕ} {s : Finset ℕ}
    (hs : ∀ p ∈ s, Inert p ∧ b < p) :
    level l b * (U l s / Interval.V l s) ≤ (1+l/2)*(100/99) := by
  have hd : Disjoint (headSet b) s :=
    disjoint_left.mpr fun p hp he => (hs _ he).2.not_ge (head_iff.mp hp).1
  have h : ∀ p ∈ headSet b ∪ s, Inert p :=
    fun p hp => (mem_union.mp hp).elim (head_inert _ _) (fun h => (hs _ h).1)
  have h1 := whole hl h
  have h2 := V_pos hl h
  rw [level,U,Interval.V,U,Interval.V,div_mul_div_comm,←prod_union hd,←prod_union hd]
  change U l _ / Interval.V l _ ≤ _
  rw [div_le_iff₀ h2]
  linarith

lemma five {l : ℝ} (hl : 20 ≤ l) : 4/3 ≤ level l 5 := by
  have hv : 0 < l := by linarith
  have h0 : headSet 4 = ∅ := by
    ext p
    simp [head_iff,Inert]
    omega
  have hf : Inert (4+1) := by unfold Inert;decide
  have hh : level l 4 = 1 := by simp [level,h0,U,Interval.V]
  have h1 : 0 < 1-w l 5 := by simpa [Interval.V] using V_pos hv (s := {5}) (by simpa using hf)
  have h2 : log 5 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5)]
  have h3 : 4/5 ≤ taper l 5 := by
    rw [taper,neg_div]
    apply le_trans _ (Real.add_one_le_exp _)
    push_cast
    linarith [(div_le_iff₀ hv).mpr (show log 5 ≤ (1/5)*l by linarith)]
  change _ ≤ level l (4+1)
  rw [level_step hf,hh,mul_one,le_div_iff₀ h1]
  unfold w
  norm_num
  linarith

lemma cap_band {H b : ℕ} (ht : 100000 ≤ H) (h : Nice H b) :
    U (L H) (band H b) / Interval.V (L H) (band H b) ≤ if L H < 20 then 12 else 48 := by
  have hL := L_min ht
  have hl : 0 < L H := by linarith
  have hs (p : ℕ) (hp : p ∈ band H b) : Inert p ∧ max b 5 < p :=
    ⟨(band_spec.mp hp).1,max_lt (band_spec.mp hp).2.1 (band_spec.mp hp).2.2.1⟩
  have hu := ratio_total hl hs
  have hv : 0 < U (L H) (band H b) / Interval.V (L H) (band H b) :=
    div_pos (U_pos ..) (V_pos hl (fun _ hp => (hs _ hp).1))
  split
  · have h1 : 1 ≤ level (L H) (max b 5) := by
      have h0 : headSet 0 = ∅ := by ext;simp [head_iff,Inert];omega
      simpa only [level,h0,U,Interval.V,prod_empty,div_one] using
        level_mono hl (Nat.zero_le (max b 5))
    nlinarith
  · rename_i he
    rcases h with ⟨h1,_⟩|⟨h1,hb,_⟩
    · have h2 := (five (le_of_not_gt he)).trans (level_mono hl (le_max_right b 5))
      nlinarith
    · have h2 := hb.2.trans (level_mono hl (le_max_left b 5))
      by_contra! hc
      nlinarith [mul_le_mul_of_nonneg_right h2 hv.le]

lemma band_sum {H b : ℕ} (ht : 100000 ≤ H) (h : Nice H b) :
    2*∑ p ∈ band H b, price (L H) p/p ≤ if L H < 20 then 5/2 else 39/10 := by
  have hl : 0 < L H := by linarith [L_min ht]
  have hs : ∀ p ∈ band H b, Inert p := fun p hp => (band_spec.mp hp).1
  apply (log_price hl hs).trans
  rw [Real.log_le_iff_le_exp (div_pos (U_pos ..) (V_pos hl hs))]
  apply (cap_band ht h).trans
  split
  · apply (le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (exp_pos _).le)
    rw [←exp_nat_mul,show (↑(2:ℕ):ℝ)*(5/2) = ↑(5:ℕ)*1 by norm_num,exp_nat_mul]
    exact (by norm_num : (12:ℝ)^2 ≤ 2.71^5).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)
  · rw [show (39/10:ℝ) = ↑(4:ℕ)*1+(-(1/10)) by norm_num,exp_add,exp_nat_mul]
    exact (by norm_num : (48:ℝ) ≤ 2.71^4*((-(1/10))+1)).trans
      (mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 4)
      (Real.add_one_le_exp _) (by norm_num) (by positivity))

end
end A270706.Selective
