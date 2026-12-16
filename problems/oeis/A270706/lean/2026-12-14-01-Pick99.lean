import CubicPrice
namespace A270706.Refine
open Finset Real Filter A270706.Interval A270706.Selective
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

def ready (l : ℝ) (b : ℕ) := 99 ≤ b ∧ 5*(l+2)/196 ≤ level l b

lemma top {l : ℝ} (hl : 100 ≤ l) : ready l ⌊exp (2*l/25)⌋₊ := by
  let b := ⌊exp (2*l/25)⌋₊
  have h0 : 0 < l := by linarith
  have hh : (99:ℝ) ≤ exp (2*l/25) := by
    apply le_trans _ (Real.exp_le_exp.mpr (by linarith : (↑(6:ℕ):ℝ)*1 ≤ 2*l/25))
    rw [exp_nat_mul]
    exact le_trans (by norm_num : (99:ℝ) ≤ 2.7^6)
      (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)
  have hb : 99 ≤ b := (Nat.le_floor_iff (Real.exp_pos _).le).mpr (by simpa using hh)
  have hp : (0:ℝ) < (↑(b+1:ℕ):ℝ) := by positivity
  have h1 : 2*l/25 ≤ log (↑(b+1:ℕ):ℝ) := by
    rw [Real.le_log_iff_exp_le hp,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have h2 : log (↑(b+1:ℕ):ℝ) ≤ 9*l/100 := by
    rw [Real.log_le_iff_le_exp hp,Nat.cast_add,Nat.cast_one]
    have h3 := Nat.floor_le (Real.exp_pos (2*l/25)).le
    apply le_trans _ (Real.exp_le_exp.mpr (by linarith : 2*l/25+1 ≤ 9*l/100))
    rw [exp_add]
    change (b:ℝ) ≤ _ at h3
    nlinarith [exp_one_gt_two]
  have h4 : 91/100 ≤ taper l (b+1) := by
    apply le_trans _ (Real.add_one_le_exp _)
    rw [neg_div]
    linarith [(div_le_iff₀ h0).mpr (show log (↑(b+1:ℕ):ℝ) ≤ (9/100)*l by linarith)]
  refine ⟨hb,?_⟩
  have he : 3/8 * taper l (b+1) * log (↑(b+1:ℕ):ℝ) ≤ level l b := head_lower h0 (Nat.succ_pos _)
  apply le_trans _ he
  linarith [mul_le_mul h4 h1 (by positivity) (by unfold taper;positivity)]

lemma step_cap {p : ℕ} (hp : Inert (p+1)) (h99 : 99 ≤ p)
    {l : ℝ} (hl : 0 < l) : level l (p+1) ≤ 51/50*level l p := by
  have h101 : 101 ≤ p+1 := by
    have h : p+1 ≠ 100 := fun e => (by decide : ¬ Nat.Prime 100) (e ▸ hp.1)
    omega
  have hw := w_le hl hp.1.pos
  have h1 : w l (p+1) ≤ 1/101 := hw.trans (one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast h101))
  rw [level_step hp]
  apply mul_le_mul_of_nonneg_right _ (level_pos hl _).le
  rw [div_le_iff₀ (by linarith)]
  linarith

lemma pick {l : ℝ} (hl : 100 ≤ l) :
    ∃ b : ℕ, ready l b ∧ log b ≤ 2*l/25 ∧ (b = 99 ∨ level l b ≤ (51/50)*(5*(l+2)/196)) := by
  have hex : ∃ b, ready l b := ⟨_,top hl⟩
  let b := Nat.find hex
  have h1 : ready l b := Nat.find_spec hex
  have hb := h1.1
  have h2 : b ≤ ⌊exp (2*l/25)⌋₊ := Nat.find_min' hex (top hl)
  refine ⟨b,h1,(Real.log_le_iff_le_exp (by positivity)).mpr
    ((Nat.le_floor_iff (exp_pos _).le).mp h2),?_⟩
  by_cases h : b = 99
  · exact Or.inl h
  right
  have hh : ¬ready l (b-1) := Nat.find_min hex (by omega : b-1 < b)
  have hh' : level l (b-1) < 5*(l+2)/196 := lt_of_not_ge fun h => hh ⟨by omega,h⟩
  have h3 : level l (b-1+1) = level l b := by rw [Nat.sub_add_cancel (by omega)]
  by_cases hp : Inert (b-1+1)
  · linarith [step_cap hp (by omega) (by linarith : 0 < l)]
  · linarith [level_fixed hp l,h1.2]


lemma log31 : log 31 ≤ 4 := by
  rw [Real.log_le_iff_le_exp (by norm_num),show (4:ℝ)=↑(4:ℕ)*1 by norm_num,exp_nat_mul]
  exact (by norm_num : (31:ℝ) ≤ 2.7^4).trans
    (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)

lemma level31 {l : ℝ} (hl : 50 ≤ l) : 2.65 ≤ level l 31 := by
  have h0 : 0 < l := by linarith
  let f (p : ℕ) := (1+(23/25)/p)/(1-(23/25)/p:ℝ)
  have h1 : 2.65 ≤ ∏ p ∈ headSet 31, f p := by
    rw [show headSet 31 = {5,7,13,23,29,31} by
      ext p
      rw [head_iff]
      by_cases hp : p ≤ 31
      · interval_cases p <;> unfold Inert <;> decide
      simp [hp]
      omega]
    norm_num [f]
  apply h1.trans
  rw [level,U,Interval.V,←prod_div_distrib]
  have h2 {p : ℕ} (hp : p ∈ headSet 31) : (5:ℝ) ≤ p := by
    have := (head_iff.mp hp).2.2
    exact_mod_cast (by omega : 5 ≤ p)
  apply Finset.prod_le_prod
  · intro p hp
    have := h2 hp
    unfold f
    apply div_nonneg (by positivity)
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    linarith
  intro p hp
  have hi := (head_iff.mp hp).2
  have hp0 := h2 hp
  have h3 : 0 < 1-w l p := by simpa [Interval.V] using V_pos h0 (s := {p}) (by simpa using hi)
  have h4 : (23/25:ℝ)/p ≤ w l p := by
    have h5 : log p ≤ 4 := (Real.log_le_log (by positivity)
      (show (p:ℝ) ≤ 31 by exact_mod_cast (head_iff.mp hp).1)).trans log31
    rw [w,taper,neg_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply le_trans _ (Real.add_one_le_exp _)
    linarith [(div_le_iff₀ h0).mpr (by linarith : log p ≤ (2/25)*l)]
  unfold f
  rw [div_le_div_iff₀ (by linarith) h3]
  linarith

lemma small31 : (small 31).card = 5 := by decide +kernel
lemma small99 : (small 99).card = 11 := by decide +kernel

end
end A270706.Refine
