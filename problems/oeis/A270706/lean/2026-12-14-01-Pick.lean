import Gauge
namespace A270706.Selective
open Finset Real Filter A270706.Interval
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

def ready (l : ℝ) (b : ℕ) := 23 ≤ b ∧ l/90 ≤ level l b

lemma top {l : ℝ} (hl : 100 ≤ l) : ready l ⌊exp (l/25)⌋₊ := by
  let b := ⌊exp (l/25)⌋₊
  have h0 : 0 < l := by linarith
  have hh : (23:ℝ) ≤ exp (l/25) := by
    apply le_trans _ (Real.exp_le_exp.mpr (by linarith : (↑(4:ℕ):ℝ)*1 ≤ l/25))
    rw [exp_nat_mul]
    exact le_trans (by norm_num : (23:ℝ) ≤ 2.7^4)
      (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)
  have hb : 23 ≤ b := (Nat.le_floor_iff (Real.exp_pos _).le).mpr (by simpa using hh)
  have hp : (0:ℝ) < (↑(b+1:ℕ):ℝ) := by positivity
  have h1 : l/25 ≤ log (↑(b+1:ℕ):ℝ) := by
    rw [Real.le_log_iff_exp_le hp,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have h2 : log (↑(b+1:ℕ):ℝ) ≤ l/20 := by
    rw [Real.log_le_iff_le_exp hp,Nat.cast_add,Nat.cast_one]
    have h3 := Nat.floor_le (Real.exp_pos (l/25)).le
    apply le_trans _ (Real.exp_le_exp.mpr (by linarith : l/25+1 ≤ l/20))
    rw [exp_add]
    change (b:ℝ) ≤ _ at h3
    nlinarith [exp_one_gt_two]
  have h4 : 19/20 ≤ taper l (b+1) := by
    apply le_trans _ (Real.add_one_le_exp _)
    rw [neg_div]
    linarith [(div_le_iff₀ h0).mpr (show log (↑(b+1:ℕ):ℝ) ≤ (1/20)*l by linarith)]
  refine ⟨hb,?_⟩
  have he : 3/8 * taper l (b+1) * log (↑(b+1:ℕ):ℝ) ≤ level l b := head_lower h0 (Nat.succ_pos _)
  apply le_trans _ he
  nlinarith

lemma step_cap {p : ℕ} (hp : Inert (p+1)) (h23 : 23 ≤ p)
    {l : ℝ} (hl : 0 < l) : level l (p+1) ≤ 15/14*level l p := by
  have h29 : 29 ≤ p+1 := by have := hp.2;omega
  have hw := w_le hl hp.1.pos
  have h1 : w l (p+1) ≤ 1/29 := hw.trans (one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast h29))
  rw [level_step hp]
  apply mul_le_mul_of_nonneg_right _ (level_pos hl _).le
  rw [div_le_iff₀ (by linarith)]
  linarith

lemma pick {l : ℝ} (hl : 100 ≤ l) :
    ∃ b : ℕ, ready l b ∧ log b ≤ l/25 ∧ (b = 23 ∨ level l b ≤ l/84) := by
  have hex : ∃ b, ready l b := ⟨_,top hl⟩
  let b := Nat.find hex
  have h1 : ready l b := Nat.find_spec hex
  have hb := h1.1
  have h2 : b ≤ ⌊exp (l/25)⌋₊ := Nat.find_min' hex (top hl)
  refine ⟨b,h1,(Real.log_le_iff_le_exp (by positivity)).mpr
    ((Nat.le_floor_iff (exp_pos _).le).mp h2),?_⟩
  by_cases h : b = 23
  · exact Or.inl h
  right
  have hh : ¬ready l (b-1) := Nat.find_min hex (by omega : b-1 < b)
  have hh' : level l (b-1) < l/90 := lt_of_not_ge fun h => hh ⟨by omega,h⟩
  have h3 : level l (b-1+1) = level l b := by rw [Nat.sub_add_cancel (by omega)]
  by_cases hp : Inert (b-1+1)
  · linarith [step_cap hp (by omega) (by linarith : 0 < l)]
  · linarith [level_fixed hp l,h1.2]

end
end A270706.Selective
