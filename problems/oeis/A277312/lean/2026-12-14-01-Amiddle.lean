import Aboost
namespace OMA.A277312
open OMA.TotientPrimePairs Finset Filter Real ArithmeticFunction

lemma rankin_prod {c : ℝ} (hc : 0 < c) {Z : ℕ} (hZ : 2 ≤ Z) {t : ℝ}
    (htZ : t * Real.log Z = c) :
    ∏ p ∈ Nat.primesLE Z, (1 + Real.exp (t*Real.log p) / p) ≤
      Real.exp (2*c*Real.exp c) * (Real.exp 4 * (1+Real.log Z)) := by
  have hl := Real.log_pos (by exact_mod_cast hZ : (1:ℝ) < Z)
  have ht0 : 0 < t := pos_of_mul_pos_left (by linarith : 0 < t * Real.log Z) hl.le
  refine (weight_prod hZ (fun p => Real.exp (t * Real.log p)/p) (fun _ => by positivity)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ ∑ p ∈ Nat.primesLE Z, (t * Real.exp c) * (Real.log p / p) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpZ,hpr⟩ := Nat.mem_primesLE.mp hp
      have hp0 : (0:ℝ) < p := by exact_mod_cast hpr.pos
      let u := t * Real.log p
      have hu : 0 ≤ u := mul_nonneg ht0.le (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le))
      have hu' : u ≤ c := (mul_le_mul_of_nonneg_left
        (Real.log_le_log hp0 (by exact_mod_cast hpZ : (p:ℝ) ≤ Z)) ht0.le).trans_eq htZ
      have hx := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
      rw [Real.exp_neg,mul_inv_cancel₀ (Real.exp_pos _).ne'] at hx
      have hy := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu') hu
      change Real.exp u / p - (p:ℝ)⁻¹ ≤ _
      field_simp
      unfold u at *
      nlinarith only [hx, hy]
    _ ≤ (t * Real.exp c) * (2 * Real.log Z) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_log_prime_div_le Z) (by positivity)
    _ = _ := by linear_combination 2 * Real.exp c * htZ


noncomputable def middle (R Y : ℕ) := (Icc 3 (Y / levelR R ^ 1000)).filter fun m : ℕ =>
  Squarefree m ∧ m.primeFactors ⊆ Nat.primesLE (roughCut R) ∧
    20 * Real.log R * Real.log (roughCut R) ≤ Real.log m

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
lemma middle_mass {R Y : ℕ} (h : High R) (hl : 1 ≤ Real.log (sizeR R)) :
    (∑ m ∈ middle R Y, (m:ℝ)⁻¹) ≤ Real.exp 5 / (R:ℝ)^10 * Real.log (sizeR R) := by
  let Z := roughCut R
  let t := (Real.log Z)⁻¹
  have hz : 0 < Real.log Z := h.logZ
  have ht : t*Real.log Z = 1 := inv_mul_cancel₀ hz.ne'
  have hr := h.hr
  have hm : ∀ m ∈ middle R Y, Squarefree m ∧ m.primeFactors ⊆ Nat.primesLE Z :=
    fun m hm => ⟨(mem_filter.mp hm).2.1,(mem_filter.mp hm).2.2.1⟩
  have hb := (subset_weight hm (fun p => Real.exp (t*Real.log p)/p)
    (fun _ => by positivity)).trans (rankin_prod zero_lt_one h.hZ ht)
  have hb' : (R:ℝ)^20 * (∑ m ∈ middle R Y, (m:ℝ)⁻¹) ≤
      Real.exp (2*1*Real.exp 1) * (Real.exp 4 * (1+Real.log Z)) := by
    refine le_trans ?_ hb
    rw [mul_sum]
    apply sum_le_sum
    intro m hmem
    have hs := (hm m hmem).1
    have he : ∑ p ∈ m.primeFactors, Real.log p = Real.log m := by
      rw [← Real.log_prod (s := m.primeFactors) (f := fun p => (p:ℝ)) (fun p hp =>
        (show (p:ℝ) ≠ 0 by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)),
        ← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs]
    have hl' := mul_le_mul_of_nonneg_left (mem_filter.mp hmem).2.2.2
      (inv_pos.mpr hz).le
    change t * (20*Real.log R * Real.log Z) ≤ _ at hl'
    rw [← mul_assoc,mul_comm t _,mul_assoc,ht,mul_one] at hl'
    rw [shifted_prod hs (fun p => t * Real.log p),← mul_sum,he,← div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hx : Real.exp (20 * Real.log R) = (R:ℝ)^20 := by
      simpa using (Real.exp_nat_mul (Real.log R) 20).trans
        (congrArg (fun x : ℝ => x^20) (Real.exp_log (by positivity : 0 < (R:ℝ))))
    exact hx.symm.le.trans (Real.exp_le_exp.mpr hl')
  have hzX : Real.log Z ≤ Real.log (sizeR R) := by
    apply Real.log_le_log (by have : 2 ≤ Z := h.hZ; positivity)
    apply Nat.cast_le.mpr
    unfold Z roughCut boost sizeR
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by have := level_ge R; omega) (by
      have := h.z_le; unfold exponentR; omega)
  have h1 : Real.exp (2*1*Real.exp 1) ≤ (R:ℝ)^10 := by
    apply (Real.le_log_iff_exp_le (by positivity)).mp
    rw [Real.log_pow]; push_cast
    linarith [Real.exp_one_lt_d9,h.hl]
  have h2 : Real.exp 4 * (1+Real.log Z) ≤ Real.exp 5 * Real.log (sizeR R) := by
    rw [show (5:ℝ) = 4+1 by norm_num, Real.exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [Real.exp_one_gt_d9]) (Real.exp_pos _).le
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (R:ℝ)^20)
  refine hb'.trans ((mul_le_mul h1 h2 (mul_nonneg (Real.exp_pos _).le (by linarith only [hz])) (by positivity)).trans ?_)
  exact le_of_eq (by field_simp)

lemma middle_light : Light fun R Y => anyCover Y (levelR R) (middle R Y) := by
  apply cover_light (A := middle) (fun _ _ => filter_subset _ _) saving_ten
  filter_upwards [high_top,log_size_top.eventually (eventually_ge_atTop 1)] with R h hl Y _
  exact middle_mass h hl

#print axioms middle_light
