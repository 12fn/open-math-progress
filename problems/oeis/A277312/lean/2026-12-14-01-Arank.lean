import Alevels
namespace OMA.A277312
open OMA.TotientPrimePairs Finset Filter Real ArithmeticFunction

lemma rankin_drift {c : ℝ} (hc : 0 < c) {Z : ℕ} (hZ : 2 ≤ Z) {t : ℝ}
    (htZ : t * Real.log Z = c) :
    ∑ p ∈ Nat.primesLE Z, (Real.exp (t*Real.log p)/p - (p:ℝ)⁻¹) ≤ 2*c*Real.exp c := by
  have hl := Real.log_pos (by exact_mod_cast hZ : (1:ℝ) < Z)
  have ht0 : 0 < t := pos_of_mul_pos_left (by linarith : 0 < t * Real.log Z) hl.le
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



noncomputable def sloped (S : Finset ℕ) (Z : ℕ) (t : ℝ) (q : ℕ) :=
  if q ∉ S ∧ q ≤ Z then Real.exp (t*Real.log q) / q else 0

lemma sloped_bound {R Z : ℕ} (S : Finset ℕ) (hZ : 2 ≤ Z) {t : ℝ}
    (ht : t * Real.log Z = 128) :
    ∑ p ∈ Nat.primesLE (sizeR R), (sloped S Z t p - (p:ℝ)⁻¹) ≤
      256 * Real.exp 128 - primeMass (· ∈ S) R := by
  classical
  let s := Nat.primesLE (sizeR R)
  let g := fun p : ℕ => Real.exp (t*Real.log p) / p - (p:ℝ)⁻¹
  have ht' : 0 < t := pos_of_mul_pos_left (by linarith : 0 < t*Real.log Z) (log_nat_nonneg Z)
  have hg (p : ℕ) : 0 ≤ g p := by
    unfold g
    rw [sub_nonneg,← one_div]
    exact div_le_div_of_nonneg_right (Real.one_le_exp_iff.mpr
      (mul_nonneg ht'.le (log_nat_nonneg p))) (by positivity)
  have h1 : ∑ p ∈ s.filter (· ≤ Z), g p ≤ 256 * Real.exp 128 := by
    have hsub : s.filter (· ≤ Z) ⊆ Nat.primesLE Z := by
      intro p hp
      exact Nat.mem_primesLE.mpr ⟨(mem_filter.mp hp).2,(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2⟩
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hg p)).trans ?_
    rw [show (256:ℝ) = 2 * 128 by norm_num]
    exact rankin_drift (by norm_num) hZ ht
  refine le_trans ?_ (sub_le_sub_right h1 (primeMass (· ∈ S) R))
  unfold primeMass
  rw [sum_filter,sum_filter,← sum_sub_distrib]
  apply sum_le_sum
  intro p hp
  unfold sloped
  have hgp := hg p
  unfold g at hgp
  by_cases hh : p ∈ S <;> by_cases hz : p ≤ Z <;> simp [hh,hz,one_div,g] <;>
    linarith [show (0:ℝ) ≤ (p:ℝ)⁻¹ by positivity]

noncomputable def factorSave (R i : ℕ) (S : Finset ℕ) :=
  Real.exp (265 + 256*Real.exp 128 - primeMass (· ∈ S) R) * Real.exp (-(4*(i:ℝ)))

lemma rank_mass_co {R i Z : ℕ} {S A : Finset ℕ} (hZ : 2 ≤ Z)
    (hx : 2 ≤ sizeR R) (hl : 1 ≤ Real.log (sizeR R))
    (ha : ∀ m ∈ A, Squarefree m ∧ m ≤ sizeR R ∧ Disjoint m.primeFactors S ∧
      m.primeFactors ⊆ Nat.primesLE Z ∧
      4*(i:ℝ)-260 ≤ (128/Real.log Z) * Real.log m) :
    (∑ m ∈ A, (m:ℝ)⁻¹) ≤ factorSave R i S * Real.log (sizeR R) := by
  let t := 128/Real.log Z
  have ht : t*Real.log Z = 128 := div_mul_cancel₀ _ (Real.log_pos
    (by exact_mod_cast hZ : (1:ℝ) < Z)).ne'
  have h1 : ∀ m ∈ A, Squarefree m ∧ m.primeFactors ⊆ Nat.primesLE (sizeR R) :=
    fun m h => ⟨(ha m h).1,fun q hq => Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_mem_primeFactors hq).trans (ha m h).2.1,Nat.prime_of_mem_primeFactors hq⟩⟩
  have hf (p : ℕ) : 0 ≤ sloped S Z t p := by unfold sloped; split <;> positivity
  have hb := (subset_weight h1 (sloped S Z t) hf).trans (weight_prod hx _ hf)
  have h2 : Real.exp 4 * (1+Real.log (sizeR R)) ≤ Real.exp 5 * Real.log (sizeR R) := by
    rw [show (5:ℝ) = 4+1 by norm_num,Real.exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [Real.exp_one_gt_d9]) (Real.exp_pos _).le
  have h3 := hb.trans (mul_le_mul
    (Real.exp_le_exp.mpr (sloped_bound S hZ ht)) h2 (by positivity) (Real.exp_pos _).le)
  apply le_of_mul_le_mul_left _ (Real.exp_pos (4*(i:ℝ)-260))
  refine le_trans ?_ (h3.trans ?_)
  · rw [mul_sum]
    apply sum_le_sum
    intro m hm
    obtain ⟨hs,_,hd,hz,hu⟩ := ha m hm
    have he : (∏ p ∈ m.primeFactors, sloped S Z t p) =
        ∏ p ∈ m.primeFactors, Real.exp (t*Real.log p)/p := by
      apply prod_congr rfl
      exact fun p hp => if_pos ⟨disjoint_left.mp hd hp,(Nat.mem_primesLE.mp (hz hp)).1⟩
    have he' : ∑ p ∈ m.primeFactors, Real.log p = Real.log m := by
      rw [← Real.log_prod (s := m.primeFactors) (f := fun p => (p:ℝ)) (fun p hp =>
        (show (p:ℝ) ≠ 0 by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)),
        ← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs]
    rw [he,shifted_prod hs (fun p => t*Real.log p),← mul_sum,he',← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hu) (by positivity)
  · unfold factorSave
    simp only [← mul_assoc,← Real.exp_add]
    exact le_of_eq (by congr 2; ring)

#print axioms rank_mass_co
