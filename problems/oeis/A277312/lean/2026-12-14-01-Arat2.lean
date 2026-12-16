import Aslope
namespace OMA.A277312
open OMA.TotientPrimePairs Finset Filter Real ArithmeticFunction

lemma ratio_tail {s : Finset ℕ} {M : ℕ} (hM : 0 < M)
    (hs : ∀ p ∈ s, p.Prime ∧ M < p) (hcard : s.card ≤ 10*M) :
    ∏ p ∈ s, (primeEulerFactor p)⁻¹ ≤ Real.exp 10 := by
  calc
    _ ≤ ∏ _p ∈ s, Real.exp ((M:ℝ)⁻¹) := by
      apply Finset.prod_le_prod
      · intro p hp
        exact (inv_pos.mpr (primeEulerFactor_bounds (hs p hp).1).1).le
      intro p hp
      have hp1 : (M:ℝ)+1 ≤ p := by exact_mod_cast (hs p hp).2
      have hp2 : 0 < (p:ℝ)-1 := by
        have : (0:ℝ) < M := by positivity
        linarith
      have hp0 : 0 < (p:ℝ) := by linarith
      calc
        _ = ((p:ℝ)-1)⁻¹ + 1 := by unfold primeEulerFactor; field_simp; ring
        _ ≤ (M:ℝ)⁻¹ + 1 := by gcongr; linarith
        _ ≤ _ := Real.add_one_le_exp _
    _ ≤ _ := by
      rw [prod_const, ← Real.exp_nat_mul, Real.exp_le_exp, ← div_eq_mul_inv]
      exact (div_le_iff₀ (by positivity : (0:ℝ) < M)).mpr (by exact_mod_cast hcard)

noncomputable def sharpW (R : ℕ) := Real.exp 24 * (1 + Real.log (upperCap R + 2 : ℕ))

lemma sharpW_pos (R : ℕ) : 0 < sharpW R :=
  mul_pos (Real.exp_pos _) (by linarith [log_nat_nonneg (upperCap R+2)])

lemma sharp_ratio {R n : ℕ} (hn : 0 < n) (hu : n ≤ sizeR R ^ 5)
    (hs : (shortPrimes R n).card ≤ upperCap R)
    (hl : Real.log (sizeR R) ≤ (2:ℝ)^(5*R)) : ratio n ≤ sharpW R := by
  let M := upperCap R + 2
  let t := shortPrimes R n
  have hZ : 0 < Z R := by unfold Z; positivity
  have hcard : n.primeFactors.card ≤ 10 * Z R := by
    have hh := Real.log_le_log (by positivity : (0:ℝ) < n)
      (by exact_mod_cast hu : (n:ℝ) ≤ (sizeR R:ℝ)^5)
    rw [Real.log_pow] at hh
    have hz : (2:ℝ)^(5*R) ≤ Z R := by
      unfold Z
      rw [Nat.cast_pow,Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at hh
    have h : (n.primeFactors.card:ℝ) ≤ 10 * (Z R:ℝ) := by
      nlinarith [primeCard hn,Real.log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) n.primeFactors.card]
    exact_mod_cast h
  have h1 := ratio_tail (s := n.primeFactors.filter (fun p => ¬p ≤ Z R)) hZ
    (fun p hp => ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1,
      lt_of_not_ge (mem_filter.mp hp).2⟩) ((card_filter_le ..).trans hcard)
  have hM : 2 ≤ M := by unfold M; omega
  have h2 := ratio_tail (s := t.filter (fun p => ¬p ≤ M)) (by omega : 0 < M)
    (fun p hp => ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_filter.mp hp).1).1,
      lt_of_not_ge (mem_filter.mp hp).2⟩)
    ((card_filter_le ..).trans (hs.trans (by unfold M; omega)))
  have h3 : ∏ p ∈ t.filter (· ≤ M), (primeEulerFactor p)⁻¹ ≤
      Real.exp 4 * (1 + Real.log M) := by
    refine le_trans ?_ (primeEulerProduct_le hM)
    apply prod_le_prod_of_subset_of_one_le
    · intro p hp
      exact Nat.mem_primesLE.mpr ⟨(mem_filter.mp hp).2,Nat.prime_of_mem_primeFactors
        (mem_filter.mp (mem_filter.mp hp).1).1⟩
    · intro p hp
      exact (inv_pos.mpr (primeEulerFactor_bounds (Nat.prime_of_mem_primeFactors
        (mem_filter.mp (mem_filter.mp hp).1).1)).1).le
    · intro p hp _
      obtain ⟨h1,h2⟩ := primeEulerFactor_bounds (Nat.mem_primesLE.mp hp).2
      exact (one_le_inv₀ h1).mpr h2
  have hn1 : 0 ≤ 1+Real.log M := by linarith [log_nat_nonneg M]
  have hh : (∏ p ∈ t, (primeEulerFactor p)⁻¹) ≤
      Real.exp 4 * (1+Real.log M) * Real.exp 10 := by
    rw [← prod_filter_mul_prod_filter_not _ (fun p => p ≤ M)]
    exact mul_le_mul h3 h2 (prod_nonneg fun _ hp =>
      (inv_pos.mpr (primeEulerFactor_bounds (Nat.prime_of_mem_primeFactors
        (mem_filter.mp (mem_filter.mp hp).1).1)).1).le) (by positivity)
  rw [ratio,← prod_filter_mul_prod_filter_not _ (fun p => p ≤ Z R)]
  refine (mul_le_mul hh h1 (prod_nonneg fun _ hp =>
    (inv_pos.mpr (primeEulerFactor_bounds (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)).1).le)
    (by positivity)).trans ?_
  unfold sharpW
  rw [show (24:ℝ) = 4+10+10 by norm_num,Real.exp_add,Real.exp_add]
  unfold M
  exact le_of_eq (by ring)

#print axioms sharp_ratio

lemma sharpW_upper {R : ℕ} (hr : 1 ≤ R) (hl : 1 ≤ Real.log R) :
    sharpW R ≤ (2020*Real.exp 24) * Real.log R := by
  have h : upperCap R + 2 ≤ 2000*R^7 := by
    unfold upperCap baseCap smallExp J
    nlinarith [Nat.pow_le_pow_right hr (show 5 ≤ 7 by decide),
      Nat.pow_le_pow_right hr (show 2 ≤ 7 by decide),
      show 1 ≤ R^7 from one_le_pow₀ hr]
  have hh := Real.log_le_log (by positivity : 0 < ((upperCap R + 2 : ℕ):ℝ))
    (by exact_mod_cast h : ((upperCap R + 2 : ℕ):ℝ) ≤ 2000*(R:ℝ)^7)
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  unfold sharpW
  rw [mul_comm 2020,mul_assoc]
  have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2000)
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
