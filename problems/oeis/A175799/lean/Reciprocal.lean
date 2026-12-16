import Range
namespace PiPrefix
open Polynomial OMA.S_oeis_a175799

theorem square_factor_of_inseparable {F : ℤ[X]} (hF : F ≠ 0)
    (hn : ¬ (F.map (algebraMap ℤ ℚ)).Separable) :
    ∃ H : ℤ[X], H.IsPrimitive ∧ H.natDegree ≠ 0 ∧ H * H ∣ F := by
  rw [PerfectField.separable_iff_squarefree] at hn
  change ¬ ∀ x, x * x ∣ F.map (algebraMap ℤ ℚ) → IsUnit x at hn
  push Not at hn
  obtain ⟨q, hq, hu⟩ := hn
  have q0 : q ≠ 0 := by
    rintro rfl
    simp only [zero_mul, zero_dvd_iff] at hq
    exact ((Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective ℤ ℚ)).mpr hF) hq
  obtain ⟨H, prim, deg, hd⟩ := primitive_divisor q0 hu
  refine ⟨H, prim, deg, (prim.mul prim).dvd_of_fraction_map_dvd_fraction_map (K := ℚ) ?_⟩
  rw [Polynomial.map_mul]
  exact (mul_dvd_mul hd hd).trans hq

theorem square_factor_constant {n : ℕ} {H : ℤ[X]} (h : H * H ∣ integerPrefix n) :
    (H.coeff 0).natAbs = 1 := by
  have h3 : H.coeff 0 * H.coeff 0 ∣ 3 := by
    have h' := eval_dvd (x := (0 : ℤ)) h
    simpa [eval_mul, ← coeff_zero_eq_eval_zero, integerPrefix_coeff, decimal_zero] using h'
  have hs : Squarefree (3:ℤ) := (show Prime (3:ℤ) by norm_num).squarefree
  simpa [Int.isUnit_iff_natAbs_eq] using hs _ h3

theorem integerPrefix_natDegree_le (n : ℕ) : (integerPrefix n).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro m hm
  simp [integerPrefix_coeff, not_le.mpr hm]

noncomputable def backwards (n : ℕ) : ℤ[X] := (integerPrefix n).reflect n

theorem backwards_degree (n : ℕ) : (backwards n).natDegree = n := by
  apply le_antisymm
  · exact natDegree_reflect_le.trans (max_le le_rfl (integerPrefix_natDegree_le _))
  · apply le_natDegree_of_ne_zero
    simp [backwards, coeff_reflect, revAt_le, integerPrefix_coeff, decimal_zero]

theorem backwards_lc (n : ℕ) : (backwards n).leadingCoeff = 3 := by
  rw [← coeff_natDegree, backwards_degree]
  simp [backwards, coeff_reflect, revAt_le, integerPrefix_coeff, decimal_zero]

theorem backwards_roots {n : ℕ} {z : ℂ} (hz : ((backwards n).map (Int.castRingHom ℂ)).IsRoot z) :
    ‖z‖ < 4 := by
  let ι := Int.castRingHom ℂ
  have hi : Function.Injective ι := Int.cast_injective
  have h0 : backwards n ≠ 0 := by
    intro e; have h := backwards_lc n; rw [e] at h; simp at h
  have hbound : ((backwards n).map ι).cauchyBound ≤ 4 := by
    unfold cauchyBound
    rw [leadingCoeff_map_of_injective hi, backwards_lc]
    have hh : ∀ k, ‖((backwards n).map ι).coeff k‖₊ ≤ 9 := by
      intro k
      apply NNReal.coe_le_coe.mp
      rw [coeff_map, coe_nnnorm]
      change ‖(((integerPrefix n).reflect n).coeff k : ℂ)‖ ≤ (9:ℝ)
      rw [coeff_reflect, Complex.norm_intCast, ← Int.cast_abs]
      exact (Int.cast_le (R := ℝ)).mpr (integerPrefix_coeff_bound n _)
    calc
      _ ≤ 9 / ‖ι 3‖₊ + 1 := by gcongr; exact Finset.sup_le (fun k _ => hh k)
      _ = _ := by norm_num [ι, ← NNReal.coe_inj]
  exact_mod_cast (hz.norm_lt_cauchyBound ((Polynomial.map_ne_zero_iff hi).mpr h0)).trans_le hbound

theorem reflect_increase (F : ℤ[X]) {m : ℕ} (hm : F.natDegree ≤ m) :
    F.reflect (m+1) = F.reflect m * X := by
  simpa using (reflect_mul F (1 : ℤ[X]) hm (show (1 : ℤ[X]).natDegree ≤ 1 by simp))

theorem backwards_succ (n : ℕ) :
    backwards (n+1) = backwards n * X + C (d (n+1) : ℤ) := by
  rw [backwards, integerPrefix_succ, reflect_add, reflect_increase _ (integerPrefix_natDegree_le n),
    reflect_C_mul_X_pow, revAt_le le_rfl, Nat.sub_self, pow_zero, mul_one]
  rfl

theorem backwards_eval (n : ℕ) : (backwards n).eval 10 = (⌊Real.pi * 10 ^ n⌋₊ : ℤ) := by
  induction n with
  | zero =>
    have hf : ⌊Real.pi⌋₊ = 3 := (Nat.floor_eq_iff Real.pi_pos.le).mpr
      ⟨Real.pi_gt_three.le, by norm_num; exact Real.pi_lt_four⟩
    have h0 : integerPrefix 0 = C (3 : ℤ) := by simp [integerPrefix, decimal_zero]
    rw [backwards, h0, reflect_C]; simp [hf]
  | succ n ih =>
    rw [backwards_succ, eval_add, eval_mul, eval_X, eval_C, ih]
    have hdiv : ⌊Real.pi * 10^(n+1)⌋₊ / 10 = ⌊Real.pi * 10^n⌋₊ := by
      rw [← Nat.floor_div_natCast, pow_succ]; congr 1; push_cast; ring
    have h := Nat.div_add_mod ⌊Real.pi * 10^(n+1)⌋₊ 10
    rw [hdiv] at h
    exact_mod_cast (by simpa [d, Nat.mul_comm] using h :
      ⌊Real.pi * 10^n⌋₊ * 10 + d (n+1) = ⌊Real.pi * 10^(n+1)⌋₊)

theorem reverse_square_dvd {F H : ℤ[X]} {n : ℕ} (hF : F ≠ 0) (hn : F.natDegree ≤ n)
    (hd : H * H ∣ F) : H.reverse * H.reverse ∣ F.reflect n := by
  obtain ⟨J, hJ⟩ := hd
  obtain ⟨hm, hj⟩ : H * H ≠ 0 ∧ J ≠ 0 := mul_ne_zero_iff.mp (hJ ▸ hF)
  have he : F.natDegree = (H*H).natDegree + J.natDegree := by rw [hJ, natDegree_mul hm hj]
  have hd' : (H*H).natDegree + (n - (H*H).natDegree) = n := by omega
  rw [hJ]
  rw [← hd', reflect_mul (H*H) J le_rfl (by omega)]
  change H.reverse * H.reverse ∣ (H*H).reverse * _
  rw [reverse_mul_of_domain]
  exact dvd_mul_right _ _

theorem inseparable_prefix_has_square_divisor (n : ℕ) (hn : ¬ (P n).Separable) :
    ∃ a : ℕ, 6 < a ∧ a*a ∣ ⌊Real.pi * 10^n⌋₊ := by
  rw [← integerPrefix_map] at hn
  obtain ⟨H, _, hdeg, hd⟩ := square_factor_of_inseparable (integerPrefix_ne_zero n) hn
  have hconst := square_factor_constant hd
  have ht : H.natTrailingDegree = 0 := by
    rw [natTrailingDegree_eq_zero]
    right
    intro e
    simp [e] at hconst
  have hdr : H.reverse.natDegree ≠ 0 := by rwa [reverse_natDegree, ht, Nat.sub_zero]
  have hd' : H.reverse * H.reverse ∣ backwards n :=
    reverse_square_dvd (integerPrefix_ne_zero n) (integerPrefix_natDegree_le n) hd
  have hlarge := factor_eval_bound_of_roots (R := 4) (F := backwards n)
    (by intro z hz; exact_mod_cast backwards_roots hz) ((dvd_mul_right _ _).trans hd') hdr 10 (by decide)
  refine ⟨(H.reverse.eval 10).natAbs, hlarge, ?_⟩
  have hval := Int.natAbs_dvd_natAbs.mpr (eval_dvd (x := (10:ℤ)) hd')
  simpa [eval_mul, backwards_eval, Int.natAbs_mul] using hval

theorem separable_of_squarefree_truncation (n : ℕ) (hs : Squarefree ⌊Real.pi * 10^n⌋₊) :
    (P n).Separable := by
  by_contra hn
  obtain ⟨a, ha, hd⟩ := inseparable_prefix_has_square_divisor n hn
  have := Nat.isUnit_iff.mp (hs a hd)
  omega

end PiPrefix
