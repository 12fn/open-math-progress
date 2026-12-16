import Disk99_100

namespace PiPrefix
open Polynomial OMA.S_oeis_a175799

theorem counterexample_annulus {n : ℕ} (hn : 1 ≤ n) (hbad : ¬ (P n).Separable) :
    ∃ z : ℂ, (99/100 : ℝ) < ‖z‖ ∧ ‖z‖ ≤ 1 ∧
      (complexPrefix n).IsRoot z ∧ (complexPrefix n).derivative.IsRoot z := by
  obtain ⟨z, hnorm, hz, dhz⟩ := inseparable_has_common_zero_in_unit_disk hbad
  exact ⟨z, Disk99_100.exclude_common_zero hn hz dhz, hnorm, hz, dhz⟩

noncomputable def normalizedReverse (H : ℤ[X]) : ℤ[X] := C (H.coeff 0) * H.reverse

theorem normalizedReverse_monic {H : ℤ[X]} (hc : (H.coeff 0).natAbs = 1) :
    (normalizedReverse H).Monic := by
  have h : H.coeff 0 ≠ 0 := by omega
  rw [Monic, normalizedReverse, leadingCoeff_mul, leadingCoeff_C, reverse_leadingCoeff,
    trailingCoeff_eq_coeff_zero h]
  have ho : H.coeff 0 = 1 ∨ H.coeff 0 = -1 := by omega
  rcases ho with hh | hh <;> rw [hh] <;> norm_num

theorem normalizedReverse_degree {H : ℤ[X]} (hc : H.coeff 0 ≠ 0) :
    (normalizedReverse H).natDegree = H.natDegree := by
  rw [normalizedReverse, natDegree_C_mul hc, reverse_natDegree, natTrailingDegree_eq_zero.mpr (.inr hc),
    Nat.sub_zero]

theorem normalizedReverse_root {H : ℤ[X]} (hc : H.coeff 0 ≠ 0) {w : ℂ}
    (hw : ((normalizedReverse H).map (Int.castRingHom ℂ)).IsRoot w) :
    w ≠ 0 ∧ (H.map (Int.castRingHom ℂ)).IsRoot w⁻¹ := by
  let ι := Int.castRingHom ℂ
  have hci : (H.coeff 0 : ℂ) ≠ 0 := by exact_mod_cast hc
  change ((C (H.coeff 0) * H.reverse).map ι).eval w = 0 at hw
  rw [Polynomial.map_mul, map_C, eval_mul, eval_C] at hw
  have hrev := (mul_eq_zero.mp hw).resolve_left hci
  have hH0 : H ≠ 0 := by intro h; simp [h] at hc
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [← coeff_zero_eq_eval_zero, coeff_map, coeff_zero_reverse] at hrev
    exact leadingCoeff_ne_zero.mpr hH0 ((Int.cast_eq_zero (α := ℂ)).mp hrev)
  refine ⟨hw0, ?_⟩
  let _ := invertibleOfNonzero (inv_ne_zero hw0)
  have he := eval₂_reverse_eq_zero_iff ι w⁻¹ H
  rw [invOf_eq_inv, inv_inv] at he
  change (H.map ι).eval w⁻¹ = 0
  rw [eval_map]; exact he.mp (by simpa only [eval_map] using hrev)

theorem square_factor_house {n : ℕ} (hn : 1 ≤ n) {H : ℤ[X]} (hd : H*H ∣ integerPrefix n)
    {w : ℂ} (hw : ((normalizedReverse H).map (Int.castRingHom ℂ)).IsRoot w) :
    ‖w‖ < 100/99 := by
  have hc := square_factor_constant hd
  obtain ⟨hw0, hz⟩ := normalizedReverse_root (by omega) hw
  have ⟨hroot, hderiv⟩ := square_factor_root hd hz
  rw [← complexPrefix_eq] at hroot hderiv
  have h := Disk99_100.exclude_common_zero hn hroot hderiv
  rw [norm_inv, ← one_div, lt_div_iff₀ (norm_pos_iff.mpr hw0)] at h
  linarith

theorem square_factor_coefficient_bound {n : ℕ} (hn : 1 ≤ n) {H : ℤ[X]} (hd : H*H ∣ integerPrefix n)
    (i : ℕ) : (((normalizedReverse H).coeff i).natAbs : ℚ) ≤
      (100/99 : ℚ)^(H.natDegree-i) * H.natDegree.choose i := by
  have hc := square_factor_constant hd
  let ι := Int.castRingHom ℂ
  have hm := normalizedReverse_monic hc
  have h := coeff_le_of_roots_le (f := ι) (B := (100/99 : ℝ)) i hm (IsAlgClosed.splits _)
    (fun z hz => (square_factor_house hn hd ((mem_roots (hm.map ι).ne_zero).mp hz)).le)
  rw [coeff_map, normalizedReverse_degree (by omega : H.coeff 0 ≠ 0)] at h
  change ‖((normalizedReverse H).coeff i : ℂ)‖ ≤ _ at h
  rw [Coeffs.int_norm] at h
  apply (Rat.cast_le (K := ℝ)).mp
  simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using h

theorem small_degree_square_factor_leading {n : ℕ} (hn : 1 ≤ n) {H : ℤ[X]} (hd : H*H ∣ integerPrefix n)
    (hdeg : H.natDegree ≤ 68) : H.leadingCoeff.natAbs = 1 := by
  have hc := square_factor_constant hd
  have h := square_factor_coefficient_bound hn hd 0
  simp only [normalizedReverse, coeff_C_mul, coeff_zero_reverse, Int.natAbs_mul, hc, one_mul,
    Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at h
  have hb : (100/99 : ℚ)^H.natDegree ≤ (100/99:ℚ)^68 := pow_le_pow_right₀ (by norm_num) hdeg
  have hh : (100/99 : ℚ)^68 < 2 := by norm_num
  have hl : H.leadingCoeff.natAbs < 2 := by exact_mod_cast h.trans_lt (hb.trans_lt hh)
  have h0 : H.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun e => by simp [e] at hc)
  omega

end PiPrefix
