import Mathlib

namespace PiPrefix

open Polynomial
open scoped NNReal Polynomial

theorem root_norm_lt_ten {F : ℤ[X]} (hF : F ≠ 0)
    (digits : ∀ k, |F.coeff k| ≤ 9) {z : ℂ}
    (hz : (F.map (Int.castRingHom ℂ)).IsRoot z) : ‖z‖ < 10 := by
  let ι := Int.castRingHom ℂ
  have hinj : Function.Injective ι := Int.cast_injective
  have lc : (1 : ℝ≥0) ≤ ‖(F.map ι).leadingCoeff‖₊ := by
    rw [leadingCoeff_map_of_injective hinj]
    change (1 : ℝ≥0) ≤ ‖(F.leadingCoeff : ℂ)‖₊
    apply NNReal.coe_le_coe.mp
    simpa only [NNReal.coe_one, coe_nnnorm, Complex.norm_intCast, ← Int.cast_abs]
      using (show (1 : ℝ) ≤ (|F.leadingCoeff| : ℤ) by
        exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hF))
  have coeff : ∀ k, ‖(F.map ι).coeff k‖₊ ≤ 9 := by
    intro k
    rw [coeff_map]
    change ‖(F.coeff k : ℂ)‖₊ ≤ 9
    apply NNReal.coe_le_coe.mp
    simp only [coe_nnnorm, Complex.norm_intCast, ← Int.cast_abs, NNReal.coe_ofNat]
    exact (Int.cast_le (R := ℝ)).mpr (digits k)
  have hb : (F.map ι).cauchyBound ≤ 10 := by
    unfold cauchyBound
    calc
      _ ≤ 9 / ‖(F.map ι).leadingCoeff‖₊ + 1 := by
        gcongr
        exact Finset.sup_le (fun k _ => coeff k)
      _ ≤ 9 + 1 := by gcongr; exact div_le_self (by norm_num) lc
      _ = 10 := by norm_num
  exact_mod_cast (hz.norm_lt_cauchyBound ((Polynomial.map_ne_zero_iff hinj).mpr hF)).trans_le hb

theorem factor_eval_bound_of_roots {F H : ℤ[X]} {R : ℕ}
    (hroots : ∀ {z : ℂ}, (F.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ < R)
    (hH : H ∣ F) (hdeg : H.natDegree ≠ 0) (b : ℕ) (hb : R + 1 ≤ b) :
    b - R < (H.eval (b : ℤ)).natAbs := by
  let ι := Int.castRingHom ℂ
  let G := H.map ι
  have hinj : Function.Injective ι := Int.cast_injective
  have hH0 : H ≠ 0 := fun h => hdeg (by simp [h])
  have hG0 : G ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hH0
  have splits := IsAlgClosed.splits G
  have roots : G.roots ≠ 0 := splits.roots_ne_zero (by
    simpa [G, natDegree_map_eq_of_injective hinj] using hdeg)
  let t : ℝ := b - R
  have ht : 1 ≤ t := by
    dsimp [t]
    have hb' : (R : ℝ) + 1 ≤ b := by exact_mod_cast hb
    linarith
  have hdist (z : ℂ) (hz : z ∈ G.roots) : t < ‖(b : ℂ) - z‖ := by
    have hzF := ((mem_roots hG0).mp hz).dvd (Polynomial.map_dvd ι hH)
    have hz10 := hroots hzF
    have htriangle := norm_sub_norm_le (b : ℂ) z
    rw [Complex.norm_natCast] at htriangle
    dsimp [t]
    linarith
  have hprod := Multiset.prod_map_lt_prod_map roots (Function.const ℂ t)
    (fun z : ℂ => ‖(b : ℂ) - z‖) (fun _ _ => lt_of_lt_of_le zero_lt_one ht) hdist
  rw [Multiset.map_const, Multiset.prod_replicate] at hprod
  have hlc : 1 ≤ ‖G.leadingCoeff‖ := by
    dsimp [G]
    rw [leadingCoeff_map_of_injective hinj]
    change 1 ≤ ‖(H.leadingCoeff : ℂ)‖
    rw [Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hH0)
  have hnorm : t < ‖G.eval (b : ℂ)‖ := by
    rw [splits.eval_eq_prod_roots, norm_mul]
    have hn := map_multiset_prod (normHom (α := ℂ)) (G.roots.map ((b : ℂ) - ·))
    change ‖(G.roots.map ((b : ℂ) - ·)).prod‖ = _ at hn
    rw [hn, Multiset.map_map]
    change t < ‖G.leadingCoeff‖ * (G.roots.map (fun z : ℂ => ‖(b : ℂ) - z‖)).prod
    have h := (le_self_pow₀ ht (Multiset.card_pos.mpr roots).ne').trans_lt hprod
    exact h.trans_le (le_mul_of_one_le_left (by linarith) hlc)
  have heval : G.eval (b : ℂ) = ((H.eval (b : ℤ) : ℤ) : ℂ) := by
    simpa [G, ι] using eval_map_apply (p := H) (Int.castRingHom ℂ) (b : ℤ)
  rw [heval, Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs] at hnorm
  dsimp [t] at hnorm
  have : (b : ℝ) < (H.eval (b : ℤ)).natAbs + R := by simp only [Int.cast_natCast] at hnorm; linarith
  have : b < (H.eval (b : ℤ)).natAbs + R := by exact_mod_cast this
  omega

theorem factor_eval_bound {F H : ℤ[X]} (hF : F ≠ 0) (digits : ∀ k, |F.coeff k| ≤ 9)
    (hH : H ∣ F) (hdeg : H.natDegree ≠ 0) (b : ℕ) (hb : 11 ≤ b) :
    b - 10 < (H.eval (b : ℤ)).natAbs :=
  factor_eval_bound_of_roots (R := 10) (by simpa using @root_norm_lt_ten F hF digits)
    hH hdeg b hb

theorem primitive_divisor {q : ℚ[X]} (hq : q ≠ 0) (hqu : ¬ IsUnit q) :
    ∃ H : ℤ[X], H.IsPrimitive ∧ H.natDegree ≠ 0 ∧ H.map (algebraMap ℤ ℚ) ∣ q := by
  let N := IsLocalization.integerNormalization (nonZeroDivisors ℤ) q
  let H := N.primPart
  have prim : H.IsPrimitive := N.isPrimitive_primPart
  have hnunit : ¬ IsUnit H := fun h => hqu (isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart hq h)
  have hdeg : H.natDegree ≠ 0 := by
    intro h
    apply hnunit
    apply (prim.isUnit_iff_isUnit_map (K := ℚ)).mpr
    rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree]
    · rw [natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ), h]; rfl
    · exact (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective ℤ ℚ)).mpr prim.ne_zero
  refine ⟨H, prim, hdeg, ?_⟩
  obtain ⟨c, hc, heq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) q
  have hm : H.map (algebraMap ℤ ℚ) ∣ N.map (algebraMap ℤ ℚ) :=
    Polynomial.map_dvd _ N.primPart_dvd
  change N.map _ = _ at heq
  rw [heq, Algebra.smul_def, Polynomial.algebraMap_apply] at hm
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hc
  exact (associated_unit_mul_left q _ (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc'))).dvd_iff_dvd_right.mp hm

theorem separable_of_small_gcd {F : ℤ[X]} (hF : F ≠ 0) (digits : ∀ k, |F.coeff k| ≤ 9)
    {b : ℕ} (hb : 11 ≤ b) (gpos : 0 < Int.gcd (F.eval (b : ℤ)) (F.derivative.eval (b : ℤ)))
    (small : Int.gcd (F.eval (b : ℤ)) (F.derivative.eval (b : ℤ)) ≤ b - 10) :
    (F.map (algebraMap ℤ ℚ)).Separable := by
  apply IsRelPrime.isCoprime
  intro q hq hq'
  by_contra bad
  have hi : Function.Injective (algebraMap ℤ ℚ) := FaithfulSMul.algebraMap_injective ℤ ℚ
  have q0 : q ≠ 0 := fun h => ((Polynomial.map_ne_zero_iff hi).mpr hF) (zero_dvd_iff.mp (h ▸ hq))
  obtain ⟨H, prim, hdeg, hd⟩ := primitive_divisor q0 bad
  have h1 := prim.dvd_of_fraction_map_dvd_fraction_map (hd.trans hq)
  rw [derivative_map] at hq'
  have h2 := prim.dvd_of_fraction_map_dvd_fraction_map (hd.trans hq')
  have hlarge := factor_eval_bound hF digits h1 hdeg b hb
  have hdiv : (H.eval (b : ℤ)).natAbs ∣ Int.gcd (F.eval (b : ℤ)) (F.derivative.eval (b : ℤ)) :=
    Int.dvd_gcd (Int.natCast_dvd.mpr (Int.natAbs_dvd_natAbs.mpr (eval_dvd h1)))
      (Int.natCast_dvd.mpr (Int.natAbs_dvd_natAbs.mpr (eval_dvd h2)))
  exact (not_lt_of_ge ((Nat.le_of_dvd gpos hdiv).trans small)) hlarge

theorem gcd_dvd_resultant (F : ℤ[X]) (hdeg : F.natDegree ≠ 0) (b : ℤ) :
    (Int.gcd (F.eval b) (F.derivative.eval b) : ℤ) ∣ F.resultant F.derivative := by
  obtain ⟨A, B, _, _, heq⟩ := exists_mul_add_mul_eq_C_resultant F F.derivative le_rfl le_rfl
    (Or.inl hdeg)
  have h := congrArg (eval b) heq
  simp only [eval_add, eval_mul, eval_C] at h
  rw [← h]
  exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left ..) _) (dvd_mul_of_dvd_left (Int.gcd_dvd_right ..) _)

theorem resultant_ne_zero_of_separable {F : ℤ[X]}
    (hs : (F.map (algebraMap ℤ ℚ)).Separable) : F.resultant F.derivative ≠ 0 := by
  let ι := algebraMap ℤ ℚ
  have hi : Function.Injective ι := FaithfulSMul.algebraMap_injective ℤ ℚ
  have hco : IsCoprime (F.map ι) (F.map ι).derivative := hs
  rw [derivative_map] at hco
  intro hz
  apply ((resultant_eq_zero_iff (f := F.map ι) (g := F.derivative.map ι)).mp ?_).2 hco
  rw [natDegree_map_eq_of_injective hi, natDegree_map_eq_of_injective hi, resultant_map_map, hz, map_zero]

theorem coprime_at_resultant_multiples {F : ℤ[X]} (hdeg : F.natDegree ≠ 0)
    (hlin : F.derivative.eval 0 = 1) {b : ℤ} (hb : F.resultant F.derivative ∣ b) :
    Int.gcd (F.eval b) (F.derivative.eval b) = 1 := by
  let g := Int.gcd (F.eval b) (F.derivative.eval b)
  have hgb : (g : ℤ) ∣ b := (gcd_dvd_resultant F hdeg b).trans hb
  have he : b ∣ F.derivative.eval b - 1 := by
    simpa [hlin] using sub_dvd_eval_sub b 0 F.derivative
  have hg1 := dvd_sub (Int.gcd_dvd_right (F.eval b) (F.derivative.eval b)) (hgb.trans he)
  simpa [g, Int.natCast_dvd] using hg1

end PiPrefix
