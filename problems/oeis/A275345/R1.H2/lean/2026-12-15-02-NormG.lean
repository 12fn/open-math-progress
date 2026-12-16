import FactG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

variable {p K : ℕ} [Fact p.Prime]

def rawNorm (p K : ℕ) (z : ℤ) : ℝ := (padicNorm p (z : ℚ) : ℝ)^K

lemma raw_nonneg (p K : ℕ) (z : ℤ) : 0 ≤ rawNorm p K z :=
  pow_nonneg (by exact_mod_cast padicNorm.nonneg (p := p) (z : ℚ)) K

lemma raw_ultra (K : ℕ) : IsNonarchimedean (rawNorm p K) := by
  intro x y
  unfold rawNorm
  rw [Int.cast_add]
  have h := padicNorm.nonarchimedean (p := p) (q := (x : ℚ)) (r := (y : ℚ))
  rcases le_max_iff.mp h with ht|ht
  · exact le_max_of_le_left (pow_le_pow_left₀
      (by exact_mod_cast padicNorm.nonneg _) (by exact_mod_cast ht) _)
  · exact le_max_of_le_right (pow_le_pow_left₀
      (by exact_mod_cast padicNorm.nonneg _) (by exact_mod_cast ht) _)

def localNorm (p K : ℕ) [Fact p.Prime] (hK : 0 < K) : AbsoluteValue ℤ ℝ where
  toFun := rawNorm p K
  map_mul' x y := by simp [rawNorm,padicNorm.mul,mul_pow]
  nonneg' := raw_nonneg p K
  eq_zero' x := by
    simp only [rawNorm,pow_eq_zero_iff hK.ne',Rat.cast_eq_zero]
    exact ⟨fun h => Int.cast_eq_zero.mp (padicNorm.zero_of_padicNorm_eq_zero h),
      fun h => by rw [h,Int.cast_zero,padicNorm.zero]⟩
  add_le' x y := (raw_ultra K x y).trans
    (max_le (le_add_of_nonneg_right (raw_nonneg _ _ _)) (le_add_of_nonneg_left (raw_nonneg _ _ _)))

lemma local_ultra (hK : 0 < K) : IsNonarchimedean (localNorm p K hK) := raw_ultra K

lemma local_le_one (hK : 0 < K) (x : ℤ) : localNorm p K hK x ≤ 1 := by
  change (padicNorm p (x : ℚ) : ℝ)^K ≤ 1
  exact pow_le_one₀ (by exact_mod_cast padicNorm.nonneg _)
    (by exact_mod_cast padicNorm.of_int (p := p) x)

lemma local_formula (hK : 0 < K) {x : ℤ} (hx : x ≠ 0) :
    localNorm p K hK x = (1/(p : ℝ))^(K*padicValInt p x) := by
  change (padicNorm p (x : ℚ) : ℝ)^K = _
  rw [padicNorm.eq_zpow_of_nonzero (Int.cast_ne_zero.mpr hx), padicValRat.of_int,
    zpow_neg,zpow_natCast,Rat.cast_inv,Rat.cast_pow,Rat.cast_natCast,one_div,inv_pow,
    inv_pow,← pow_mul,mul_comm]

end
end Granvik
