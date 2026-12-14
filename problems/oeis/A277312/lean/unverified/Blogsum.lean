import Bcross
namespace OMA.A277312
open OMA.TotientPrimePairs Finset Filter ArithmeticFunction

lemma value_pos {l : ℕ} (χ : DirichletCharacter ℂ l) {s : ℝ} (hs : 1 < s) :
    0 < ‖value χ s‖ :=
  norm_pos_iff.mpr (χ.LSeries_ne_zero_of_one_lt_re (s:=(s:ℂ)) (by simpa using hs))

lemma value_trivial {l : ℕ} (χ : DirichletCharacter ℂ l) {s : ℝ} (hs : 1 < s) :
    ‖value χ s‖ ≤ 1 + 1/(s-1) := by
  have hh := Real.summable_nat_rpow.mpr (show -s < -1 by linarith)
  refine ((termR_sum χ hs).norm_le_of_bounded hh.hasSum ?_).trans ?_
  · intro i
    rw [termR,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact mul_le_of_le_one_right (by positivity) (χ.norm_le_one _)
  · simpa using tsum_nat_rpow_le (by linarith : -s < -1)

noncomputable def logcoeff (s : ℝ) (n : ℕ) :=
  Λ n / Real.log (n:ℝ) * (n:ℝ)^(-s)

lemma logcoeff_nn (s : ℝ) (n : ℕ) : 0 ≤ logcoeff s n :=
  mul_nonneg (div_nonneg vonMangoldt_nonneg (log_nat_nonneg n)) (by positivity)

lemma log_value {l : ℕ} (χ : DirichletCharacter ℂ l) {s : ℝ} (hs : 1 < s) :
    HasSum (fun n : ℕ => (χ n).re * logcoeff s n) (Real.log ‖value χ s‖) := by
  have hre : 1 < (s:ℂ).re := by simpa using hs
  let f := fun n : ℕ => χ n * (Λ n:ℂ) / (Real.log n:ℂ)
  have hsum : LSeriesSummable f (s:ℂ) := by
    apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hre
    intro n hn
    by_cases hn1 : n = 1
    · simp [f,hn1]
    have hl := Real.log_pos (by exact_mod_cast (show 1 < n by omega) : (1:ℝ) < n)
    rw [show f n = _ from rfl,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg vonMangoldt_nonneg,Real.norm_of_nonneg hl.le,div_le_one hl]
    exact (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)).trans vonMangoldt_le_log
  rw [value,← DirichletCharacter.LSeries_eq_exp_LSeries χ hre,Complex.norm_exp,Real.log_exp]
  refine (Complex.hasSum_re hsum.hasSum).congr_fun ?_
  intro n
  by_cases hn : n = 0
  · simp [hn,logcoeff]
  rw [LSeries.term_of_ne_zero hn]
  have h : f n / (n:ℂ)^(s:ℂ) = χ n * (logcoeff s n:ℂ) := by
    unfold f logcoeff
    rw [Real.rpow_neg (Nat.cast_nonneg n),← Complex.ofReal_natCast (n:=n),
      ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
    push_cast
    ring
  rw [h,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

lemma log_positive_pair {l k : ℕ} (χ : DirichletCharacter ℂ l) (ψ : DirichletCharacter ℂ k)
    {s : ℝ} (hs : 1 < s) :
    0 ≤ Real.log ‖value (1 : DirichletCharacter ℂ 1) s‖ + Real.log ‖value χ s‖ +
      Real.log ‖value ψ s‖ +
      (Real.log ‖value (cross χ ψ) s‖ + Real.log ‖value (cross χ (ψ⁻¹)) s‖)/2 := by
  have h := (((log_value (1 : DirichletCharacter ℂ 1) hs).add (log_value χ hs)).add
    (log_value ψ hs)).add (((log_value (cross χ ψ) hs).add
      (log_value (cross χ (ψ⁻¹)) hs)).div_const 2)
  apply HasSum.nonneg _ h
  intro n
  rw [MulChar.one_apply (isUnit_of_subsingleton _),Complex.one_re]
  linarith only [mul_nonneg (cross_positive χ ψ n) (logcoeff_nn s n)]

#print axioms log_positive_pair
