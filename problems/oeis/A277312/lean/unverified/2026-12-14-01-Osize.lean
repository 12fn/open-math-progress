import Ototient
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma cohort_log_upper {R p k : ℕ} (hk : 1 < k) {L δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1/4)
    (hl : 2 ≤ L) (he : 2 ≤ δ*Real.log L) (ht : (k.primeFactors.card:ℝ) ≤ 2*L)
    (ha : (cardFactors k.totient:ℝ) ≤ (1/2+δ)*L^2) :
    Real.log ((cohort R p k).card+1:ℝ) ≤ (1/2+2*δ)*entropyLevel L := by
  have hn : 1 ≤ k.primeFactors.card := card_pos.mpr (Nat.nonempty_primeFactors.mpr hk)
  have hm := cohort_upper R p k (by omega)
  have hh : (cohort R p k).card ≤ k.primeFactors.card ^ cardFactors k.totient :=
    (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)).trans hm
  have h1 : (1:ℝ) ≤ k.primeFactors.card := by exact_mod_cast hn
  have h2 : (cohort R p k).card + 1 ≤ (2:ℝ) * k.primeFactors.card ^ cardFactors k.totient := by
    have h : (↑(cohort R p k).card:ℝ) ≤ (k.primeFactors.card:ℝ)^cardFactors k.totient :=
      by exact_mod_cast hh
    linarith [one_le_pow₀ h1 (n:=cardFactors k.totient)]
  have h0 : (0:ℝ) < k.primeFactors.card := by linarith
  have hl0 : 0 < L := by linarith
  have hb := Real.log_le_log h0 ht
  rw [Real.log_mul (by norm_num) hl0.ne'] at hb
  refine (Real.log_le_log (by positivity) h2).trans ?_
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  have hc := mul_le_mul ha (hb.trans (show Real.log 2 + Real.log L ≤ 1 + Real.log L
    by linarith [Real.log_two_lt_d9])) (Real.log_nonneg h1) (by positivity)
  unfold entropyLevel
  linarith only [hc,mul_le_mul_of_nonneg_right he (sq_nonneg L),
    mul_le_mul_of_nonneg_right hu (sq_nonneg L),Real.log_two_lt_d9,
    pow_le_pow_left₀ (by norm_num) hl 2]

lemma cohort_log_lower {R p k : ℕ} {L δ : ℝ} (hu : δ ≤ 1/4)
    (hl : 2 ≤ L) (hL : L ≤ logScale R)
    (hh : largeClass δ R ≤ (cohort R p k).card) :
    (1/2-δ)*entropyLevel L ≤ Real.log ((cohort R p k).card+1:ℝ) := by
  have h : Real.exp ((1/2-δ)*entropyLevel (logScale R)) <
      (cohort R p k).card+1 := (Nat.lt_floor_add_one _).trans_le
        (add_le_add_left (Nat.cast_le.mpr hh) _)
  rw [← Real.exp_le_exp,Real.exp_log (by positivity)]
  have hl' : 0 < L := by linarith
  refine le_trans (Real.exp_le_exp.mpr ?_) h.le
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  exact mul_le_mul (pow_le_pow_left₀ hl'.le hL 2) (Real.log_le_log hl' hL)
    (Real.log_nonneg (by linarith)) (sq_nonneg _)
#print axioms cohort_log_lower
end OMA.A277312
