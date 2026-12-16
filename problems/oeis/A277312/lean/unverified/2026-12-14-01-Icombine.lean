import Ilcm
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma rank_calc {t C L M E Z : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hc : 0 ≤ C) (hl : 14 ≤ L) (hm : L-2 ≤ M) (hm' : M ≤ L+14) (he : 0 ≤ E)
    (he' : 2*(E+C+1) ≤ t^2*L)
    (hz : (t-t^2)*(M^2/2-C*M) ≤ t*Z + E*M) :
    (1/2-2*t)*L^2 ≤ Z := by
  have h0 : 0 ≤ L := by linarith
  have h1 : 0 ≤ t-t^2 := by nlinarith
  have h2 : t-t^2 ≤ 1 := by nlinarith [sq_nonneg t]
  have ha : L^2/2-2*L ≤ M^2/2 := by nlinarith
  have hb : (t-t^2)*(2*L+C*M) ≤ 2*L+C*(2*L) := by
    refine le_trans (mul_le_of_le_one_left (by have : 0 ≤ M := (by linarith); positivity) h2) ?_
    linarith only [mul_le_mul_of_nonneg_left (by linarith : M ≤ 2*L) hc]
  apply le_of_mul_le_mul_left _ ht
  linarith only [hz,hb,mul_le_mul_of_nonneg_left ha h1,
    mul_le_mul_of_nonneg_right he' h0,mul_le_mul_of_nonneg_left (by linarith : M ≤ 2*L) he,
    show 0 ≤ t^2*L^2 by positivity]

lemma merge_calc {t L Z N W E : ℝ} (ht : 0 < t) (ht1 : t ≤ 1/2)
    (hl : 14 ≤ L) (htl : 20 ≤ t*L)
    (hz : (1/2-2*t)*L^2 ≤ Z) (hn : (1-2*t)*Z ≤ N + 20*L)
    (hw : N * Real.log 2 ≤ W * Real.log 2 + E)
    (he : E ≤ (t/2)*L^2) :
    (1/2-5*t)*L^2 ≤ W := by
  have hl0 : 0 ≤ L := by linarith
  have h1 : (1/2-4*t)*L^2 ≤ N := by
    linarith only [mul_le_mul_of_nonneg_left hz (by linarith : 0 ≤ 1-2*t),hn,
      mul_le_mul_of_nonneg_right htl hl0,show 0 ≤ t^2*L^2 by positivity]
  have h2 : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  apply le_of_mul_le_mul_right _ (by linarith : 0 < Real.log 2)
  linarith only [mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ Real.log 2),hw,he,
    mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ t*L^2)]

lemma trusted_sum {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    {k : ℕ} {L : ℝ} (hk : (k.primeFactors.card:ℝ) ≤ 2*L) :
    (1-2*t)*(∑ q ∈ k.primeFactors, trusted t q) ≤
      (∑ q ∈ k.primeFactors, ((q-1).primeFactors.card:ℝ)) + 20*L := by
  rw [mul_sum]
  refine (sum_le_sum fun q hq =>
    trusted_shift ht ht' (Nat.prime_of_mem_primeFactors hq)).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  linarith only [hk]

lemma gap_loss_upper {k p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hk : k < p^2) (he : k - carmichael k = p) :
    dropLog k ≤ Real.log p - Real.log (k-p:ℕ) + 1 := by
  obtain ⟨hpk,ho,hs,hn⟩ := witness_shape hp hp2.ne' hk he
  have h1 := two_lam_lt (by omega) ho hs hn
  have h2 : k ≤ 2*p := by omega
  have hp0 := hp.pos
  have h0 : 0 < k := by omega
  have hl := Real.log_le_log (by positivity) (Nat.cast_le (α:=ℝ) |>.mpr h2)
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)] at hl
  rw [dropLog,show k-p = carmichael k by omega]
  linarith [Real.log_two_lt_d9]
#print axioms merge_calc

end OMA.A277312
