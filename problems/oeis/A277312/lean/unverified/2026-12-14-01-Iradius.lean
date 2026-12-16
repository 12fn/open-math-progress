import Icombine
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


theorem gap_many_primes {ε : ℝ} (he : 0 < ε) :
    Regular fun _ p => ∀ k < p^2, k - carmichael k = p →
      (1/2-ε)*(Real.log (Real.log p))^2 ≤ ((k-p).primeFactors.card:ℝ) := by
  let t := min (1/2) (ε/5)
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1/2 := min_le_left ..
  have ht2 : 5*t ≤ ε := by linarith [show t ≤ ε/5 from min_le_right ..]
  obtain ⟨C,hC,h⟩ := trusted_moment ht (by linarith)
  apply (h.and ((omega_normal one_pos).and (sharp_upper one_pos))).imp
  filter_upwards [log_error (c:=t^2/2) (by positivity) (C+2),cutoff_size,
    log_error (c:=t/2) (by positivity) 21,eventually_ge_atTop 14]
    with R hE hsize he' hr p hp hs hh k hk hkp
  let L := Real.log (Real.log p)
  have hr' : (14:ℝ) ≤ R := by exact_mod_cast hr
  obtain ⟨hl,hu⟩ := hsize p hs
  have hL : 14 ≤ L := hr'.trans hl
  have hL0 : 0 < L := by linarith
  have hR := log_nat_nonneg R
  have h1 : 1 ≤ R := by omega
  have hp2 := (level_ge R).trans_lt (scale_prime hs h1)
  obtain ⟨hpk,ho,hsq,hn⟩ := witness_shape hp hp2.ne' hk hkp
  have hlt := two_lam_lt (by omega) ho hsq hn
  have hω : (k.primeFactors.card:ℝ) ≤ 2*L := by
    unfold L
    linarith only [(abs_le.mp (hh.2.1 k hk hkp)).2]
  have hZ := rank_calc ht (by linarith) hC hL (mass_compare h1 hs).2.1
    (mass_compare h1 hs).2.2 (show 0 ≤ 10*Real.log R + 1 by positivity)
    (by linarith only [hE,mul_le_mul_of_nonneg_left hl (sq_nonneg t)]) (hh.1 k hk hkp)
  have hlog : Real.log L ≤ Real.log R + 4 := by
    have hu' := Real.log_le_log hL0 hu
    rw [Real.log_mul (by norm_num) (by positivity)] at hu'
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 5 by norm_num)]
  have htl : 20 ≤ t*L := by
    linarith only [he',hR,mul_le_mul_of_nonneg_left hl ht.le]
  have hdrop : dropLog k ≤ (t/2)*L^2 := by
    have h2 : 2*Real.log L + 1 ≤ (t/2)*L := by
      linarith only [hlog,he',hR,mul_le_mul_of_nonneg_left hl ht.le]
    have h3 : Real.log p - Real.log (k-p:ℕ) ≤ (1+1)*L*Real.log L := hh.2.2 k hk hkp
    linarith only [mul_le_mul_of_nonneg_right h2 hL0.le,h3,hL,gap_loss_upper hp hp2 hk hkp]
  rw [show k-p = carmichael k by omega]
  refine le_trans (mul_le_mul_of_nonneg_right (sub_le_sub le_rfl ht2)
    (sq_nonneg L)) (merge_calc ht ht1 hL htl hZ (trusted_sum ht.le ht1 hω)
      (merge_loss hsq ho) hdrop)
#print axioms gap_many_primes

end OMA.A277312
