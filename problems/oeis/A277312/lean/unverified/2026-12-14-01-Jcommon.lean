import Jfriends
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma neighbors_regular_aux :
    Regular fun R p => ∀ k < p^2, k - carmichael k = p →
      (R:ℝ)^2/4 ≤ ((carmichael k).primeFactors.card:ℝ) →
      k ≤ peers R * carmichael k →
      ∀ S ⊆ k.primeFactors, S.card = R/1000 →
      peers R ≤ (neighbors (peers R) p k S).card := by
  refine ⟨earlyMarks,early_light,?_⟩
  filter_upwards [eventually_ge_atTop 1] with R hr p hp hs Y hY hy hout k hk he hw hb S hS hc
  have h2 := (level_ge R).trans_lt (scale_prime hs hr)
  obtain ⟨hpk,ho,hsq,hn⟩ := witness_shape hp h2.ne' hk he
  have hlt := two_lam_lt (by omega) ho hsq hn
  exact many_neighbors hp hk he hsq (by omega : k ≤ Y) hS hc hw hb hout

lemma peers_scale :
    Regular fun R p => ∀ k < p^2, k - carmichael k = p → k ≤ peers R * carmichael k := by
  apply (sharp_upper one_pos).imp
  filter_upwards [eventually_ge_atTop 20,log_error (c:=1/1000) (by norm_num) 41,
    cutoff_size] with R hr hu hx p hp hs hh k hk he
  have h1 : 1 ≤ R := by omega
  have hp2 := (level_ge R).trans_lt (scale_prime hs h1)
  have hg := gap_loss_upper hp hp2 hk he
  have hk0 : 0 < k := by have := hp.pos; omega
  have hl := lam_pos hk0
  have hb := peers_pos R
  have hr' : (20:ℝ) ≤ R := by exact_mod_cast hr
  have hlog := log_nat_nonneg R
  obtain ⟨hL,hL'⟩ := hx p hs
  have hL0 : 0 < Real.log (Real.log p) := by linarith
  have hlogL := Real.log_le_log hL0 hL'
  rw [Real.log_mul (by norm_num) (by positivity)] at hlogL
  have hle : Real.log (Real.log (Real.log p)) ≤ Real.log R+4 :=
    by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<5 by norm_num)]
  have hb1 := mul_le_mul hL' hle (Real.log_nonneg (by linarith)) (by positivity)
  have hb2 := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) R)
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul,← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  unfold dropLog at hg
  linarith only [hg,hh k hk he,hb1,hb2,(log_peers hr).1,hr']

theorem neighbors_regular :
    Regular fun R p => ∀ k < p^2, k - carmichael k = p →
      ∀ S ⊆ k.primeFactors, S.card = R/1000 →
        peers R ≤ (neighbors (peers R) p k S).card := by
  apply (neighbors_regular_aux.and
    (peers_scale.and (gap_many_primes (ε:=1/4) (by norm_num)))).imp
  filter_upwards [eventually_ge_atTop 1] with R hr p hp hs hh k hk he
  refine hh.1 k hk he ?_ (hh.2.1 k hk he)
  have h2 := (level_ge R).trans_lt (scale_prime hs hr)
  obtain ⟨hpk,ho,hsq,hn⟩ := witness_shape hp h2.ne' hk he
  have hlt := two_lam_lt (by omega) ho hsq hn
  have hw := hh.2.2 k hk he
  rw [show k-p = carmichael k by omega] at hw
  linarith only [hw,pow_le_pow_left₀ (Nat.cast_nonneg _) (mass_compare hr hs).1 2]
#print axioms neighbors_regular

end OMA.A277312
