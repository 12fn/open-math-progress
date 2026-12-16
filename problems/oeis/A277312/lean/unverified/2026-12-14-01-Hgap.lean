import Hnormal
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma logScale_le {R p : ℕ} (hr : 1 ≤ R) (hs : scale p = R) :
    logScale R ≤ Real.log (Real.log p) + 16 := by
  have h0 := (mass_compare hr hs).2.2
  have hh : Real.log (sizeR R) ≤ Real.exp (2 + mass (Nat.primesLE (sizeR R))) :=
    (OMA.TotientPrimePairs.primeEulerProduct_ge _).trans
      (fee_upper fun q hq => (Nat.mem_primesLE.mp hq).2)
  have hp := (level_ge R).trans_lt (scale_prime hs hr)
  have h1 := scale_le p
  rw [hs] at h1
  have h2 := Real.log_le_log (Real.log_pos (by exact_mod_cast
    (show 1 < sizeR R by omega))) hh
  rw [Real.log_exp] at h2
  unfold logScale
  linarith only [h0,h2]

theorem sharp_upper {ε : ℝ} (he : 0 < ε) :
    Regular fun _ p => ∀ k < p^2, k - carmichael k = p →
      Real.log p - Real.log (k-p:ℕ) ≤
        (1+ε)*Real.log (Real.log p)*Real.log (Real.log (Real.log p)) := by
  let t := ε/7
  have ht : 0 < t := by unfold t; positivity
  apply (high_drop_regular ht).imp
  filter_upwards [eventually_ge_atTop 3,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop ((17+80*t)/t))] with R hr hbig p hp hs hh k hk heq
  have hR : (3:ℝ) ≤ R := by exact_mod_cast hr
  have hR1 : 1 ≤ R := by omega
  have hlog : 1 ≤ Real.log R := (Real.le_log_iff_exp_le (by linarith)).mpr
    (by linarith [Real.exp_one_lt_d9])
  have hbig' := (div_le_iff₀ ht).mp hbig
  have hL := (mass_compare hR1 hs).1
  have hu := logScale_le hR1 hs
  have h2 := (level_ge R).trans_lt (scale_prime hs hR1)
  obtain ⟨hpk,ho,hsq,hn⟩ := witness_shape hp h2.ne' hk heq
  have hl := two_lam_lt (by omega) ho hsq hn
  have hp0 := hp.pos
  have hl' := Real.log_le_log (by positivity : 0 < (p:ℝ)) (Nat.cast_le.mpr hpk.le)
  have h1 : (1+5*t)*logScale R + 1 + t*R ≤ (1+ε)*Real.log (Real.log p) := by
    rw [show ε = 7*t by unfold t; ring]
    linarith only [hbig',mul_le_mul_of_nonneg_left hL ht.le,
      mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 1+5*t)]
  have hz := hh k hk heq
  unfold dropLog at hz
  rw [show k-p = carmichael k by omega]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by linarith : 0 < (R:ℝ)) hL)
    (by have : 0 ≤ Real.log (Real.log p) := (Nat.cast_nonneg _).trans hL
        positivity : 0 ≤ (1+ε)*Real.log (Real.log p)))
  linarith only [hl',hz,hlog,mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ Real.log R)]

theorem gap_normal {ε : ℝ} (he : 0 < ε) :
    Regular fun _ p => ∀ k < p^2, k - carmichael k = p →
      let L := Real.log (Real.log p)
      |(Real.log p - Real.log (k-p:ℕ)) - L*Real.log L| ≤ ε*L*Real.log L := by
  apply ((close_regular he).and (sharp_upper he)).imp_all
  intro R p _ _ hh k hk hk'
  dsimp only
  rw [abs_le]
  constructor <;> linarith only [hh.1 k hk hk',hh.2 k hk hk']
#print axioms gap_normal

end OMA.A277312
