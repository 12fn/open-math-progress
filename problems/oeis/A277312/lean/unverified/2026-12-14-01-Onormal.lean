import Osize
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


theorem cohort_normal {ε : ℝ} (he : 0 < ε) :
    Regular fun R p => ∀ k < p^2, k - carmichael k = p →
      let L := Real.log (Real.log p)
      |Real.log ((cohort R p k).card+1:ℝ) - entropyLevel L / 2| ≤ ε * entropyLevel L := by
  let δ := min (1/4) (ε/2)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hu : δ ≤ 1/4 := min_le_left ..
  have hε : 2*δ ≤ ε := by linarith [show δ ≤ ε/2 from min_le_right ..]
  apply ((cohort_regular hδ hu).and ((omega_normal one_pos).and
    (totient_many_upper hδ))).imp
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hg.eventually (eventually_ge_atTop (2/δ)),eventually_ge_atTop 2]
    with R hr hR p hp hs hh k hk hkp
  let L := Real.log (Real.log p)
  have hr0 : 1 ≤ R := by omega
  have hp2 := (level_ge R).trans_lt (scale_prime hs hr0)
  have h1 : (R:ℝ) ≤ L := (mass_compare hr0 hs).1
  have hl : 2 ≤ L := le_trans (by exact_mod_cast hR : (2:ℝ) ≤ R) h1
  have hlog : 2 ≤ δ*Real.log L := by
    rw [mul_comm]
    apply (div_le_iff₀ hδ).mp
    exact hr.trans (Real.log_le_log (by positivity) h1)
  have hL : L ≤ logScale R := by
    have h := scale_le p
    rw [hs] at h
    exact Real.log_le_log (Real.log_pos (by exact_mod_cast (show 1 < p by omega)))
      (Real.log_le_log (by positivity) (Nat.cast_le.mpr (show p ≤ sizeR R by omega)))
  have ht : (k.primeFactors.card:ℝ) ≤ 2*L := by
    unfold L
    linarith only [(abs_le.mp (hh.2.1 k hk hkp)).2]
  have hk1 : 1 < k := by omega
  have ha := cohort_log_lower hu hl hL (hh.1 k hk hkp)
  have hb := cohort_log_upper (R:=R) (p:=p) hk1 hδ hu hl hlog ht (hh.2.2 k hk hkp)
  have hz : 0 ≤ entropyLevel L := mul_nonneg (sq_nonneg _) (Real.log_nonneg (by linarith))
  dsimp only
  change |Real.log ((cohort R p k).card+1:ℝ) - entropyLevel L/2| ≤ ε * entropyLevel L
  rw [abs_le]
  constructor <;> linarith only [ha,hb,mul_le_mul_of_nonneg_right hε hz,mul_nonneg hδ.le hz]
#print axioms cohort_normal
end OMA.A277312
