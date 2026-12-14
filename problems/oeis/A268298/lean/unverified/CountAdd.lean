import CountRoute
open Finset OMA.S_oeis_a268298
namespace A268298


lemma tri_raw {R : ℕ} {L : ℝ} {S : Finset ℕ} (hr : 0 < R) (hl : 0 ≤ L)
    (hc : ∀ n ∈ S, triCases R L n) :
    (S.card:ℝ) ≤ (R:ℝ)^24*(72*L+1)*(1+Real.log (R^24))*(1+Real.log (R^24)) +
      (18*R^15*((12*L+1)*R^8)*(1+Real.log (18*R^15))*(1+Real.log (R^6)) +
      (R^15*((72*(L+16)+1)*R^9)*(1+Real.log (R^15)) +
      (72*(L+16)+2)*(1512*L*R^24*(1+Real.log (R^15))^2))) := by
  apply count_split (shortProduct R L)
    (fun n => longGap R L n ∨ narrowRatio R L n ∨ clustered R L n) hc
  · intro T ht
    simpa only [Nat.cast_pow] using count_short_product hr hl ht
  intro T ht
  apply count_split (longGap R L) (fun n => narrowRatio R L n ∨ clustered R L n)
    ht (fun _ h => count_long_gap hr hl h)
  intro U hu
  apply count_split (narrowRatio R L) (clustered R L) hu
  · intro V hv
    simpa only [Nat.cast_pow] using count_ratio hr hl hv
  intro V hv
  simpa only [Nat.cast_pow] using clustered_card hr hl hv

noncomputable def triLog (R : ℕ) := 16+4*Real.log (18*(R:ℝ)^30)

lemma triLog_bound {R : ℕ} (hr : 0<R) : 16 ≤ triLog R := by
  have h1 : (1:ℝ) ≤ R := by exact_mod_cast hr
  have h := Real.log_nonneg (by linarith [one_le_pow₀ h1 (n:=30)] : 1 ≤ 18*(R:ℝ)^30)
  unfold triLog;linarith

