import LocalNarrow
open Finset OMA.S_oeis_a268298
namespace A268298

lemma local_raw {R : ℕ} {L : ℝ} {S : Finset ℕ} (hr : 0 < R) (hl : 1 ≤ L)
    (hc : ∀ n ∈ S, localCases R L n) :
    (S.card:ℝ) ≤ (R:ℝ)^36*(72*L+1)*(1+Real.log (R^36))*(1+Real.log (R^36)) +
      (18*R^24*((15552*L+1)*R^12)*(1+Real.log (18*R^24))*(1+Real.log (R^12)) +
      (R^24*((72*(L+16)+1)*(15556*L*R^12))*(1+Real.log (R^24)) +
      (72*(L+16)+2)*(5226816*L^2*R^36*(1+Real.log (R^24))^3))) := by
  apply count_split (localShort R L)
    (fun n => localLong R L n ∨ localNarrow R L n ∨ localCluster R L n) hc
  · intro T ht
    simpa only [Nat.cast_pow] using local_count_short hr (by linarith : 0 ≤ L) ht
  intro T ht
  apply count_split (localLong R L) (fun n => localNarrow R L n ∨ localCluster R L n)
    ht (fun _ h => local_long_card hr (by linarith : 0 ≤ L) h)
  intro U hu
  apply count_split (localNarrow R L) (localCluster R L) hu
  · intro V hv
    simpa only [Nat.cast_pow] using local_narrow_card hr hl hv
  intro V hv
  simpa only [Nat.cast_pow] using local_cluster_card hr hl hv

noncomputable def localLog (R : ℕ) := 16+4*Real.log (18*(R:ℝ)^48)

lemma localLog_bound {R : ℕ} (hr : 0<R) : 16 ≤ localLog R := by
  have h1 : (1:ℝ) ≤ R := by exact_mod_cast hr
  have h := Real.log_nonneg (by linarith [one_le_pow₀ h1 (n:=48)] : 1 ≤ 18*(R:ℝ)^48)
  unfold localLog;linarith

