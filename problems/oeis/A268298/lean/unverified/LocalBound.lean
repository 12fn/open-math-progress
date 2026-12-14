import LocalRaw
open Finset OMA.S_oeis_a268298
namespace A268298

lemma local_estimate {R : ℕ} {S : Finset ℕ} (hr : 0 < R)
    (hc : ∀ n ∈ S, localCases R (localLog R) n) :
    (S.card:ℝ) ≤ 800000000*(R:ℝ)^36*(localLog R)^6 := by
  let r := (R:ℝ)
  let L := localLog R
  have hr1 : 1 ≤ r := by unfold r;exact_mod_cast hr
  have hr0 : 0 < r := by linarith
  have hL : 16 ≤ L := localLog_bound hr
  have hl : 0 ≤ L := by linarith
  have hlog (i : ℕ) (hi : i ≤ 48) : 0 ≤ Real.log (r^i) ∧ 1+Real.log (r^i) ≤ L := by
    have h1 := Real.log_nonneg (one_le_pow₀ hr1 (n:=i))
    have h2 := Real.log_le_log (by positivity : 0<r^i) ((pow_le_pow_right₀ hr1 hi).trans
      (by linarith [one_le_pow₀ hr1 (n:=48)] : r^48 ≤ 18*r^48))
    exact ⟨h1,by change 1+Real.log (r^i) ≤ 16+4*Real.log (18*r^48);linarith⟩
  obtain ⟨ha,ha'⟩ := hlog 36 (by decide)
  obtain ⟨hb,hb'⟩ := hlog 24 (by decide)
  obtain ⟨hd,hd'⟩ := hlog 12 (by decide)
  have he := Real.log_nonneg (by linarith [one_le_pow₀ hr1 (n:=24)] : 1 ≤ 18*r^24)
  have he' : 1+Real.log (18*r^24) ≤ L := by
    have hh : Real.log (18*r^24) ≤ Real.log (18*r^48) := by gcongr;norm_num
    change _ ≤ 16+4*Real.log (18*r^48)
    linarith
  have h1 : 72*L+1 ≤ 73*L := by linarith
  have h2 : 15552*L+1 ≤ 15553*L := by linarith
  have h3 : 72*(L+16)+1 ≤ 145*L := by linarith
  have h4 : 72*(L+16)+2 ≤ 145*L := by linarith
  apply (local_raw hr (by linarith : 1 ≤ L) hc).trans
  change r^36*(72*L+1)*(1+Real.log (r^36))*(1+Real.log (r^36)) +
    (18*r^24*((15552*L+1)*r^12)*(1+Real.log (18*r^24))*(1+Real.log (r^12)) +
    (r^24*((72*(L+16)+1)*(15556*L*r^12))*(1+Real.log (r^24)) +
    (72*(L+16)+2)*(5226816*L^2*r^36*(1+Real.log (r^24))^3))) ≤ 800000000*r^36*L^6
  calc
    _ ≤ r^36*(73*L)*L*L + (18*r^24*(15553*L*r^12)*L*L +
        (r^24*(145*L*(15556*L*r^12))*L+(145*L)*(5226816*L^2*r^36*L^3))) := by
      gcongr
    _ = r^36*(2535647*L^3+757888320*L^6) := by ring
    _ ≤ _ := by
      rw [mul_assoc,mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h1' : 1 ≤ L := by linarith
      linarith only [pow_le_pow_right₀ h1' (by decide : 3≤6),show 0 ≤ L^6 by positivity]
