import CountAdd
open Finset OMA.S_oeis_a268298
namespace A268298


lemma tri_estimate {R : ℕ} {S : Finset ℕ} (hr : 0 < R)
    (hc : ∀ n ∈ S, triCases R (triLog R) n) :
    (S.card:ℝ) ≤ 220000*(R:ℝ)^24*(triLog R)^4 := by
  let r := (R:ℝ)
  let L := triLog R
  have hr1 : 1 ≤ r := by unfold r;exact_mod_cast hr
  have hr0 : 0 < r := by linarith
  have hL : 16 ≤ L := triLog_bound hr
  have hl : 0 ≤ L := by linarith
  have hlog (i : ℕ) (hi : i ≤ 30) : 0 ≤ Real.log (r^i) ∧ 1+Real.log (r^i) ≤ L := by
    have h1 := Real.log_nonneg (one_le_pow₀ hr1 (n:=i))
    have h2 := Real.log_le_log (by positivity : 0<r^i) ((pow_le_pow_right₀ hr1 hi).trans
      (by linarith [one_le_pow₀ hr1 (n:=30)] : r^30 ≤ 18*r^30))
    exact ⟨h1,by change 1+Real.log (r^i) ≤ 16+4*Real.log (18*r^30);linarith⟩
  obtain ⟨ha,ha'⟩ := hlog 24 (by decide)
  obtain ⟨hb,hb'⟩ := hlog 15 (by decide)
  obtain ⟨hd,hd'⟩ := hlog 6 (by decide)
  have he := Real.log_nonneg (by linarith [one_le_pow₀ hr1 (n:=15)] : 1 ≤ 18*r^15)
  have he' : 1+Real.log (18*r^15) ≤ L := by
    have hh : Real.log (18*r^15) ≤ Real.log (18*r^30) := by gcongr;norm_num
    change _ ≤ 16+4*Real.log (18*r^30)
    linarith
  have h1 : 72*L+1 ≤ 73*L := by linarith
  have h2 : 12*L+1 ≤ 13*L := by linarith
  have h3 : 72*(L+16)+1 ≤ 145*L := by linarith
  have h4 : 72*(L+16)+2 ≤ 145*L := by linarith
  apply (tri_raw hr hl hc).trans
  change r^24*(72*L+1)*(1+Real.log (r^24))*(1+Real.log (r^24)) +
    (18*r^15*((12*L+1)*r^8)*(1+Real.log (18*r^15))*(1+Real.log (r^6)) +
    (r^15*((72*(L+16)+1)*r^9)*(1+Real.log (r^15)) +
    (72*(L+16)+2)*(1512*L*r^24*(1+Real.log (r^15))^2))) ≤ 220000*r^24*L^4
  calc
    _ ≤ r^24*(73*L)*L*L + (18*r^15*(13*L*r^9)*L*L +
        (r^15*(145*L*r^9)*L+(145*L)*(1512*L*r^24*L^2))) := by
      gcongr; first | assumption | norm_num
    _ = r^24*(307*L^3+145*L^2+219240*L^4) := by ring
    _ ≤ _ := by
      rw [mul_assoc,mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h1' : 1 ≤ L := by linarith
      linarith only [pow_le_pow_right₀ h1' (by decide : 2≤4),
        pow_le_pow_right₀ h1' (by decide : 3≤4),show 0 ≤ L^4 by positivity]

