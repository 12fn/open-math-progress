import R5l
open OMA.S_oeis_a262954
namespace A262954
namespace Linear
open Finset Sift SplitSieve
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N : ℕ} {A S T d e : Finset ℕ}
variable {x y z u v w t c W : ℝ} {h : Bool}

def remQ (Y N : ℕ) := Real.log N - Real.log Y - 2*C - 1 - (Q N - Q Y)

theorem remQ_neg (hy : 0 < Y) (hn : 0 < N) : remQ Y N ≤ -1 := by
  unfold remQ
  linarith only [(Q_bounds hn).1,(Q_bounds hy).2]

theorem log_diff (hn : 0 < N) : Real.log (N+1:ℕ) ≤ Real.log N + 1 := by
  have h : 0 < (N:ℝ) := by exact_mod_cast hn
  have ht : (0:ℝ) < ↑(N+1) := by positivity
  have he := Real.log_le_sub_one_of_pos (div_pos ht h)
  rw [Real.log_div ht.ne' h.ne'] at he
  have hu : (↑(N+1):ℝ)/N ≤ 2 := by
    rw [div_le_iff₀ h]
    push_cast
    linarith [show (1:ℝ) ≤ N by exact_mod_cast hn]
  linarith

theorem rem_step (hy : 0 < Y) (hn : 0 < N) (hl : 0 < Real.log N) :
    R N + remQ Y N / Real.log N +
      (Real.log (Real.log (N+1:ℕ))-Real.log (Real.log N)) ≤
    R (N+1) + remQ Y (N+1) / Real.log (N+1:ℕ) := by
  have hm : Real.log N ≤ Real.log (N+1:ℕ) :=
    Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast N.le_succ)
  have hp := hl.trans_le hm
  have hv : remQ Y N / Real.log N + (Real.log (N+1:ℕ)/Real.log N - 1) ≤
      remQ Y N / Real.log (N+1:ℕ) + (1-Real.log N / Real.log (N+1:ℕ)) := by
    field_simp
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hm)
      (show remQ Y N + (Real.log (N+1:ℕ)-Real.log N) ≤ 0 by
        linarith only [log_diff hn,remQ_neg hy hn])]
  have he := Real.log_le_sub_one_of_pos (div_pos hp hl)
  rw [Real.log_div hp.ne' hl.ne'] at he
  have hi : R (N+1) + remQ Y (N+1) / Real.log (N+1:ℕ) =
      R N + remQ Y N / Real.log (N+1:ℕ) + (1-Real.log N / Real.log (N+1:ℕ)) := by
    unfold remQ
    field_simp
    linarith only [Q_step N]
  linarith only [hi,hv,he]

theorem R_lower (hy : 0 < Y) (hl : 0 < Real.log Y) (hn : Y ≤ N) :
    Real.log (Real.log N) - Real.log (Real.log Y) - (2*C+1)/Real.log Y ≤ R N - R Y := by
  have hm (t : ℕ) (ht : Y ≤ t) : 0 < Real.log t :=
    hl.trans_le (Real.log_le_log (by exact_mod_cast hy) (by exact_mod_cast ht))
  have h : R Y - (2*C+1)/Real.log Y + (Real.log (Real.log N)-Real.log (Real.log Y)) ≤
      R N + remQ Y N / Real.log N := by
    induction N, hn using Nat.le_induction with
    | base => unfold remQ; exact le_of_eq (by ring)
    | succ t ht ih => linarith only [ih,rem_step hy (hy.trans_le ht) (hm t ht)]
  linarith only [h,div_nonpos_of_nonpos_of_nonneg
    ((remQ_neg hy (hy.trans_le hn)).trans (by norm_num)) (hm N hn).le]

theorem B_ratio_lower (hy : 0 < Y) (hl : 0 < Real.log Y) (hn : Y ≤ N) :
    Real.log (Real.log N) - Real.log (Real.log Y) - (2*C+1)/Real.log Y ≤
      Real.log (B N) - Real.log (B Y) := by
  apply (R_lower hy hl hn).trans
  rw [B_prod,B_prod,Real.log_prod (fun p hp => by linarith [odds_pos hp]),
    Real.log_prod (fun p hp => by linarith [odds_pos hp]),R,R,
    ← sum_sdiff_eq_sub (primes_mono hn),← sum_sdiff_eq_sub (primes_mono hn)]
  exact sum_le_sum fun p hp => (log_odds_range (mem_sdiff.mp hp).1).1


def coeff (Y : ℕ) := Real.exp 0.0005 * Real.log Y / B Y

theorem coeff_pos (hl : 0 < Real.log Y) : 0 < coeff Y :=
  div_pos (by positivity) (B_pos _)

theorem coeff_log (hl : 0 < Real.log Y) (N : ℕ) :
    Real.log (coeff Y*B N) =
      0.0005 + Real.log (Real.log Y) - Real.log (B Y) + Real.log (B N) := by
  rw [Real.log_mul (coeff_pos hl).ne' (B_pos N).ne',coeff,
    Real.log_div (by positivity) (B_pos _).ne',Real.log_mul (by positivity) hl.ne',
    Real.log_exp]

theorem scale_hi (hy : 0 < Y) (hl : 100000*D ≤ Real.log Y) (hn : Y ≤ N) :
    coeff Y*B N ≤ 1.001*Real.log N := by
  have hu : 0 < Real.log Y := by linarith [D_ge]
  have hv := hu.trans_le (Real.log_le_log (by exact_mod_cast hy) (by exact_mod_cast hn : (Y:ℝ) ≤ N))
  have ha : 4*C/Real.log Y ≤ 0.0001 := by
    rw [div_le_iff₀ hu]; unfold D at hl; linarith [C_ge]
  have he : (0.0006:ℝ) ≤ Real.log 1.001 := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (1.001:ℝ)⁻¹)
    rw [Real.log_inv] at ht
    norm_num at ht
    linarith
  rw [← Real.log_le_log_iff (mul_pos (coeff_pos hu) (B_pos _)) (by positivity),
    coeff_log hu,Real.log_mul (by positivity) hv.ne']
  linarith only [ha,he,B_ratio_log hy hu hn]

theorem scale_lo (hy : 0 < Y) (hl : 100000*D ≤ Real.log Y) (hn : Y ≤ N) :
    Real.log (N+1:ℕ) ≤ coeff Y*B N := by
  have hu : 0 < Real.log Y := by linarith [D_ge]
  have hm := Real.log_le_log (by exact_mod_cast hy : (0:ℝ) < Y)
    (by exact_mod_cast hn : (Y:ℝ) ≤ N)
  have hv := hu.trans_le hm
  have ha : (2*C+1)/Real.log Y ≤ 0.0001 := by
    rw [div_le_iff₀ hu]; unfold D at hl; linarith [C_ge]
  have he : Real.log 1.0001 ≤ 0.0001 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.0001)]
  apply le_trans (b:=1.0001*Real.log N)
  · linarith only [log_diff (hy.trans_le hn),hl,D_ge,hm]
  rw [← Real.log_le_log_iff (by positivity) (mul_pos (coeff_pos hu) (B_pos _)),
    coeff_log hu,Real.log_mul (by positivity) hv.ne']
  linarith only [ha,he,B_ratio_lower hy hu hn]

theorem level_ok (hy : 0 < Y) (hl : 100000*D ≤ Real.log Y) (hn : Y ≤ N) :
    52 ≤ level (coeff Y) N (2.084*Real.log N) := by
  have ht : 0 < Real.log Y := by linarith [D_ge]
  have hu := ht.trans_le (Real.log_le_log (by exact_mod_cast hy) (by exact_mod_cast hn : (Y:ℝ) ≤ N))
  rw [level,le_div_iff₀ (B_pos N),le_div_iff₀ (coeff_pos ht)]
  linarith only [scale_hi hy hl hn,hu]

theorem linear_lower (n H : ℕ) (hy : 0 < Y) (hl : 100000*D ≤ Real.log Y) (hn : Y ≤ N) :
    0.02 * (H:ℝ) ≤ ((live n N H).card + costBound Y N (2.084*Real.log N))*B N := by
  have ht : 0 < Real.log Y := by linarith [D_ge]
  exact raw_lower (sieve (paddedPattern n) (coeff_pos ht) hn (fun _ => scale_lo hy hl))
    (coeff_pos ht) (level_ok hy hl hn) H

end
end Linear



end A262954
