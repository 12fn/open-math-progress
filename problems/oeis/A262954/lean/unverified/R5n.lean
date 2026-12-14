import R5m
open OMA.S_oeis_a262954
namespace A262954
namespace Linear
open Finset Sift SplitSieve
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N : ℕ} {A S T d e : Finset ℕ}
variable {x y z u v w t c W : ℝ} {h : Bool}

structure Ready (Y N : ℕ) : Prop where
  base : 0 < Y
  large : 100000*D ≤ Real.log Y
  above : Y ≤ N
  loss : Real.log (200*3^Y) ≤ 0.005*Real.log N

theorem Ready.pos (g : Ready Y N) : 0 < N := g.base.trans_le g.above

theorem Ready.log (g : Ready Y N) : 100000*D ≤ Real.log N :=
  g.large.trans (Real.log_le_log (by exact_mod_cast g.base) (by exact_mod_cast g.above))

theorem Ready.giant (g : Ready Y N) : 3100000 ≤ N := N_large g.pos g.log

theorem eventual : ∃ Y Z, ∀ N ≥ Z, Ready Y N := by
  obtain ⟨Y,hy⟩ := exists_nat_ge (Real.exp (100000*D))
  have hp := (Real.exp_pos _).trans_le hy
  have hl := Real.log_le_log (Real.exp_pos _) hy
  rw [Real.log_exp] at hl
  obtain ⟨Z,hz⟩ := exists_nat_ge (Real.exp (200*Real.log (200*3^Y)))
  refine ⟨Y,Y+Z,fun N hn => ⟨by exact_mod_cast hp,hl,by omega,?_⟩⟩
  have ht := Real.log_le_log (Real.exp_pos _) (hz.trans (by exact_mod_cast
    (show Z ≤ N by omega) : (Z:ℝ) ≤ N))
  rw [Real.log_exp] at ht
  linarith only [ht]

theorem cost_small (g : Ready Y N) :
    100 * costBound Y N (2.084*Real.log N)*B N ≤ Real.exp (2.09*Real.log N) := by
  have hb := B_pos N
  rw [← Real.log_le_log_iff (by have := cost_pos Y N (2.084*Real.log N); positivity)
    (Real.exp_pos _),Real.log_exp,costBound,
    show (100:ℝ) * (2*3^Y*Real.exp (2.084*Real.log N)*B N)*B N =
      200*3^Y*Real.exp (2.084*Real.log N)*B N^2 by ring,
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_exp,Real.log_pow,Nat.cast_ofNat]
  linarith only [g.loss,B_log g.pos g.log]

theorem live_bound (n : ℕ) (g : Ready Y N) (hh : Real.exp (2.09*Real.log N) ≤ H) :
    (H:ℝ) ≤ 100*(live n N H).card*B N := by
  linarith only [linear_lower n H g.base g.large g.above,(cost_small g).trans hh]

theorem live_mass (n : ℕ) (g : Ready Y N) (hh : Real.exp (2.09*Real.log N) ≤ H) :
    20000 ≤ (live n N H).card := by
  have hb := B_pos N
  have ht : 2000000 * B N ≤ Real.exp (2.09*Real.log N) := by
    rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_exp,
      Real.log_mul (by norm_num) hb.ne']
    linarith only [log_huge g.log,B_log g.pos g.log,Real.log_le_sub_one_of_pos
      (by norm_num : (0:ℝ) < 2000000)]
  have he := ht.trans (hh.trans (live_bound n g hh))
  have ha : (20000:ℝ) ≤ (live n N H).card :=
    le_of_mul_le_mul_right (by linarith only [he]) hb
  exact_mod_cast ha


theorem log_737 : Real.log 7.37 ≤ 1.9975 := by
  have h₁ := Real.exp_one_gt_d9
  have ht := Real.log_le_sub_one_of_pos (by positivity : 0 < (7.37:ℝ)/Real.exp 1^2)
  rw [Real.log_div (by norm_num) (by positivity),Real.log_pow,Real.log_exp,Nat.cast_ofNat] at ht
  have he : 7.37/Real.exp 1^2 ≤ 0.9975 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (Real.exp 1 - 2.7182818283)]
  linarith

theorem budget (g₀ : Ready Y N) (hu : Real.log X ≤ 7.37*Real.log N) :
    ∑ p ∈ window N X, g p ≤ 1.998 := by
  rcases le_total X N with h|h
  · rw [window,sdiff_eq_empty_iff_subset.mpr (primes_mono h),sum_empty]; norm_num
  have ht : 0 < Real.log N := by linarith [log_huge g₀.log]
  have hl := ht.trans_le (Real.log_le_log (by exact_mod_cast g₀.pos)
    (by exact_mod_cast h : (N:ℝ) ≤ X))
  have he := Real.log_le_log hl hu
  rw [Real.log_mul (by norm_num) ht.ne'] at he
  have hc : 2*C/Real.log N ≤ 0.00002 := by
    rw [div_le_iff₀ ht]
    have hz := g₀.log
    unfold D at hz; linarith
  rw [window,sum_sdiff_eq_sub (primes_mono h)]
  change R X - R N ≤ _
  linarith only [he,hc,log_737,R_bound g₀.pos ht h]

end
end Linear



end A262954
