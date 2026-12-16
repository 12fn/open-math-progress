import Mblocks
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


noncomputable def entropyLevel (L : ℝ) := L^2 * Real.log L
noncomputable def largeClass (ε : ℝ) (R : ℕ) :=
  ⌊Real.exp ((1/2-ε)*entropyLevel (logScale R))⌋₊
noncomputable def denseGap (ε : ℝ) (R Y : ℕ) :=
  (Icc 1 Y).filter fun d : ℕ =>
    (1/2-ε/2)*(logScale R)^2 ≤ (d.primeFactors.card:ℝ)

lemma rank_size_bound {R : ℕ} (hx : 1 ≤ Real.log (sizeR R)) :
    primeRank (sizeR R) ≤ logScale R + 7 := by
  have h : 2 ≤ sizeR R :=
    (level_ge R).trans (Nat.le_self_pow (by unfold exponentR; omega) _)
  unfold primeRank mass logScale
  linarith [prime_mass_upper h,log_add_le hx]

lemma record_slack {L R P t ε : ℝ} (hr : 20 ≤ R) (hl : R ≤ L) (hp : P ≤ L+7)
    (ht : t ≤ R^2/100) (he : ε ≤ 1/4) (hm : 20 ≤ ε * Real.log L) :
    10*R + 5*t + (1/2-ε)*entropyLevel L ≤
    (1/2-ε/2)*L^2*Real.log (1+L) - L*P := by
  have hl0 : 0 < L := by linarith
  have hc := Real.log_le_log hl0 (le_add_of_nonneg_left zero_le_one)
  have ha := mul_le_mul_of_nonneg_left hc
    (mul_nonneg (show 0 ≤ 1/2-ε/2 by linarith) (sq_nonneg L))
  have hb := mul_le_mul_of_nonneg_right hm (sq_nonneg L)
  have hd := mul_le_mul_of_nonneg_left hp hl0.le
  have hh := pow_le_pow_left₀ (by linarith) hl 2
  unfold entropyLevel
  linarith only [ha,hb,hd,hh,ht,hl,sq_nonneg L,mul_le_mul_of_nonneg_right
    (hr.trans hl) hl0.le]

lemma denseGap_count {ε : ℝ} (he : ε ≤ 1/4) {R Y : ℕ} (hr : 20 ≤ R)
    (hy : Y ≤ sizeR R) (hx : 1 ≤ Real.log (sizeR R)) (hm : 20 ≤ ε * Real.log (logScale R)) :
    Real.exp (10*R) * ((peers R:ℝ)^5 * (largeClass ε R:ℝ)) *
      (denseGap ε R Y).card ≤ Y := by
  have hp := (rank_mono hy).trans (rank_size_bound hx)
  have hl := le_logScale R
  have hl0 := (Nat.cast_nonneg (α:=ℝ) R).trans hl
  have hs := record_slack (by exact_mod_cast hr : (20:ℝ) ≤ R) hl hp (log_peers hr).2 he hm
  have hh := high_omega_count (S:=denseGap ε R Y) (X:=Y)
    (filter_subset _ _) hl0 (H:=(1/2-ε/2)*(logScale R)^2) (fun _ h => (mem_filter.mp h).2)
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) hh
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Nat.floor_le (Real.exp_pos ((1/2-ε)*entropyLevel (logScale R))).le)
    (pow_nonneg (Nat.cast_nonneg _) 5)) (Real.exp_pos _).le) ?_
  have hb := peers_pos R
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_exp,Real.log_exp]
  push_cast
  linarith only [hs]
#print axioms denseGap_count
end OMA.A277312
