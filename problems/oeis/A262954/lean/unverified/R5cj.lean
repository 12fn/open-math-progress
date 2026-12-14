import R5ci
open OMA.S_oeis_a262954
namespace A262954
namespace LastPair
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate factors)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N U V s t L : ℕ} {S T d e : Finset ℕ}
variable {x y z u v : ℝ}
open Moments (seen)
open Rows5 (chain)
set_option exponentiation.threshold 4096

open Progressions (initial reach Can)
open Formula (Fence OK poly keep)
open Straight (w)
open Covariance (aggregate dev sign)
variable {G : Finset (Finset ℕ)} {A : ℝ} {b₀ : ℕ → ℝ}

variable {E : Finset (Finset ℕ)} {h : Bool} {f : ℕ → ℝ}

theorem mix_total (h : Setup Y r) (ha : Limit false r 418 0.23 G)
    (hb : Limit true r 208 1.57 E) (n H : ℕ) :
    Formula.total (mix G E r) n H (fun _ => 1) ≤ (clean n (bridge r) H).card := by
  have he : Formula.total (mix G E r) n H (fun _ => 1) =
      Formula.total G n H (fun _ => 1) - Formula.total E n H
      (fun i => uses n i (pool (startAt r) (bridge r))) := by
    simp only [Formula.total,mix_value ha hb,mul_one,sum_sub_distrib,uses]
  rw [he,sub_le_iff_le_add]
  apply (poly_lower ha n H).trans
  apply (card_step h.end_le n H).trans
  exact add_le_add le_rfl (Formula.Fence.total hb (fun i =>
    uses_nn n i (pool (startAt r) (bridge r))) n H)

theorem Setup.mid_square (h : Setup Y r) : B (bridge r)^2 ≤ r := by
  have ht := B_log (h.pos.trans_le (h.begin_le.trans h.end_le)) (h.lowerLog.trans
    (Real.log_le_log (by exact_mod_cast h.pos.trans_le h.le) (by exact_mod_cast h.sizes)))
  have hb := B_pos (bridge r)
  rw [← Real.log_le_log_iff (pow_pos hb 2) (by exact_mod_cast h.rpos),
    Real.log_pow,Nat.cast_ofNat]
  rw [show Real.log (bridge r) = 210*Real.log r by rw [bridge,Nat.cast_pow,
    Real.log_pow,Nat.cast_ofNat]] at ht
  linarith only [ht,h.rlog]

theorem Setup.mid_B (h : Setup Y r) : B (startAt r) ≤ B (bridge r) := by
  rw [B_prod,B_prod]
  exact prod_le_prod_of_subset_of_one_le (primes_mono h.end_le)
    (fun p hp => by linarith [odds_pos hp]) (fun p hp _ => by linarith [odds_pos hp])

theorem Setup.mix_negligible (h : Setup Y r) (n : ℕ) :
    (r:ℝ)^206*B (bridge r) ≤
      0.001*↑(r^209:ℕ)*volume n (startAt r) := by
  have hr : (0:ℝ) < r := by exact_mod_cast h.rpos
  have he : 1 ≤ (0.001:ℝ)*r^2 := by
    have hl : (1000:ℝ) ≤ r := by exact_mod_cast (show 1000 ≤ r by have := h.huge; omega)
    nlinarith only [hl]
  have hb : B (bridge r)*B (startAt r) ≤ r :=
    (mul_le_mul_of_nonneg_left h.mid_B (B_pos _).le).trans (by rw [← sq]; exact h.mid_square)
  apply le_of_mul_le_mul_right _ (B_pos (startAt r))
  rw [mul_assoc,Nat.cast_pow,mul_assoc (0.001*(r:ℝ)^209)]
  apply (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ (r:ℝ)^206)).trans
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (volume_lower n (startAt r)))
  rw [← pow_succ,show (209:ℕ) = 207+2 by rfl,pow_add (r:ℝ) 207 2,mul_left_comm]
  exact le_mul_of_one_le_right (by positivity) he

def Shortfall (G : Finset (Finset ℕ)) (r n : ℕ) :=
  0.009*↑(r^209:ℕ)*volume n (startAt r) ≤ aggregate G sign (r^209) n

theorem residual_size (h : Setup Y r) (ha : Limit false r 418 0.23 G)
    (hb : Limit true r 208 1.57 E) (hw : base r ≤ n)
    (hh : ¬Heavy n r) (hs : ¬Shortfall (band (mix G E r) r) r n) :
    0.01*↑(r^209:ℕ)*volume n (startAt r) ≤ (lastSet n r).card := by
  let S := mix G E r
  have hc := mix_ok h ha hb
  let T := S.filter fun d => ¬ r^206 < modulus d
  have ht : OK (bridge r) ((r:ℝ)^206) T := by
    intro d hd
    obtain ⟨hd,hl⟩ := mem_filter.mp hd
    exact ⟨(hc _ hd).1,by exact_mod_cast le_of_not_gt hl⟩
  have he := (agg_small ht hw (by positivity)).trans (h.mix_negligible n)
  have hi : aggregate S sign (r^209) n =
      aggregate (band S r) sign (r^209) n + aggregate T sign (r^209) n :=
    (sum_filter_add_sum_filter_not S (fun d => r^206 < modulus d)
      (fun d => sign d*dev (r^209) d n)).symm
  rw [agg_eq hc hw] at hi
  have hv := mul_le_mul_of_nonneg_left (mix_rate ha hb hh)
    (Nat.cast_nonneg (α:=ℝ) (r^209))
  unfold Shortfall at hs
  unfold lastSet
  unfold S at hi
  linarith only [he,hi,hv,hs,mix_total h ha hb n (r^209)]

end
end LastPair


end A262954
