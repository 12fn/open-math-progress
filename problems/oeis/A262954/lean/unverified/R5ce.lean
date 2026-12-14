import R5cd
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

def lowerEnd (r : ℕ) := r^200

structure Setup (Y r : ℕ) : Prop where
  pos : 0 < Y
  large : 100000*D ≤ Real.log Y
  order : Y ≤ r
  huge : 1000000 ≤ r
  fits : initial Y ≤ r

theorem setup_exists : ∃ Y r, Setup Y r := by
  obtain ⟨Y,r,h⟩ := Calibrated.strong_start
  exact ⟨Y,r,h.base,h.large,h.ge,by have := Rows5.big h; omega,h.enough⟩

theorem Setup.mono (h : Setup Y r) (hr : r ≤ s) : Setup Y s :=
  ⟨h.pos,h.large,h.order.trans hr,h.huge.trans hr,h.fits.trans (by exact_mod_cast hr)⟩

theorem Setup.rpos (h : Setup Y r) : 0 < r := h.pos.trans_le h.order

theorem Setup.le (h : Setup Y r) : Y ≤ lowerEnd r :=
  h.order.trans (Nat.le_self_pow (by decide : (200:ℕ) ≠ 0) r)

theorem Setup.sizes (h : Setup Y r) : lowerEnd r ≤ bridge r :=
  Nat.pow_le_pow_right h.rpos (by decide : 200 ≤ 210)

theorem Setup.lowerLog (h : Setup Y r) : 100000*D ≤ Real.log (lowerEnd r) :=
  h.large.trans (Real.log_le_log (by exact_mod_cast h.pos) (by exact_mod_cast h.le))

theorem Setup.rlog (h : Setup Y r) : 0 < Real.log (r:ℝ) :=
  Real.log_pos (by exact_mod_cast (show 1 < r by have := h.huge; omega))

theorem Setup.square (h : Setup Y r) : B (lowerEnd r)^2 ≤ r := by
  have ht := B_log (h.pos.trans_le h.le) h.lowerLog
  have hb := B_pos (lowerEnd r)
  rw [← Real.log_le_log_iff (pow_pos hb 2) (by exact_mod_cast h.rpos),
    Real.log_pow,Nat.cast_ofNat]
  rw [show Real.log (lowerEnd r) = 200*Real.log r by rw [lowerEnd,Nat.cast_pow,
    Real.log_pow,Nat.cast_ofNat]] at ht
  linarith only [ht,h.rlog]

theorem Setup.space (h : Setup Y r) : LastPair.space Y (lowerEnd r) ≤ (r:ℝ)^418 := by
  have hl : Real.exp (2.084*Real.log (lowerEnd r)) ≤ (r:ℝ)^417 := by
    rw [lowerEnd,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
    apply le_trans _ (show Real.exp (417*Real.log r) = (r:ℝ)^417 by
      rw [show (417:ℝ) = ((417:ℕ):ℝ) by norm_num,Real.exp_nat_mul,
        Real.exp_log (by exact_mod_cast h.rpos)]).le
    exact Real.exp_le_exp.mpr (by linarith only [h.rlog])
  rw [LastPair.space,reach,pow_succ' (r:ℝ) 417]
  exact mul_le_mul h.fits hl (Real.exp_pos _).le (Nat.cast_nonneg _)

theorem Setup.budget (h : Setup Y r) :
    ∑ p ∈ pool (lowerEnd r) (bridge r), g p ≤ 0.051 := by
  apply LastPair.budget (h.pos.trans_le h.le) h.lowerLog (by norm_num : (0:ℝ) < 1.05)
    (by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.05)]) (by norm_num)
  rw [bridge,lowerEnd,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow]
  push_cast; exact le_of_eq (by ring)

theorem Setup.negligible (h : Setup Y r) (n : ℕ) :
    (r:ℝ)^206*B (lowerEnd r) ≤
      0.001*↑(r^209:ℕ)*volume n (lowerEnd r) := by
  have hr : (0:ℝ) < r := by exact_mod_cast h.rpos
  have he : 1 ≤ (0.001:ℝ)*r^2 := by
    have hl : (1000:ℝ) ≤ r := by exact_mod_cast (show 1000 ≤ r by have := h.huge; omega)
    nlinarith only [hl]
  apply le_of_mul_le_mul_right _ (B_pos (lowerEnd r))
  rw [mul_assoc,← sq,Nat.cast_pow,mul_assoc (0.001*(r:ℝ)^209)]
  apply (mul_le_mul_of_nonneg_left h.square (by positivity : (0:ℝ) ≤ (r:ℝ)^206)).trans
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (volume_lower n (lowerEnd r)))
  rw [← pow_succ,show (209:ℕ) = 207+2 by rfl,pow_add (r:ℝ) 207 2,mul_left_comm]
  exact le_mul_of_one_le_right (by positivity) he

end
end LastPair


end A262954
